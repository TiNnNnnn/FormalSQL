From Stdlib Require Import List.
Require Import OrderedSet FiniteSet FiniteBag FiniteCollection FTuples Env Bool3
  SqlOutcome SqlExecutionTrace SqlQuerySyntax SqlQuerySemantics.

Set Implicit Arguments.

(** Streaming row adapters over an actual child trace, not a trace reconstructed
    from its completed outcome. Reuse native scalar semantics, with one fixed
    Boolean schedule and the actual row-extended correlated environment.
    These adapters do not choose a physical implementation for a logical query,
    discharge admissibility, or change the public query evaluator. *)
Section Rows.
Context (T : Tuple.Rcd) (relname : Type).
Variable basesort : relname -> Fset.set (Tuple.A T).
Variable instance : relname -> Febag.bag (Fecol.CBag (Tuple.CTuple T)).
Variable unknown : Bool.b (Tuple.B T).
Variable symbol_runtime_error : Tuple.scalar_operator T ->
  list (option sql_runtime_error * Tuple.value T) -> option sql_runtime_error.
Variable aggregate_runtime_error : Tuple.aggregate T ->
  list (option sql_runtime_error * Tuple.value T) -> option sql_runtime_error.
Variable value_is_null : Tuple.value T -> bool.
Variable schedule : boolean_site -> boolean_evaluation_order.

Local Abbreviation scalar := (@eval_scalar_boolean_expr_outcome T relname
  basesort instance unknown symbol_runtime_error aggregate_runtime_error value_is_null schedule).
Local Abbreviation values := (@eval_scalar_values_outcome T relname
  basesort instance unknown symbol_runtime_error aggregate_runtime_error value_is_null schedule).
Local Abbreviation filter_rows := (@eval_filter_rows_outcome T relname
  basesort instance unknown symbol_runtime_error aggregate_runtime_error value_is_null schedule).
Local Abbreviation project_rows := (@eval_project_rows_outcome T relname
  basesort instance unknown symbol_runtime_error aggregate_runtime_error value_is_null schedule).

Definition query_filter_trace_step env predicate row outcome :=
  exists truth,
    scalar (env_t T env row) predicate truth /\
    outcome = sql_outcome_map
      (fun truth => if Bool.is_true (Tuple.B T) truth then row :: nil else nil) truth.

Definition query_project_trace_step env select row outcome :=
  exists fields,
    values (env_t T env row) (map fst select) fields /\
    outcome = sql_outcome_map (fun fields => project_row select fields :: nil) fields.

Definition eval_filter_trace env predicate := sql_trace_rows (query_filter_trace_step env predicate).
Definition eval_project_trace env select := sql_trace_rows (query_project_trace_step env select).

(** Assertions preserve TRUE rows; FALSE and UNKNOWN both violate the
    assertion. A predicate error keeps its own identity. As with Filter, the
    first demanded failure stops before any later row or upstream error.
    This is the existing QExpr_Assert contract, not SQL CHECK's acceptance of
    UNKNOWN; a backend must justify that distinction before reusing it. *)
Definition query_assert_trace_step env assertion_error predicate row outcome :=
  exists truth,
    scalar (env_t T env row) predicate truth /\
    outcome = match truth with
      | SqlError error => SqlError error
      | SqlSuccess value => if Bool.is_true (Tuple.B T) value
          then SqlSuccess (row :: nil) else SqlError assertion_error
      end.

Definition eval_assert_trace env assertion_error predicate :=
  sql_trace_rows (query_assert_trace_step env assertion_error predicate).

Lemma assert_trace_forall : forall env assertion_error predicate (P : Tuple.tuple T -> Prop) source target,
  eval_assert_trace env assertion_error predicate source target ->
  sql_trace_forall P source -> sql_trace_forall P target.
Proof.
intros env assertion_error predicate P source target Htrace Hsource.
eapply sql_trace_rows_forall; [|exact Htrace|exact Hsource].
intros row outputs Hrow [truth [Htruth Heq]].
destruct truth; [destruct (Bool.is_true (Tuple.B T) b)|];
  inversion Heq; subst; repeat constructor; assumption.
Qed.

(** One unpartitioned ROW_NUMBER consumes one input row at a time. Reuse the
    native window item evaluator, including its concrete embedding overflow.
    Empty frame arguments are justified only for this frame-independent item. *)
Definition query_row_number_trace_step env attribute embed indexed outcome :=
  exists computed,
    query_window_items_outcome symbol_runtime_error aggregate_runtime_error
      env (fst indexed) nil nil (QueryWindowItem attribute (QueryWindowRowNumber embed) :: nil)
      (snd indexed) = Some computed /\
    outcome = sql_outcome_map (fun row => row :: nil) computed.

Definition eval_row_number_trace env attribute embed source :=
  sql_trace_rows (query_row_number_trace_step env attribute embed)
    (sql_trace_index 1 source).

Lemma row_number_trace_functional : forall env attribute embed source target,
  eval_row_number_trace env attribute embed source target <->
  target = sql_trace_bind (sql_trace_index 1 source) (fun indexed =>
    sql_trace_of_outcome (match embed (fst indexed) with
      | Some value => SqlSuccess (query_window_attach_value T attribute value (snd indexed) :: nil)
      | None => SqlError (DataException NumericValueOutOfRange)
      end)).
Proof.
intros; unfold eval_row_number_trace.
apply sql_trace_rows_functional with (P := fun _ => True); [|apply sql_trace_forall_true].
intros [position row] outcome _; unfold query_row_number_trace_step.
cbn [query_window_items_outcome query_window_item_value_outcome qwi_function qwi_attribute fst snd].
destruct (embed position); split.
all: try solve [intros [computed [Heval Hout]]; injection Heval as <-; exact Hout].
all: intro Hout; eexists; split; [reflexivity|exact Hout].
Qed.

Lemma row_number_trace_schema : forall env attribute embed columns source target,
  eval_row_number_trace env attribute embed source target ->
  sql_trace_forall (fun row => Fset.equal (Tuple.A T) (Tuple.labels T row)
    (query_outputs_sort T columns) = true) source ->
  sql_trace_forall (fun row => Fset.equal (Tuple.A T) (Tuple.labels T row)
    (query_outputs_sort T (columns ++ attribute :: nil)) = true) target.
Proof.
intros env attribute embed columns source target Htrace Hsource.
eapply sql_trace_rows_forall; [|exact Htrace|apply sql_trace_index_forall; exact Hsource].
intros [position row] outputs Hrow [computed [Hvalue Heq]].
cbn [query_window_items_outcome query_window_item_value_outcome qwi_function qwi_attribute fst snd] in Hvalue.
destruct (embed position) as [value|]; inversion Hvalue; subst;
  inversion Heq; subst.
constructor; [|constructor].
unfold query_window_attach_value, query_outputs_sort.
rewrite (Fset.equal_eq_1 _ _ _ _ (Tuple.labels_mk_tuple T _ _)).
rewrite (Fset.equal_eq_2 _ _ _ _ (Fset.mk_set_app (Tuple.A T) _ _)).
apply Fset.union_eq; [exact Hrow|apply Fset.equal_refl].
Qed.

(** Observers of an actual demanded row stream. A scalar subquery must pull a
    second row to distinguish one result from a cardinality violation, but
    must not pull a third. EXISTS stops at the first produced row. Its stream
    must already reflect target pruning and blocking operators; this observer
    is NOT a translation of logical EXISTS(Project(...)) into full row demand. *)
Definition query_exists_trace_outcome (source : sql_execution_trace (Tuple.tuple T)) :=
  query_exists_rows_outcome T (sql_trace_finish (sql_trace_take 1 source)).

Definition scalar_subquery_trace_outcome (null_value : Tuple.value T) (outputs : list (Tuple.attribute T))
    (source : sql_execution_trace (Tuple.tuple T)) :=
  scalar_subquery_value_outcome T null_value outputs (sql_trace_finish (sql_trace_take 2 source)).

Lemma exists_trace_completed_rows : forall rows,
  query_exists_trace_outcome (sql_trace_of_outcome (SqlSuccess rows)) =
  query_exists_rows_outcome T (SqlSuccess rows).
Proof. intros [|row rest]; reflexivity. Qed.

Lemma scalar_subquery_trace_completed_rows : forall null_value outputs rows,
  scalar_subquery_trace_outcome null_value outputs (sql_trace_of_outcome (SqlSuccess rows)) =
  scalar_subquery_value_outcome T null_value outputs (SqlSuccess rows).
Proof. intros null_value outputs [|first [|second rest]]; reflexivity. Qed.

(** Filter preserves any actual row invariant; Project constructs its labels.
    These statements cover prefixes followed by errors, not just successful
    complete outcomes. They do not assume arbitrary Input metadata is valid. *)
Lemma filter_trace_forall : forall env predicate (P : Tuple.tuple T -> Prop) source target,
  eval_filter_trace env predicate source target ->
  sql_trace_forall P source -> sql_trace_forall P target.
Proof.
intros env predicate P source target Htrace Hsource.
eapply sql_trace_rows_forall; [|exact Htrace|exact Hsource].
intros row outputs Hrow [truth [Htruth Heq]].
destruct truth; inversion Heq; subst.
destruct (Bool.is_true (Tuple.B T) b); repeat constructor; assumption.
Qed.

Lemma project_trace_schema : forall env select source target,
  eval_project_trace env select source target ->
  sql_trace_forall (fun row => Fset.equal (Tuple.A T) (Tuple.labels T row)
    (Fset.mk_set (Tuple.A T) (scalar_select_outputs select)) = true) target.
Proof.
intros env select source target Htrace.
eapply sql_trace_rows_forall with (P := fun _ => True); [|exact Htrace|apply sql_trace_forall_true].
intros row outputs _ [fields [Hfields Heq]].
destruct fields; inversion Heq; subst.
constructor; [unfold project_row; apply Tuple.labels_mk_tuple|constructor].
Qed.

(** On already produced input rows, completion agrees with the existing native
    row evaluator. This does not erase prefixes from an upstream child error. *)
Lemma project_trace_complete : forall env select rows trace,
  eval_project_trace env select (sql_trace_of_outcome (SqlSuccess rows)) trace ->
  project_rows env select rows (sql_trace_finish trace).
Proof.
intros env select rows; induction rows as [|row rest IH]; intros trace Htrace.
- inversion Htrace; subst; constructor.
- inversion Htrace as [| |? ? error Hstep|? ? outputs tail Hstep Htail]; subst.
  + destruct Hstep as [fields [Hfields Heq]].
    destruct fields; inversion Heq; subst.
    now apply EProjectRows_HeadError.
  + destruct Hstep as [fields [Hfields Heq]].
    destruct fields; inversion Heq; subst.
    simpl; eapply EProjectRows_Cons; [exact Hfields|now apply IH].
Qed.

Lemma project_rows_trace : forall env select rows outcome,
  project_rows env select rows outcome ->
  exists trace, eval_project_trace env select (sql_trace_of_outcome (SqlSuccess rows)) trace /\
    sql_trace_finish trace = outcome.
Proof.
intros env select rows; induction rows as [|row rest IH]; intros outcome Hrows.
- inversion Hrows; subst; exists SqlTraceEnd; split; [constructor|reflexivity].
- inversion Hrows as [|? ? ? error Hfields|? ? ? fields tail Hfields Htail]; subst.
  + exists (SqlTraceError error); split; [|reflexivity].
    apply ETraceRows_RowError; exists (SqlError error); split; [assumption|reflexivity].
  + destruct (IH tail Htail) as [trace [Htrace Heq]].
    exists (SqlTraceRow (project_row select fields) trace); split.
    * change (sql_trace_rows (query_project_trace_step env select)
        (SqlTraceRow row (sql_trace_of_outcome (SqlSuccess rest)))
        (sql_trace_append (sql_trace_of_outcome (SqlSuccess (project_row select fields :: nil))) trace)).
      eapply ETraceRows_Cons; [|exact Htrace].
      exists (SqlSuccess fields); split; [assumption|reflexivity].
    * simpl; rewrite Heq; reflexivity.
Qed.

Lemma filter_trace_complete : forall env predicate rows trace,
  eval_filter_trace env predicate (sql_trace_of_outcome (SqlSuccess rows)) trace ->
  filter_rows env predicate rows (sql_trace_finish trace).
Proof.
intros env predicate rows; induction rows as [|row rest IH]; intros trace Htrace.
- inversion Htrace; subst; constructor.
- inversion Htrace as [| |? ? error Hstep|? ? outputs tail Hstep Htail]; subst.
  + destruct Hstep as [truth [Htruth Heq]].
    destruct truth; inversion Heq; subst.
    now apply EFilterRows_HeadError.
  + destruct Hstep as [truth [Htruth Heq]].
    destruct truth as [truth|error]; inversion Heq; subst.
    rewrite sql_trace_finish_prefix.
    replace (match sql_trace_finish tail with
      | SqlSuccess suffix => SqlSuccess ((if Bool.is_true (Tuple.B T) truth then row :: nil else nil) ++ suffix)
      | SqlError error => SqlError error end)
      with (filter_cons_outcome T truth row (sql_trace_finish tail))
      by (destruct (sql_trace_finish tail); unfold filter_cons_outcome;
          destruct (Bool.is_true (Tuple.B T) truth); reflexivity).
    eapply EFilterRows_Cons; [exact Htruth|now apply IH].
Qed.

Lemma filter_rows_trace : forall env predicate rows outcome,
  filter_rows env predicate rows outcome ->
  exists trace, eval_filter_trace env predicate (sql_trace_of_outcome (SqlSuccess rows)) trace /\
    sql_trace_finish trace = outcome.
Proof.
intros env predicate rows; induction rows as [|row rest IH]; intros outcome Hrows.
- inversion Hrows; subst; exists SqlTraceEnd; split; [constructor|reflexivity].
- inversion Hrows as [|? ? ? error Htruth|? ? ? truth tail Htruth Htail]; subst.
  + exists (SqlTraceError error); split; [|reflexivity].
    apply ETraceRows_RowError; exists (SqlError error); split; [assumption|reflexivity].
  + destruct (IH tail Htail) as [trace [Htrace Heq]].
    exists (sql_trace_append (sql_trace_of_outcome (SqlSuccess
      (if Bool.is_true (Tuple.B T) truth then row :: nil else nil))) trace); split.
    * eapply ETraceRows_Cons; [|exact Htrace].
      exists (SqlSuccess truth); split; [assumption|reflexivity].
    * rewrite sql_trace_finish_prefix.
      unfold SqlQuerySemantics.tuple.
      rewrite Heq.
      unfold filter_cons_outcome; destruct tail; destruct (Bool.is_true (Tuple.B T) truth); reflexivity.
Qed.

(** One left row of an inner nested loop. Pairing is pure tuple construction;
    predicates and SELECT still use native relational scalar evaluation. *)
Definition eval_inner_join_trace_row env predicate select left right target :=
  exists filtered,
    eval_filter_trace env predicate
      (sql_trace_bind right (fun row => SqlTraceRow (Tuple.join_tuple T left row) SqlTraceEnd)) filtered /\
    eval_project_trace env select filtered target.

Lemma inner_join_trace_row_schema : forall env predicate select left right target,
  eval_inner_join_trace_row env predicate select left right target ->
  sql_trace_forall (fun row => Fset.equal (Tuple.A T) (Tuple.labels T row)
    (query_outputs_sort T (scalar_select_outputs select)) = true) target.
Proof. intros * [filtered [_ Hproject]]; eapply project_trace_schema; exact Hproject. Qed.

(** Execution evidence for streaming operators in the existing query AST.
    Leaves enumerate actual bags and carry row-layout evidence, not just output
    metadata. There is no opaque-Input or completed-outcome fallback, no rule for
    QExpr_Error (an analysis outcome), and no generic join fallback. The named
    NestedLoop cases describe only inner loops, not hash/merge/outer joins.
    The named BlockingOrder cases certify a full blocking sort only, not an
    index-ordered scan, incremental sort, or every implementation of ORDER BY.
    Scalar subqueries still use the existing native scalar semantics;
    this relation is not a certificate for their physical demand or for complete
    typed admission. Even FETCH 0 requires an interpreted child here: finite
    trace existence is not a claim about termination of arbitrary SQL. *)
Inductive eval_query_stream_trace : Env.env T ->
    query_expr T relname -> sql_execution_trace (Tuple.tuple T) -> Prop :=
  | EQueryStream_Values : forall env outputs bag rows,
      query_same_rows_as_bag rows bag ->
      sql_trace_forall (fun row => Fset.equal (Tuple.A T) (Tuple.labels T row)
        (query_outputs_sort T outputs) = true) (sql_trace_of_outcome (SqlSuccess rows)) ->
      eval_query_stream_trace env (QExpr_Values outputs bag)
        (sql_trace_of_outcome (SqlSuccess rows))
  | EQueryStream_Table : forall env outputs table rows,
      Fset.equal (Tuple.A T) (query_outputs_sort T outputs) (basesort table) = true ->
      query_same_rows_as_bag rows (instance table) ->
      sql_trace_forall (fun row => Fset.equal (Tuple.A T) (Tuple.labels T row)
        (query_outputs_sort T outputs) = true) (sql_trace_of_outcome (SqlSuccess rows)) ->
      eval_query_stream_trace env (QExpr_Table outputs table)
        (sql_trace_of_outcome (SqlSuccess rows))
  | EQueryStream_Filter : forall env predicate input source target,
      scalar_expr_contains_analysis_error predicate = false ->
      eval_query_stream_trace env input source ->
      eval_filter_trace env predicate source target ->
      eval_query_stream_trace env (QExpr_Filter predicate input) target
  | EQueryStream_Project : forall env select input source target,
      existsb (fun item => scalar_expr_contains_analysis_error (fst item)) select = false ->
      eval_query_stream_trace env input source ->
      eval_project_trace env select source target ->
      eval_query_stream_trace env (QExpr_Project select input) target
  | EQueryStream_Assert : forall env assertion_error predicate input source target,
      scalar_expr_contains_analysis_error predicate = false ->
      eval_query_stream_trace env input source ->
      eval_assert_trace env assertion_error predicate source target ->
      eval_query_stream_trace env (QExpr_Assert assertion_error predicate input) target
  | EQueryStream_RowNumber : forall env frame attribute embed input source target,
      eval_query_stream_trace env input source ->
      eval_row_number_trace env attribute embed source target ->
      eval_query_stream_trace env
        (QExpr_Window frame nil nil (QueryWindowItem attribute (QueryWindowRowNumber embed) :: nil) input) target
  | EQueryStream_NestedLoopJoin : forall env predicate select left_select right_select left right source target,
      query_expr_contains_analysis_error
        (QExpr_Join QueryJoinInner predicate select left_select right_select left right) = false ->
      eval_query_stream_trace env left source ->
      sql_trace_flat_map (fun row output => exists inner,
        eval_query_stream_trace env right inner /\
        eval_inner_join_trace_row env predicate select row inner output) source target ->
      eval_query_stream_trace env
        (QExpr_Join QueryJoinInner predicate select left_select right_select left right) target
  | EQueryStream_NestedLoopApply : forall env predicate select left_select right_select left right source target,
      query_expr_contains_analysis_error
        (QExpr_Apply QueryJoinInner predicate select left_select right_select left right) = false ->
      eval_query_stream_trace env left source ->
      sql_trace_flat_map (fun row output => exists inner,
        eval_query_stream_trace (env_t T env row) right inner /\
        eval_inner_join_trace_row env predicate select row inner output) source target ->
      eval_query_stream_trace env
        (QExpr_Apply QueryJoinInner predicate select left_select right_select left right) target
  | EQueryStream_BlockingOrderError : forall env keys input source error,
      eval_query_stream_trace env input source ->
      sql_trace_finish source = SqlError error ->
      eval_query_stream_trace env (QExpr_OrderBy keys input) (SqlTraceError error)
  | EQueryStream_BlockingOrder : forall env keys input source rows output,
      eval_query_stream_trace env input source ->
      sql_trace_finish source = SqlSuccess rows ->
      order_by_rows value_is_null keys rows output ->
      eval_query_stream_trace env (QExpr_OrderBy keys input)
        (sql_trace_of_outcome (SqlSuccess output))
  | EQueryStream_Offset : forall env offset input source,
      eval_query_stream_trace env input source ->
      eval_query_stream_trace env (QExpr_Offset offset input) (sql_trace_drop offset source)
  | EQueryStream_Fetch : forall env count input source,
      eval_query_stream_trace env input source ->
      eval_query_stream_trace env (QExpr_Fetch count input) (sql_trace_take count source).

Lemma query_stream_trace_schema : forall env query trace,
  eval_query_stream_trace env query trace ->
  sql_trace_forall (fun row => Fset.equal (Tuple.A T) (Tuple.labels T row)
    (query_outputs_sort T (query_expr_outputs query)) = true) trace.
Proof.
intros env query trace H; induction H; simpl in *; try assumption.
- eapply filter_trace_forall; eassumption.
- eapply project_trace_schema; eassumption.
- eapply assert_trace_forall; eassumption.
- eapply row_number_trace_schema; eassumption.
- eapply sql_trace_flat_map_forall with (P := fun _ => True); [|eassumption|apply sql_trace_forall_true].
  intros row child _ [inner [_ Hrow]]; eapply inner_join_trace_row_schema; exact Hrow.
- eapply sql_trace_flat_map_forall with (P := fun _ => True); [|eassumption|apply sql_trace_forall_true].
  intros row child _ [inner [_ Hrow]]; eapply inner_join_trace_row_schema; exact Hrow.
- exact I.
- pose proof (sql_trace_forall_finish _ _ IHeval_query_stream_trace H0) as Hrows.
  rewrite Forall_forall in Hrows.
  destruct H1 as [Hbag Horder].
  assert (Houtput : Forall (fun row => Fset.equal (Tuple.A T) (Tuple.labels T row)
    (query_outputs_sort T (query_expr_outputs input)) = true) output).
  { apply Forall_forall; intros row Hin.
    assert (Hmember : Febag.mem (Fecol.CBag (Tuple.CTuple T)) row (query_rows_bag output) = true).
    { unfold query_rows_bag; rewrite Febag.mem_mk_bag; now apply Oeset.in_mem_bool. }
    rewrite (Febag.mem_eq_2 (Fecol.CBag (Tuple.CTuple T)) _ _ Hbag row) in Hmember.
    unfold query_rows_bag in Hmember; rewrite Febag.mem_mk_bag in Hmember.
    apply Oeset.mem_bool_true_iff in Hmember.
    destruct Hmember as [actual [Heq HinActual]].
    rewrite (Fset.equal_eq_1 _ _ _ _ (Tuple.tuple_eq_labels T _ _ Heq)).
    now apply Hrows. }
  clear Hrows Hbag Horder; induction Houtput; simpl; tauto.
- apply sql_trace_forall_drop; assumption.
- apply sql_trace_forall_take; assumption.
Qed.

Lemma query_stream_trace_no_analysis_error : forall env query trace,
  eval_query_stream_trace env query trace -> query_expr_contains_analysis_error query = false.
Proof.
intros env query trace H; induction H; simpl; try reflexivity; try assumption;
  now rewrite H, IHeval_query_stream_trace.
Qed.

(** Decorrelation for the same streaming inner-loop schedule. Independence is
    required only on rows actually admitted by the left source's proved layout.
    The right query may be nondeterministic or fail after yielding a prefix;
    no completed-outcome equality is substituted for trace equivalence. *)
Lemma query_stream_inner_apply_join : forall env predicate select left_select right_select left right,
  (forall row trace,
    Fset.equal (Tuple.A T) (Tuple.labels T row)
      (query_outputs_sort T (query_expr_outputs left)) = true ->
    (eval_query_stream_trace (env_t T env row) right trace <->
     eval_query_stream_trace env right trace)) ->
  forall trace,
    eval_query_stream_trace env
      (QExpr_Apply QueryJoinInner predicate select left_select right_select left right) trace <->
    eval_query_stream_trace env
      (QExpr_Join QueryJoinInner predicate select left_select right_select left right) trace.
Proof.
intros env predicate select left_select right_select left right Hindependent trace.
assert (Hsteps : forall source target, eval_query_stream_trace env left source ->
  (sql_trace_flat_map (fun row output => exists inner,
      eval_query_stream_trace (env_t T env row) right inner /\
      eval_inner_join_trace_row env predicate select row inner output) source target <->
   sql_trace_flat_map (fun row output => exists inner,
      eval_query_stream_trace env right inner /\
      eval_inner_join_trace_row env predicate select row inner output) source target)).
{ intros source target Hsource.
  apply sql_trace_flat_map_transport_on with (P := fun row =>
    Fset.equal (Tuple.A T) (Tuple.labels T row)
      (query_outputs_sort T (query_expr_outputs left)) = true).
  - intros row child Hrow; split; intros [inner [Hinner Hstep]];
      exists inner; split; try exact Hstep.
    + exact (proj1 (Hindependent row inner Hrow) Hinner).
    + exact (proj2 (Hindependent row inner Hrow) Hinner).
  - exact (query_stream_trace_schema Hsource). }
split; intro Htrace; inversion Htrace; subst.
- eapply EQueryStream_NestedLoopJoin; [eassumption|eassumption|].
  apply (proj1 (Hsteps _ _ ltac:(eassumption))); assumption.
- eapply EQueryStream_NestedLoopApply; [eassumption|eassumption|].
  apply (proj2 (Hsteps _ _ ltac:(eassumption))); assumption.
Qed.

(** A scalar subquery needs one output column and a real NULL value, as at
    the existing native scalar boundary. Source evidence retains errors before
    the second row. This does not certify arbitrary child schedules or elide
    target expressions, and does not replace the public scalar evaluator. *)
Definition eval_scalar_subquery_stream_outcome env null_value input outcome : Prop :=
  value_is_null null_value = true /\
  exists column trace,
    query_expr_outputs input = column :: nil /\
    eval_query_stream_trace env input trace /\
    outcome = scalar_subquery_trace_outcome null_value (column :: nil) trace.

(** Explicit target-demand evidence, not a claim that all pruning choices are
    interchangeable. PG and ORCA can retain different targets below OFFSET 0.
    The caller must supply the actual demanded plan; it is not existentially
    selected to make a proof pass. Only an output-only unary path can be
    pruned. Filter, ordering, grouping, joins and kept projections are barriers
    because they may use the child's values. Full typed admission and physical
    plan correspondence remain separate obligations. *)
Inductive query_exists_target_pruning : query_expr T relname -> query_expr T relname -> Prop :=
  | ETargetPruning_Keep : forall query, query_exists_target_pruning query query
  | ETargetPruning_Project : forall select input demanded,
      existsb (fun item => scalar_expr_contains_analysis_error (fst item)) select = false ->
      query_exists_target_pruning input demanded ->
      query_exists_target_pruning (QExpr_Project select input) demanded
  | ETargetPruning_Offset : forall offset input demanded,
      query_exists_target_pruning input demanded ->
      query_exists_target_pruning (QExpr_Offset offset input) (QExpr_Offset offset demanded)
  | ETargetPruning_Fetch : forall count input demanded,
      query_exists_target_pruning input demanded ->
      query_exists_target_pruning (QExpr_Fetch count input) (QExpr_Fetch count demanded).

Lemma target_pruning_no_analysis_error : forall source demanded,
  query_exists_target_pruning source demanded ->
  query_expr_contains_analysis_error demanded = false ->
  query_expr_contains_analysis_error source = false.
Proof.
intros source demanded H; induction H; simpl; intro Hsafe; try assumption;
  try (now apply IHquery_exists_target_pruning).
now rewrite H, (IHquery_exists_target_pruning Hsafe).
Qed.

Definition eval_query_exists_stream_outcome env source demanded outcome : Prop :=
  query_exists_target_pruning source demanded /\
  exists trace, eval_query_stream_trace env demanded trace /\
    outcome = query_exists_trace_outcome trace.

Lemma exists_stream_no_analysis_error : forall env source demanded outcome,
  eval_query_exists_stream_outcome env source demanded outcome ->
  query_expr_contains_analysis_error source = false.
Proof.
intros env source demanded outcome [Hpruning [trace [Htrace _]]].
eapply target_pruning_no_analysis_error; [exact Hpruning|].
exact (query_stream_trace_no_analysis_error Htrace).
Qed.

(** Consume the source's proved layout when lifting a scalar rewrite. The
    source is a query, not a bare trace variable or an unchecked Input promise. *)
Lemma query_stream_filter_transport : forall env input left right,
  scalar_expr_contains_analysis_error left = false ->
  scalar_expr_contains_analysis_error right = false ->
  (forall row outcome,
    Fset.equal (Tuple.A T) (Tuple.labels T row)
      (query_outputs_sort T (query_expr_outputs input)) = true ->
    (scalar (env_t T env row) left outcome <-> scalar (env_t T env row) right outcome)) ->
  forall trace,
    eval_query_stream_trace env (QExpr_Filter left input) trace <->
    eval_query_stream_trace env (QExpr_Filter right input) trace.
Proof.
intros env input left right Hleft Hright Hscalar trace.
assert (Hrows : forall source target, eval_query_stream_trace env input source ->
  (eval_filter_trace env left source target <-> eval_filter_trace env right source target)).
{ intros source target Hsource.
  apply sql_trace_rows_transport_on with (P := fun row =>
    Fset.equal (Tuple.A T) (Tuple.labels T row)
      (query_outputs_sort T (query_expr_outputs input)) = true).
  - intros row outcome Hrow; split; intros [truth [Htruth Heq]];
      exists truth; split; try exact Heq.
    + exact (proj1 (Hscalar row truth Hrow) Htruth).
    + exact (proj2 (Hscalar row truth Hrow) Htruth).
  - exact (query_stream_trace_schema Hsource). }
split; intro Htrace; inversion Htrace; subst.
- eapply EQueryStream_Filter; [exact Hright|eassumption|].
  apply (proj1 (Hrows _ _ ltac:(eassumption))); assumption.
- eapply EQueryStream_Filter; [exact Hleft|eassumption|].
  apply (proj2 (Hrows _ _ ltac:(eassumption))); assumption.
Qed.

End Rows.
