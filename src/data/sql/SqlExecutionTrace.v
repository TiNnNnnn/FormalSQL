From Stdlib Require Import List Arith Lia.
Require Import SqlOutcome.

Set Implicit Arguments.

(** A finite, already-analyzed execution produces a row prefix before ending
    or raising a runtime error. Complete outcomes alone lose this prefix and
    cannot describe demand from LIMIT or EXISTS. This is a compositional carrier,
    not a new evaluator or a claim about which physical schedules SQL permits.
    It does not model planning errors, divergence, or observable side effects. *)
Inductive sql_execution_trace (A : Type) : Type :=
  | SqlTraceEnd : sql_execution_trace A
  | SqlTraceRow : A -> sql_execution_trace A -> sql_execution_trace A
  | SqlTraceError : sql_runtime_error -> sql_execution_trace A.

Arguments SqlTraceEnd {A}.
Arguments SqlTraceRow {A} _ _.
Arguments SqlTraceError {A} _.

Fixpoint sql_trace_append {A} (first second : sql_execution_trace A) :=
  match first with
  | SqlTraceEnd => second
  | SqlTraceRow row rest => SqlTraceRow row (sql_trace_append rest second)
  | SqlTraceError error => SqlTraceError error
  end.

(** Streaming dependent composition. A failed callback stops before later
    source rows or their error. A successful empty callback continues pulling.
    The callback is a pure semantic interpretation, not an executed SQL UDF. *)
Fixpoint sql_trace_bind {A B} (source : sql_execution_trace A)
    (next : A -> sql_execution_trace B) : sql_execution_trace B :=
  match source with
  | SqlTraceEnd => SqlTraceEnd
  | SqlTraceRow row rest => sql_trace_append (next row) (sql_trace_bind rest next)
  | SqlTraceError error => SqlTraceError error
  end.

Fixpoint sql_trace_take {A} (count : nat) (source : sql_execution_trace A) :=
  match count with
  | O => SqlTraceEnd
  | S remaining =>
      match source with
      | SqlTraceEnd => SqlTraceEnd
      | SqlTraceRow row rest => SqlTraceRow row (sql_trace_take remaining rest)
      | SqlTraceError error => SqlTraceError error
      end
  end.

Fixpoint sql_trace_drop {A} (count : nat) (source : sql_execution_trace A) :=
  match count, source with
  | O, _ => source
  | S remaining, SqlTraceRow _ rest => sql_trace_drop remaining rest
  | _, _ => source
  end.

(** An upper-cardinality assertion is not LIMIT: it pulls the next row and
    fails if one exists. Upstream errors before that row remain observable. *)
Fixpoint sql_trace_assert_bound {A} (error : sql_runtime_error) (remaining : nat)
    (source : sql_execution_trace A) {struct source} : sql_execution_trace A :=
  match source with
  | SqlTraceEnd => SqlTraceEnd
  | SqlTraceError upstream => SqlTraceError upstream
  | SqlTraceRow row rest =>
      match remaining with
      | O => SqlTraceError error
      | S next => SqlTraceRow row (sql_trace_assert_bound error next rest)
      end
  end.

(** Ordinals over one actual input stream. This pure helper does not assume
    SQL ROW_NUMBER overflow is impossible, or implement partitions or sorts. *)
Fixpoint sql_trace_index {A} (start : nat) (source : sql_execution_trace A)
    : sql_execution_trace (nat * A) :=
  match source with
  | SqlTraceEnd => SqlTraceEnd
  | SqlTraceError error => SqlTraceError error
  | SqlTraceRow row rest => SqlTraceRow (start, row) (sql_trace_index (S start) rest)
  end.

Lemma sql_trace_index_assert_bound : forall A (source : sql_execution_trace A) start bound error,
  sql_trace_bind (sql_trace_index start source)
    (fun indexed => if Nat.ltb (fst indexed) (start + bound)
      then SqlTraceRow (snd indexed) SqlTraceEnd else SqlTraceError error) =
  sql_trace_assert_bound error bound source.
Proof.
intros A source; induction source as [|row rest IH|upstream]; intros start bound error;
  [reflexivity| |reflexivity].
destruct bound as [|bound].
- cbn [sql_trace_index sql_trace_bind sql_trace_assert_bound fst snd].
  rewrite Nat.add_0_r, Nat.ltb_irrefl; reflexivity.
- cbn [sql_trace_index sql_trace_bind sql_trace_assert_bound fst snd].
  assert (Hless : Nat.ltb start (start + S bound) = true) by (apply Nat.ltb_lt; lia).
  rewrite Hless; cbn [sql_trace_append].
  replace (start + S bound) with (S start + bound) by lia.
  now rewrite IH.
Qed.

(** Observe completion, as opposed to a prefix. A reached error is never
    converted into a successful partial result. Blocking operators must demand
    completion before yielding; they cannot be interpreted as streaming bind. *)
Fixpoint sql_trace_finish {A} (source : sql_execution_trace A) : sql_outcome (list A) :=
  match source with
  | SqlTraceEnd => SqlSuccess nil
  | SqlTraceError error => SqlError error
  | SqlTraceRow row rest =>
      match sql_trace_finish rest with
      | SqlSuccess rows => SqlSuccess (row :: rows)
      | SqlError error => SqlError error
      end
  end.

(** Lift an already completed/blocking computation. Errors have no prefix:
    finish forgets it, so this must not stand in for a streaming child's trace. *)
Definition sql_trace_of_outcome {A} (outcome : sql_outcome (list A)) :=
  match outcome with
  | SqlSuccess rows => fold_right SqlTraceRow SqlTraceEnd rows
  | SqlError error => SqlTraceError error
  end.

Lemma sql_trace_finish_of_outcome : forall A (outcome : sql_outcome (list A)),
  sql_trace_finish (sql_trace_of_outcome outcome) = outcome.
Proof.
intros A [rows|error]; [|reflexivity].
induction rows; simpl in *; [reflexivity|].
now rewrite IHrows.
Qed.

Lemma sql_trace_append_assoc : forall A (first second third : sql_execution_trace A),
  sql_trace_append (sql_trace_append first second) third =
  sql_trace_append first (sql_trace_append second third).
Proof. intros A first; induction first; intros; simpl; congruence. Qed.

Lemma sql_trace_bind_append : forall A B (first second : sql_execution_trace A)
    (next : A -> sql_execution_trace B),
  sql_trace_bind (sql_trace_append first second) next =
  sql_trace_append (sql_trace_bind first next) (sql_trace_bind second next).
Proof.
intros A B first; induction first; intros; simpl; try reflexivity.
now rewrite IHfirst, sql_trace_append_assoc.
Qed.

Lemma sql_trace_bind_assoc : forall A B C (source : sql_execution_trace A)
    (first : A -> sql_execution_trace B) (second : B -> sql_execution_trace C),
  sql_trace_bind (sql_trace_bind source first) second =
  sql_trace_bind source (fun row => sql_trace_bind (first row) second).
Proof.
intros A B C source; induction source; intros; simpl; try reflexivity.
now rewrite sql_trace_bind_append, IHsource.
Qed.

Lemma sql_trace_bind_identity : forall A (source : sql_execution_trace A),
  sql_trace_bind source (fun row => SqlTraceRow row SqlTraceEnd) = source.
Proof. intros A source; induction source; simpl; congruence. Qed.

Lemma sql_trace_take_compose : forall A outer inner (source : sql_execution_trace A),
  sql_trace_take outer (sql_trace_take inner source) =
  sql_trace_take (Nat.min outer inner) source.
Proof.
intros A outer; induction outer; intros inner source; [reflexivity|].
destruct inner; [reflexivity|].
destruct source; simpl; try reflexivity; now rewrite IHouter.
Qed.

(** Atomic per-row operations may fail or emit zero/more rows. Keep their
    interpretation relational: native scalar evaluation is not assumed total
    or deterministic. A row error needs no evaluation of the remaining input.
    This is not a streaming implementation of a dependent relational input;
    such an input can itself produce a prefix before failing. *)
Inductive sql_trace_rows {A B}
    (step : A -> sql_outcome (list B) -> Prop) :
    sql_execution_trace A -> sql_execution_trace B -> Prop :=
  | ETraceRows_End : sql_trace_rows step SqlTraceEnd SqlTraceEnd
  | ETraceRows_InputError : forall error,
      sql_trace_rows step (SqlTraceError error) (SqlTraceError error)
  | ETraceRows_RowError : forall row rest error,
      step row (SqlError error) ->
      sql_trace_rows step (SqlTraceRow row rest) (SqlTraceError error)
  | ETraceRows_Cons : forall row rest outputs tail,
      step row (SqlSuccess outputs) ->
      sql_trace_rows step rest tail ->
      sql_trace_rows step (SqlTraceRow row rest)
        (sql_trace_append (sql_trace_of_outcome (SqlSuccess outputs)) tail).

Lemma sql_trace_finish_prefix : forall A (rows : list A) tail,
  sql_trace_finish (sql_trace_append (sql_trace_of_outcome (SqlSuccess rows)) tail) =
  match sql_trace_finish tail with
  | SqlSuccess suffix => SqlSuccess (rows ++ suffix)
  | SqlError error => SqlError error
  end.
Proof.
intros A rows; induction rows; intro tail; simpl; [destruct (sql_trace_finish tail); reflexivity|].
rewrite IHrows; destruct (sql_trace_finish tail); reflexivity.
Qed.

Lemma sql_trace_drop_compose : forall A first second (source : sql_execution_trace A),
  sql_trace_drop second (sql_trace_drop first source) = sql_trace_drop (first + second) source.
Proof.
intros A first; induction first; intros second source; [reflexivity|].
destruct source; simpl; try (destruct second; reflexivity); apply IHfirst.
Qed.

(** A row invariant covers the emitted prefix even when completion fails.
    It says nothing about termination, error freedom, or unconsumed rows. *)
Fixpoint sql_trace_forall {A} (P : A -> Prop) (source : sql_execution_trace A) : Prop :=
  match source with
  | SqlTraceRow row rest => P row /\ sql_trace_forall P rest
  | _ => True
  end.

Lemma sql_trace_index_forall : forall A (P : A -> Prop) source start,
  sql_trace_forall P source ->
  sql_trace_forall (fun indexed => P (snd indexed)) (sql_trace_index start source).
Proof.
intros A P source; induction source; intros start H; simpl in *; try exact I.
destruct H as [Hrow Hrest]; split; [exact Hrow|now apply IHsource].
Qed.

Lemma sql_trace_forall_prefix : forall A (P : A -> Prop) rows tail,
  sql_trace_forall P (sql_trace_append (sql_trace_of_outcome (SqlSuccess rows)) tail) <->
  Forall P rows /\ sql_trace_forall P tail.
Proof.
intros A P rows; induction rows; intro tail; simpl.
- split; [intro H; split; [constructor|exact H]|tauto].
- rewrite IHrows; split.
  + intros [Ha [Hr Htail]]; split; [now constructor|exact Htail].
  + intros [Hrows Htail]; inversion Hrows; subst; tauto.
Qed.

Lemma sql_trace_forall_take : forall A (P : A -> Prop) count source,
  sql_trace_forall P source -> sql_trace_forall P (sql_trace_take count source).
Proof.
intros A P count; induction count; intros source H; [exact I|].
destruct source; simpl in *; try exact I.
destruct H; split; [assumption|now apply IHcount].
Qed.

Lemma sql_trace_forall_finish : forall A (P : A -> Prop) source rows,
  sql_trace_forall P source -> sql_trace_finish source = SqlSuccess rows -> Forall P rows.
Proof.
intros A P source; induction source as [|row rest IH|error]; intros rows Hsafe Hfinish;
  simpl in *; try discriminate.
- injection Hfinish as <-; constructor.
- destruct (sql_trace_finish rest) as [tail|error] eqn:Hrest; [|discriminate].
  injection Hfinish as <-; constructor; [tauto|].
  apply IH; [tauto|reflexivity].
Qed.

Lemma sql_trace_forall_drop : forall A (P : A -> Prop) count source,
  sql_trace_forall P source -> sql_trace_forall P (sql_trace_drop count source).
Proof.
intros A P count; induction count; intros source H; [exact H|].
destruct source; simpl in *; try exact I; apply IHcount; tauto.
Qed.

Lemma sql_trace_rows_forall : forall A B (P : A -> Prop) (Q : B -> Prop) step,
  (forall row outputs, P row -> step row (SqlSuccess outputs) -> Forall Q outputs) ->
  forall source target, sql_trace_rows step source target ->
  sql_trace_forall P source -> sql_trace_forall Q target.
Proof.
intros A B P Q step Hstep source target H; induction H; intro Hsource; try exact I.
apply sql_trace_forall_prefix; split.
- eapply Hstep; [exact (proj1 Hsource)|eassumption].
- apply IHsql_trace_rows; exact (proj2 Hsource).
Qed.

Lemma sql_trace_forall_true : forall A (source : sql_execution_trace A),
  sql_trace_forall (fun _ => True) source.
Proof. intros A source; induction source; simpl; tauto. Qed.

(** Functionalization is conditional on all outcomes of the actual row
    callback, not just one successful evaluation. Other rows stay relational. *)
Lemma sql_trace_rows_functional : forall A B (P : A -> Prop)
    (step : A -> sql_outcome (list B) -> Prop) evaluate,
  (forall row outcome, P row -> (step row outcome <-> outcome = evaluate row)) ->
  forall source target, sql_trace_forall P source ->
    (sql_trace_rows step source target <->
      target = sql_trace_bind source (fun row => sql_trace_of_outcome (evaluate row))).
Proof.
intros A B P step evaluate Hstep source; induction source as [|row rest IH|error]; intros target Hsource.
- split; intro H; [now inversion H|subst target; constructor].
- destruct Hsource as [Hrow Hrest]; split; intro H.
  + inversion H as [| |r rs failure Herr|r rs outputs tail Hout Htail]; subst.
    * pose proof (proj1 (Hstep row _ Hrow) Herr) as Heq.
      cbn [sql_trace_bind]; rewrite <- Heq; reflexivity.
    * pose proof (proj1 (Hstep row _ Hrow) Hout) as Heq.
      apply (proj1 (IH tail Hrest)) in Htail.
      cbn [sql_trace_bind]; rewrite <- Heq; now rewrite Htail.
  + subst target; cbn [sql_trace_bind].
    destruct (evaluate row) as [outputs|failure] eqn:Heval.
    * eapply ETraceRows_Cons.
      -- apply (proj2 (Hstep row _ Hrow)); symmetry; exact Heval.
      -- apply (proj2 (IH _ Hrest)); reflexivity.
    * apply ETraceRows_RowError, (proj2 (Hstep row _ Hrow)); symmetry; exact Heval.
- split; intro H; [now inversion H|subst target; constructor].
Qed.

(** Only the demanded prefix, including the first rejected row, needs a
    callback contract. No success/encoding premise is required afterwards. *)
Lemma sql_trace_index_guard_bound : forall A B (P : A -> Prop)
    (observe : A -> B) (next : nat * A -> sql_execution_trace B) error source start bound,
  sql_trace_forall P source ->
  (forall position row, P row -> start <= position <= start + bound ->
    next (position, row) = if Nat.ltb position (start + bound)
      then SqlTraceRow (observe row) SqlTraceEnd else SqlTraceError error) ->
  sql_trace_bind (sql_trace_index start source) next =
    sql_trace_bind (sql_trace_assert_bound error bound source)
      (fun row => SqlTraceRow (observe row) SqlTraceEnd).
Proof.
intros A B P observe next error source; induction source as [|row rest IH|upstream];
  intros start bound Hsource Hnext; [reflexivity| |reflexivity].
destruct Hsource as [Hrow Hrest].
pose proof (Hnext start row Hrow ltac:(lia)) as Hhead.
destruct bound as [|bound].
- rewrite Nat.add_0_r, Nat.ltb_irrefl in Hhead.
  cbn [sql_trace_index sql_trace_bind sql_trace_assert_bound]; now rewrite Hhead.
- assert (Hlt : Nat.ltb start (start + S bound) = true) by (apply Nat.ltb_lt; lia).
  rewrite Hlt in Hhead.
  cbn [sql_trace_index sql_trace_bind sql_trace_assert_bound]; rewrite Hhead.
  cbn [sql_trace_append]; f_equal; apply IH; [exact Hrest|].
  intros position child Hchild Hrange.
  replace (S start + bound) with (start + S bound) by lia.
  apply Hnext; [exact Hchild|lia].
Qed.

(** Conditional scalar proofs need evidence about the actual input rows.
    In particular, metadata about a failed complete outcome is insufficient. *)
Lemma sql_trace_rows_transport_on : forall A B (P : A -> Prop)
    (left right : A -> sql_outcome (list B) -> Prop),
  (forall row outcome, P row -> (left row outcome <-> right row outcome)) ->
  forall source target, sql_trace_forall P source ->
    (sql_trace_rows left source target <-> sql_trace_rows right source target).
Proof.
intros A B P left right Hstep source target Hsource; split; intro H;
  induction H; simpl in Hsource.
- apply ETraceRows_End.
- apply ETraceRows_InputError.
- apply ETraceRows_RowError; apply (proj1 (Hstep _ _ (proj1 Hsource))); assumption.
- eapply ETraceRows_Cons.
  + apply (proj1 (Hstep _ _ (proj1 Hsource))); eassumption.
  + apply IHsql_trace_rows; exact (proj2 Hsource).
- apply ETraceRows_End.
- apply ETraceRows_InputError.
- apply ETraceRows_RowError; apply (proj2 (Hstep _ _ (proj1 Hsource))); assumption.
- eapply ETraceRows_Cons.
  + apply (proj2 (Hstep _ _ (proj1 Hsource))); eassumption.
  + apply IHsql_trace_rows; exact (proj2 Hsource).
Qed.

Lemma sql_trace_rows_transport : forall A B
    (left right : A -> sql_outcome (list B) -> Prop),
  (forall row outcome, left row outcome <-> right row outcome) ->
  forall source target, sql_trace_rows left source target <-> sql_trace_rows right source target.
Proof.
intros A B left right Hstep source target.
eapply sql_trace_rows_transport_on with (P := fun _ => True).
- intros row outcome _; apply Hstep.
- apply sql_trace_forall_true.
Qed.

(** Relational dependent composition. Unlike an atomic row callback, a child
    query can yield rows before failing. On failure the later outer rows need
    no interpretation; successful completion is required before continuing.
    Each occurrence may choose a different legal child trace. *)
Inductive sql_trace_flat_map {A B}
    (step : A -> sql_execution_trace B -> Prop) :
    sql_execution_trace A -> sql_execution_trace B -> Prop :=
  | ETraceFlatMap_End : sql_trace_flat_map step SqlTraceEnd SqlTraceEnd
  | ETraceFlatMap_InputError : forall error,
      sql_trace_flat_map step (SqlTraceError error) (SqlTraceError error)
  | ETraceFlatMap_ChildError : forall row rest child error,
      step row child -> sql_trace_finish child = SqlError error ->
      sql_trace_flat_map step (SqlTraceRow row rest) child
  | ETraceFlatMap_Cons : forall row rest child rows tail,
      step row child -> sql_trace_finish child = SqlSuccess rows ->
      sql_trace_flat_map step rest tail ->
      sql_trace_flat_map step (SqlTraceRow row rest) (sql_trace_append child tail).

Lemma sql_trace_forall_append : forall A (P : A -> Prop) first second,
  sql_trace_forall P first -> sql_trace_forall P second ->
  sql_trace_forall P (sql_trace_append first second).
Proof.
intros A P first; induction first; intros second Hfirst Hsecond; simpl in *;
  try exact I; try exact Hsecond.
destruct Hfirst; split; [assumption|apply IHfirst; assumption].
Qed.

Lemma sql_trace_flat_map_forall : forall A B (P : A -> Prop) (Q : B -> Prop) step,
  (forall row child, P row -> step row child -> sql_trace_forall Q child) ->
  forall source target, sql_trace_flat_map step source target ->
  sql_trace_forall P source -> sql_trace_forall Q target.
Proof.
intros A B P Q step Hstep source target H; induction H; simpl; intro Hsource; try exact I.
- eapply Hstep; [exact (proj1 Hsource)|eassumption].
- apply sql_trace_forall_append.
  + eapply Hstep; [exact (proj1 Hsource)|eassumption].
  + apply IHsql_trace_flat_map; exact (proj2 Hsource).
Qed.

Lemma sql_trace_flat_map_transport_on : forall A B (P : A -> Prop)
    (left right : A -> sql_execution_trace B -> Prop),
  (forall row child, P row -> (left row child <-> right row child)) ->
  forall source target, sql_trace_forall P source ->
    (sql_trace_flat_map left source target <-> sql_trace_flat_map right source target).
Proof.
intros A B P left right Hstep source target Hsource; split; intro H;
  induction H; simpl in Hsource.
- constructor.
- constructor.
- eapply ETraceFlatMap_ChildError; [apply (proj1 (Hstep _ _ (proj1 Hsource))); eassumption|eassumption].
- eapply ETraceFlatMap_Cons; [apply (proj1 (Hstep _ _ (proj1 Hsource))); eassumption|eassumption|].
  apply IHsql_trace_flat_map; exact (proj2 Hsource).
- constructor.
- constructor.
- eapply ETraceFlatMap_ChildError; [apply (proj2 (Hstep _ _ (proj1 Hsource))); eassumption|eassumption].
- eapply ETraceFlatMap_Cons; [apply (proj2 (Hstep _ _ (proj1 Hsource))); eassumption|eassumption|].
  apply IHsql_trace_flat_map; exact (proj2 Hsource).
Qed.
