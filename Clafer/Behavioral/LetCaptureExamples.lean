module

public import Clafer.Behavioral.LetCapture
public import Clafer.Behavioral.FormulaExamples
public import Clafer.Behavioral.PrimitiveExpressionExamples

/-!
# Temporal let counterexamples on a valid trace

The independently admitted cycling trace has persistent targets 5 and 6,
reference heads 3 and 4, and a parent gap at phase 2. At phase 3 a head targets
6; at phase 0 it targets 5. D1 retains a captured target set across this change.
These witnesses do not assert parsing or Haskell/Alloy preservation.

The second section supplies admissible infinite-integer witnesses and
separating counterexamples for rewriting equality-guarded primitive quantifiers
(`all v : integer | x = v => ...`) to value-capturing `let` across absent LHS,
multi-valued LHS, guarded/transition forms, and strict D3 `Defined` boundaries.
-/

@[expose] public section
namespace Clafer.Behavioral.LetCaptureExamples
open Examples FormulaExamples

/-- The outer resolved variable supplies the singleton old target for comparison. -/
def oldTarget : Environment (Fin 8) 1 := source.push {6}

def targets {n : Nat} : SetExpr (Fin 4) n := .thisStep (.deref 2)
def sameOld : SF 2 := .atom (.equal (.var 0) (.var 1))

private theorem targets_at_three : targets.eval model cycling oldTarget 3 = {6} := by
  ext x
  simp [targets, SetExpr.eval, Step.image, Step.relation, oldTarget, source,
    Environment.push, Environment.closed, cycling, phaseDeref, phaseLive]
  rintro rfl
  simp

private theorem targets_at_four : targets.eval model cycling oldTarget 4 = {5} := by
  ext x
  simp [targets, SetExpr.eval, Step.image, Step.relation, oldTarget, source,
    Environment.push, Environment.closed, cycling, phaseDeref, phaseLive]
  rintro rfl
  simp

-- [utest->req~behavioral-environments~1]
-- [utest->req~behavioral-formula-denotation~1]
/-- Capturing the target before next succeeds; evaluating it inside next fails.
The parent survives this edge, so neither outcome is a cancellation artefact. -/
theorem target_capture_distinguishes :
    cycling.Admissible model ∧
    (Formula.letSet targets (.next sameOld)).denote cycling sets true oldTarget 3 ∧
    ¬ (Formula.next (.letSet targets sameOld)).denote cycling sets true oldTarget 3 := by
  refine ⟨cycling_admissible, ?_, ?_⟩
  · intro _
    change targets.eval model cycling oldTarget 3 = ({6} : Set (Fin 8))
    exact targets_at_three
  · intro h
    have hp : cycling.ParentPresent oldTarget.this 4 := by
      simp [oldTarget, source, Environment.push, Environment.closed,
        Trace.ParentPresent, cycling, pool, phaseLive]
    have bad := h hp
    change targets.eval model cycling oldTarget 4 = ({6} : Set (Fin 8)) at bad
    rw [targets_at_four] at bad
    have hm : (5 : Fin 8) ∈ ({6} : Set (Fin 8)) := bad ▸ (by simp)
    simp at hm

-- [utest->req~behavioral-environments~1]
/-- Same-state evaluation is preserved, while the captured target differs from
current navigation of the retained head. -/
theorem same_state_and_current_head :
    (Formula.letSet targets sameOld).denote cycling sets true oldTarget 3 ∧
    (SetExpr.step (.deref 2) (.var 0)).eval model cycling (source.push {3}) 4 = {5} ∧
    (SetExpr.var 0 : SetExpr (Fin 4) 1).eval model cycling (source.push {6}) 4 = {6} := by
  refine ⟨targets_at_three, ?_, rfl⟩
  ext x
  simp [SetExpr.captured_deref, cycling, phaseLive, phaseDeref]
  rintro rfl
  simp

-- [utest->req~behavioral-environments~1]
/-- Captured membership persists through a head gap and same-identity rebirth;
fresh evaluation of the changing extent is empty at the gap. This observation
claim does not resume an obligation cancelled by the intervening parent gap. -/
theorem changing_set_and_rebirth :
    (SetExpr.extent 2 : SetExpr (Fin 4) 0).eval model cycling source 0 = {3, 4} ∧
    (SetExpr.extent 2 : SetExpr (Fin 4) 0).eval model cycling source 1 = ∅ ∧
    (∀ t, (SetExpr.var 0 : SetExpr (Fin 4) 1).eval model cycling (source.push {3, 4}) t = {3, 4}) ∧
    3 ∈ cycling.live 3 := by
  refine ⟨?_, ?_, fun _ => rfl, ?_⟩
  · ext x
    simp only [SetExpr.eval, Trace.raw, cycling, phaseLive, Set.mem_ofPred_eq]
    fin_cases x <;> decide
  · ext x
    simp only [SetExpr.eval, Trace.raw, cycling, phaseLive, Set.mem_ofPred_eq]
    fin_cases x <;> decide
  · simp [cycling, phaseLive]

-- [utest->req~behavioral-reference-atoms~1]
/-- Strict D3 definedness distinguishes an erased unused binding from truth. -/
theorem unused_missing_binding (τ : Trace C U) (O : PartialObservation A D U)
    {n : Nat} (d : D n) (ρ : Environment U n) (t : Nat)
    (missing : O.domain d ρ t = none) :
    (Formula.truth : Formula A D n).Satisfies τ O true ρ t ∧
    ¬ (Formula.letSet d .truth).Satisfies τ O true ρ t ∧
    ¬ (Formula.letSet d .truth).Satisfies τ O false ρ t := by
  exact ⟨⟨trivial, trivial⟩, Formula.letSet_undefined_neither τ O d .truth ρ t missing⟩

/-! ## Equality-guarded primitive quantifier vs. let-capture witnesses -/

section EqualityGuardedRewriteExamples
open PrimitiveExpressionExamples PrimitiveExpression Semantics Constraints DPGraph.Predicates

/-- Value targeted by `head1` at time `t` on `rewriteTrace`. -/
def head1Val (t : Nat) : Int :=
  if t = 0 then 5 else if t = 1 then 6 else if t = 2 then 7 else 1

/-- Admissible infinite-integer trace exercising all four rewrite cases:
- `t = 0`: `head1 (.inl 1) ↦ 5` (scalar), `head2 (.inl 2)` absent (`no x`)
- `t = 1`: `head1 (.inl 1) ↦ 6` (1-step increment `v ↦ v + 1`), `head2` absent
- `t = 2`: `head1 (.inl 1) ↦ 7` (breaks persistence for `5 ->> 7`), `head2` absent
- `t ≥ 3`: `head1 (.inl 1) ↦ 1`, `head2 (.inl 2) ↦ 2` (multi-valued `root.1.dref = {1, 2}`, sum `3`). -/
def rewriteTrace : Trace (Fin 3) Object where
  identities := PrimitiveExpressionExamples.pool
  live t := if t < 3 then Set.univ \ {Sum.inl 2} else Set.univ
  deref t d x y := d = 1 ∧
    ((x = Sum.inl 1 ∧ y = Sum.inr (head1Val t)) ∨
     (x = Sum.inl 2 ∧ 3 ≤ t ∧ y = Sum.inr 2))

noncomputable abbrev rewritePO :=
  PartialObservation.primitives PrimitiveExpressionExamples.model rewriteTrace integers

abbrev RewritePF (n : Nat) :=
  Formula (PrimitiveExpression.Atom (Fin 3)) (CollectionExpr (Fin 3)) n

def domInt {n : Nat} : CollectionExpr (Fin 3) n := .set (.extent 2)
def thisDref {n : Nat} : CollectionExpr (Fin 3) n := .set (.thisStep (.deref 1))
def rootAllDref {n : Nat} : CollectionExpr (Fin 3) n :=
  .set (.step (.deref 1) (.thisStep (.child 1)))

def head1Env : Environment Object 0 := .closed (Sum.inl 1)
def head2Env : Environment Object 0 := .closed (Sum.inl 2)
def rootEnv : Environment Object 0 := .closed (Sum.inl 0)

def eqNextInc : RewritePF 1 :=
  .atom (.integerEqual (.coerce thisDref)
    (.binary .add (.coerce (.set (.var 0))) (.literal 1)))

def eqNextPlusTwo : RewritePF 1 :=
  .atom (.integerEqual (.coerce thisDref)
    (.binary .add (.coerce (.set (.var 0))) (.literal 2)))

def guardPos : RewritePF 1 :=
  .atom (.less (.literal 0) (.coerce (.set (.var 0))))

def varRelEqLit (z : Int) : RewritePF 1 :=
  .atom (.equal (.set (.var 0)) (.literal z))

def divTenByVarPos : RewritePF 1 :=
  .atom (.less (.literal 0) (.binary .divide (.literal 10) (.coerce (.set (.var 0)))))

def extractVarSelfEq : RewritePF 1 :=
  .atom (.integerEqual (.extract (.set (.var 0))) (.extract (.set (.var 0))))

private theorem rewriteTrace_live_root (t : Nat) : (Sum.inl 0 : Object) ∈ rewriteTrace.live t := by
  by_cases h : t < 3 <;> simp [rewriteTrace, h]

private theorem rewriteTrace_live_head1 (t : Nat) : (Sum.inl 1 : Object) ∈ rewriteTrace.live t := by
  by_cases h : t < 3 <;> simp [rewriteTrace, h]

private theorem rewriteTrace_live_inr (t : Nat) (z : Int) : (Sum.inr z : Object) ∈ rewriteTrace.live t := by
  by_cases h : t < 3 <;> simp [rewriteTrace, h]

private theorem rewriteTrace_head2_live_iff (t : Nat) :
    (Sum.inl 2 : Object) ∈ rewriteTrace.live t ↔ 3 ≤ t := by
  by_cases h : t < 3
  · have hge : ¬ 3 ≤ t := by omega
    simp [rewriteTrace, h, hge]
  · have hge : 3 ≤ t := by omega
    simp [rewriteTrace, h, hge]

private theorem rewriteTrace_heads (t : Nat) (d : Fin 3) (x : Object) :
    x ∈ (rewriteTrace.raw PrimitiveExpressionExamples.model.toEffectiveCore t).head d ↔
      x ∈ rewriteTrace.live t ∧ PrimitiveExpressionExamples.pool.directType x = d := by
  simp [Trace.raw, rewriteTrace]

private theorem rewriteTrace_containment (t : Nat) (d : Fin 3) (p x : Object) :
    (rewriteTrace.raw PrimitiveExpressionExamples.model.toEffectiveCore t).contains d p x ↔
      p ∈ rewriteTrace.live t ∧ x ∈ rewriteTrace.live t ∧
      PrimitiveExpressionExamples.pool.parent x = some p ∧
      PrimitiveExpressionExamples.pool.directType x = d ∧ d ≠ 0 := by
  change (p ∈ rewriteTrace.live t ∧ x ∈ rewriteTrace.live t ∧
    PrimitiveExpressionExamples.pool.parent x = some p) ∧
    PrimitiveExpressionExamples.model.toEffectiveCore.Ancestor
      (PrimitiveExpressionExamples.pool.directType x) d ∧
    (if d = 0 then none else some (0 : Fin 3)) ≠ none ↔ _
  simp [PrimitiveExpressionExamples.ancestry, and_assoc]

-- [utest->req~behavioral-structural-compatibility~1]
theorem rewriteTrace_admissible :
    Structural.Admissible PrimitiveExpressionExamples.model rewriteTrace := by
  refine ⟨PrimitiveExpressionExamples.wellFormed, ?_⟩
  have hid := PrimitiveExpressionExamples.valid.identities
  constructor
  · exact ⟨hid.root_type, hid.root_only, hid.concrete, hid.root_parent,
      hid.parent_exists, hid.parent_typed⟩
  · exact rewriteTrace_live_root
  · intro t x p _ hp
    have hx : x ≠ Sum.inl 0 := by intro he; subst x; simp [rewriteTrace, PrimitiveExpressionExamples.pool] at hp
    have hpar : p = Sum.inl 0 := by simpa [rewriteTrace, PrimitiveExpressionExamples.pool, hx] using hp.symm
    subst p
    exact rewriteTrace_live_root t
  · intro t
    constructor
    · constructor
      · intro d p x h
        rw [rewriteTrace_containment] at h
        have hx : x ≠ Sum.inl 0 := by intro he; subst x; exact h.2.2.2.2 h.2.2.2.1.symm
        have hp : p = Sum.inl 0 := by simpa [PrimitiveExpressionExamples.pool, hx] using h.2.2.1.symm
        subst p
        exact ⟨(rewriteTrace_heads t d x).mpr ⟨h.2.1, h.2.2.2.1⟩, 0,
          by simp [PrimitiveExpressionExamples.model, h.2.2.2.2],
          (rewriteTrace_heads t 0 _).mpr ⟨rewriteTrace_live_root t, rfl⟩⟩
      · intro d x y h
        rcases h with ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, hge, rfl⟩⟩
        · exact ⟨(rewriteTrace_heads t 1 _).mpr ⟨rewriteTrace_live_head1 t, rfl⟩, 2, rfl,
            (rewriteTrace_heads t 2 _).mpr ⟨rewriteTrace_live_inr t _, rfl⟩⟩
        · exact ⟨(rewriteTrace_heads t 1 _).mpr ⟨(rewriteTrace_head2_live_iff t).mpr hge, rfl⟩,
            2, rfl, (rewriteTrace_heads t 2 _).mpr ⟨rewriteTrace_live_inr t _, rfl⟩⟩
    · intro x
      rw [rewriteTrace_heads]
      constructor
      · intro h
        cases x with
        | inl i => fin_cases i <;> simp_all [PrimitiveExpressionExamples.pool, PrimitiveExpressionExamples.model, rewriteTrace]
        | inr z => simp [PrimitiveExpressionExamples.pool, PrimitiveExpressionExamples.model] at h
      · rintro rfl
        exact ⟨rewriteTrace_live_root t, rfl⟩
    · intro d hd hx
      rw [rewriteTrace_heads] at hx
      exact hd hx.2.symm
    · intro d s hs; cases hs
    · intro d hd; cases hd
    · intro d p hd x hx
      rw [rewriteTrace_heads] at hx
      have hn : d ≠ 0 := by intro he; subst d; cases hd
      have hp : p = 0 := by simpa [PrimitiveExpressionExamples.model, hn] using hd.symm
      subst p
      have hnroot : x ≠ Sum.inl 0 := by intro he; subst x; exact hn hx.2.symm
      refine ⟨Sum.inl 0,
        (rewriteTrace_containment t d _ x).mpr
          ⟨rewriteTrace_live_root t, hx.1, by simp [PrimitiveExpressionExamples.pool, hnroot], hx.2, hn⟩,
        ?_⟩
      intro y hy
      have hpar := ((rewriteTrace_containment t d y x).mp hy).2.2.1
      simpa [PrimitiveExpressionExamples.pool, hnroot] using hpar.symm
    · intro d c hd x hx
      have he : d = 1 := by
        by_contra hn
        simp [PrimitiveExpressionExamples.model, hn, MCS.ReferenceTo.target] at hd
      subst d
      rw [rewriteTrace_heads] at hx
      cases x with
      | inl i =>
        fin_cases i
        · simp [PrimitiveExpressionExamples.pool] at hx
        · refine ⟨Sum.inr (head1Val t), ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩, ?_⟩
          rintro y ⟨_, ⟨_, rfl⟩ | ⟨hbad, _⟩⟩
          · rfl
          · cases hbad
        · have hge : 3 ≤ t := (rewriteTrace_head2_live_iff t).mp hx.1
          refine ⟨Sum.inr 2, ⟨rfl, Or.inr ⟨rfl, hge, rfl⟩⟩, ?_⟩
          rintro y ⟨_, ⟨hbad, _⟩ | ⟨_, _, rfl⟩⟩
          · cases hbad
          · rfl
      | inr z => simp [PrimitiveExpressionExamples.pool] at hx
    · intro d e x y z hy hz
      rcases hy with ⟨_, ⟨rfl, rfl⟩ | ⟨rfl, _, rfl⟩⟩ <;>
        rcases hz with ⟨_, ⟨h1, rfl⟩ | ⟨h2, _, rfl⟩⟩
      · rfl
      · cases h2
      · cases h1
      · rfl
    · intro d o ho hk
      have noSet : ∀ o, (PrimitiveExpressionExamples.model.family.reference o).kind ≠ .referenceSet := by decide
      exact (noSet o hk).elim
    · intro d p hd x hx; exact ⟨⟨{ toFun := Fin.elim0, inj' := fun i => Fin.elim0 i }⟩, trivial⟩
    · intro d hd x; exact ⟨⟨{ toFun := Fin.elim0, inj' := fun i => Fin.elim0 i }⟩, trivial⟩
    · intro d e x hd he
      rw [rewriteTrace_heads] at hd he
      exact Or.inl ((PrimitiveExpressionExamples.ancestry d e).mpr (hd.2.symm.trans he.2))
    · intro x hx
      by_cases hr : x = Sum.inl 0
      · subst x; exact .refl
      · exact Relation.ReflTransGen.single ⟨PrimitiveExpressionExamples.pool.directType x,
          (rewriteTrace_containment t _ _ x).mpr
            ⟨rewriteTrace_live_root t, hx,
              by change PrimitiveExpressionExamples.pool.parent x = some (Sum.inl 0); simp [PrimitiveExpressionExamples.pool, hr],
              rfl, by
                cases x with
                | inl i => fin_cases i <;> simp_all [PrimitiveExpressionExamples.pool]
                | inr z => simp [PrimitiveExpressionExamples.pool]⟩⟩

private theorem domInt_eval {n : Nat} (ρ : Environment Object n) (t : Nat) :
    collection PrimitiveExpressionExamples.model.toEffectiveCore
      (Structural.observed PrimitiveExpressionExamples.model rewriteTrace) integers ρ t domInt =
      some integers.domain := by
  simp only [domInt, collection, Option.some.injEq]
  ext x
  simp only [SetExpr.eval, Trace.raw, Structural.observed, rewriteTrace,
    PrimitiveExpressionExamples.ancestry, FormalCD.IntegerRealization.domain,
    Set.mem_range, Set.mem_ofPred_eq]
  cases x with
  | inl i =>
    fin_cases i <;> simp [PrimitiveExpressionExamples.pool, integers]
  | inr z =>
    constructor
    · intro _; exact ⟨z, rfl⟩
    · intro _; exact ⟨by by_cases h : t < 3 <;> simp [h], rfl⟩

private theorem owner_one_eq {o : Fin 3}
    (ho : InheritedReference.Owner PrimitiveExpressionExamples.model.family 1 o) : o = 1 := by
  cases ho with
  | declared _ => rfl
  | inherited hsup _ => simp [PrimitiveExpressionExamples.model] at hsup

private theorem head1Dref_eval (t : Nat) :
    collection PrimitiveExpressionExamples.model.toEffectiveCore
      (Structural.observed PrimitiveExpressionExamples.model rewriteTrace) integers head1Env t thisDref =
      some {Sum.inr (head1Val t)} := by
  simp only [thisDref, collection, Option.some.injEq]
  ext y
  simp only [SetExpr.eval, Step.image, Step.relation, Structural.observed, head1Env,
    Environment.closed, Set.mem_ofPred_eq, Set.mem_singleton_iff, exists_eq_left]
  constructor
  · rintro ⟨_, _, o, ho, _, h⟩
    have ho1 := owner_one_eq ho
    subst ho1
    rcases h with ⟨_, ⟨_, rfl⟩ | ⟨hbad, _⟩⟩
    · rfl
    · cases hbad
  · rintro rfl
    exact ⟨rewriteTrace_live_head1 t, rewriteTrace_live_inr t _,
      ⟨1, .declared (by simp [PrimitiveExpressionExamples.model]),
        (rewriteTrace_heads t 1 _).mpr ⟨rewriteTrace_live_head1 t, rfl⟩, rfl, Or.inl ⟨rfl, rfl⟩⟩⟩

private theorem head2Dref_eval_zero :
    collection PrimitiveExpressionExamples.model.toEffectiveCore
      (Structural.observed PrimitiveExpressionExamples.model rewriteTrace) integers head2Env 0 thisDref =
      some ∅ := by
  simp only [thisDref, collection, Option.some.injEq]
  ext y
  simp only [SetExpr.eval, Step.image, Step.relation, Structural.observed, head2Env,
    Environment.closed, Set.mem_ofPred_eq, Set.mem_singleton_iff, exists_eq_left,
    Set.mem_empty_iff_false, iff_false]
  rintro ⟨hlive, _, _⟩
  exact absurd ((rewriteTrace_head2_live_iff 0).mp hlive) (by omega)

private theorem rootAllDref_eval_three :
    collection PrimitiveExpressionExamples.model.toEffectiveCore
      (Structural.observed PrimitiveExpressionExamples.model rewriteTrace) integers rootEnv 3 rootAllDref =
      some {Sum.inr 1, Sum.inr 2} := by
  simp only [rootAllDref, collection, Option.some.injEq]
  ext y
  simp only [SetExpr.eval, Step.image, Step.relation, Structural.observed, rootEnv,
    Environment.closed, Set.mem_ofPred_eq, Set.mem_singleton_iff, Set.mem_insert_iff, exists_eq_left]
  constructor
  · rintro ⟨x, _, _, _, o, ho, _, h⟩
    have ho1 := owner_one_eq ho
    subst ho1
    rcases h with ⟨_, ⟨rfl, rfl⟩ | ⟨rfl, _, rfl⟩⟩
    · exact Or.inl rfl
    · exact Or.inr rfl
  · rintro (rfl | rfl)
    · refine ⟨Sum.inl 1, ?_, rewriteTrace_live_head1 3, rewriteTrace_live_inr 3 1,
        ⟨1, .declared (by simp [PrimitiveExpressionExamples.model]),
          (rewriteTrace_heads 3 1 _).mpr ⟨rewriteTrace_live_head1 3, rfl⟩, rfl, Or.inl ⟨rfl, rfl⟩⟩⟩
      exact ⟨⟨rewriteTrace_live_root 3, rewriteTrace_live_head1 3, rfl⟩,
        .refl, by simp [PrimitiveExpressionExamples.model]⟩
    · refine ⟨Sum.inl 2, ?_, (rewriteTrace_head2_live_iff 3).mpr le_rfl, rewriteTrace_live_inr 3 2,
        ⟨1, .declared (by simp [PrimitiveExpressionExamples.model]),
          (rewriteTrace_heads 3 1 _).mpr ⟨(rewriteTrace_head2_live_iff 3).mpr le_rfl, rfl⟩,
          rfl, Or.inr ⟨rfl, le_rfl, rfl⟩⟩⟩
      exact ⟨⟨rewriteTrace_live_root 3, (rewriteTrace_head2_live_iff 3).mpr le_rfl, rfl⟩,
        .refl, by simp [PrimitiveExpressionExamples.model]⟩

private theorem coerce_var0_singleton {n : Nat} (ρ : Environment Object n) (z : Int) (t : Nat) :
    integer PrimitiveExpressionExamples.model.toEffectiveCore
      (Structural.observed PrimitiveExpressionExamples.model rewriteTrace) integers
      (ρ.push {Sum.inr z}) t (.coerce (.set (.var 0))) = some z := by
  rw [coerce_eval]
  have heq : collection PrimitiveExpressionExamples.model.toEffectiveCore
      (Structural.observed PrimitiveExpressionExamples.model rewriteTrace) integers
      (ρ.push {Sum.inr z}) t (.set (.var 0)) = some {integers.encode z} := rfl
  rw [heq, Option.bind_some, IntegerObservation.coerce_singleton]

private theorem integer_binary_eval {n : Nat} (ρ : Environment Object n) (t : Nat)
    (op : Arithmetic.Binary) (a b : IntegerExpr (Fin 3) n) :
    integer PrimitiveExpressionExamples.model.toEffectiveCore
      (Structural.observed PrimitiveExpressionExamples.model rewriteTrace) integers ρ t
      (.binary op a b) =
      op.eval
        (integer PrimitiveExpressionExamples.model.toEffectiveCore
          (Structural.observed PrimitiveExpressionExamples.model rewriteTrace) integers ρ t a)
        (integer PrimitiveExpressionExamples.model.toEffectiveCore
          (Structural.observed PrimitiveExpressionExamples.model rewriteTrace) integers ρ t b) := by
  unfold integer
  simp only [integerValue, Option.map_map]
  cases op.eval
      (Option.map ULift.down
        (integerValue PrimitiveExpressionExamples.model.toEffectiveCore
          (Structural.observed PrimitiveExpressionExamples.model rewriteTrace) integers ρ t a))
      (Option.map ULift.down
        (integerValue PrimitiveExpressionExamples.model.toEffectiveCore
          (Structural.observed PrimitiveExpressionExamples.model rewriteTrace) integers ρ t b)) <;> rfl

private theorem head1_coerce_thisDref (S : Set Object) (t : Nat) :
    integer PrimitiveExpressionExamples.model.toEffectiveCore
      (Structural.observed PrimitiveExpressionExamples.model rewriteTrace) integers
      (head1Env.push S) t (.coerce thisDref) = some (head1Val t) := by
  have hcol : collection PrimitiveExpressionExamples.model.toEffectiveCore
      (Structural.observed PrimitiveExpressionExamples.model rewriteTrace) integers
      (head1Env.push S) t thisDref = some {integers.encode (head1Val t)} := by
    simpa [thisDref, shiftCollection, renameCollection, SetExpr.shift, SetExpr.rename, integers] using
      (collection_shift PrimitiveExpressionExamples.model.toEffectiveCore
        (Structural.observed PrimitiveExpressionExamples.model rewriteTrace) integers
        head1Env S t thisDref).trans (head1Dref_eval t)
  rw [coerce_eval, hcol, Option.bind_some, IntegerObservation.coerce_singleton]

private theorem eqNextInc_eval (z : Int) (t : Nat) :
    rewritePO.atom (.integerEqual (.coerce thisDref)
        (.binary .add (.coerce (.set (.var 0))) (.literal 1)))
      (head1Env.push {Sum.inr z}) t = some (head1Val t = z + 1) := by
  simp only [rewritePO, PartialObservation.primitives, Atom.eval]
  rw [head1_coerce_thisDref, integer_binary_eval, coerce_var0_singleton]
  rfl

private theorem eqNextInc_defined (v : Object) (hv : v ∈ integers.domain) (t : Nat) :
    eqNextInc.Defined rewriteTrace rewritePO (head1Env.push {v}) t := by
  rcases hv with ⟨z, rfl⟩
  exact ⟨head1Val t = z + 1, eqNextInc_eval z t⟩

private theorem varRelEqLit_defined (z : Int) (ρ : Environment Object 0)
    (S : Set Object) (t : Nat) :
    (varRelEqLit z).Defined rewriteTrace rewritePO (ρ.push S) t :=
  ⟨S = {integers.encode z}, by
    simp [rewritePO, PartialObservation.primitives, Atom.eval, collection,
      SetExpr.eval, Environment.push_zero]⟩

-- [utest->req~behavioral-environments~1]
-- [utest->req~behavioral-transition-sugar~1]
/-- Positive scalar increment transition (`all v : integer | (this = v --> this = v + 1)`
vs. `let v = this.dref in X (this = v + 1)`): both agree and hold on `rewriteTrace`
at `t = 0` (`5 → 6`). -/
theorem scalar_increment_transition_agrees :
    let q : RewritePF 0 := .quant .all domInt
      ((Transitions.Chain.link (.atom (Formula.relEqAtom thisDref)) none .immediate
        (.stop eqNextInc)).expand .truth)
    let l : RewritePF 0 := .letSet thisDref (.next eqNextInc)
    (q.Satisfies rewriteTrace rewritePO true head1Env 0 ↔
      l.Satisfies rewriteTrace rewritePO true head1Env 0) ∧
    l.Satisfies rewriteTrace rewritePO true head1Env 0 := by
  have hx0 : collection PrimitiveExpressionExamples.model.toEffectiveCore
      (Structural.observed PrimitiveExpressionExamples.model rewriteTrace) integers head1Env 0 thisDref =
      some {integers.encode 5} := head1Dref_eval 0
  have hiff :
      (Formula.quant .all domInt (.implies (.atom (Formula.relEqAtom thisDref)) (.next eqNextInc))).Satisfies
        rewriteTrace rewritePO true head1Env 0 ↔
      (Formula.letSet thisDref (.next eqNextInc)).Satisfies rewriteTrace rewritePO true head1Env 0 :=
    Formula.prim_relEq_singleton_satisfies_iff_letSet PrimitiveExpressionExamples.model rewriteTrace
      integers domInt thisDref (.next eqNextInc) true head1Env 0 (z := 5)
      (domInt_eval head1Env 0) hx0 (fun v hv _ => eqNextInc_defined v hv 1)
  refine ⟨by simpa [Transitions.Chain.expand, Transitions.precondition, Transitions.step,
    Transitions.Chain.sequence_stop] using hiff, ?_⟩
  refine ⟨⟨{Sum.inr 5}, hx0, fun _ => eqNextInc_defined (Sum.inr 5) ⟨5, rfl⟩ 1⟩, ?_⟩
  intro _
  have hlhs : rewritePO.canonical.domain thisDref head1Env 0 = {Sum.inr 5} := by
    simp [rewritePO, PartialObservation.canonical, PartialObservation.complete,
      PartialObservation.primitives, head1Dref_eval 0, head1Val]
  rw [hlhs]
  change rewritePO.canonical.atom _ (head1Env.push {Sum.inr 5}) 1
  simp [PartialObservation.canonical, PartialObservation.complete, eqNextInc_eval, head1Val]

-- [utest->req~behavioral-environments~1]
-- [utest->req~behavioral-transition-sugar~1]
/-- Guarded immediate transition (`all v : integer | (this = v -[ v > 0 ]-> this = v + 1)`
vs. `let v = this.dref in (v > 0 => X (this = v + 1))`): both agree and hold at `t = 0`. -/
theorem guarded_immediate_transition_agrees :
    let q : RewritePF 0 := .quant .all domInt
      ((Transitions.Chain.link (.atom (Formula.relEqAtom thisDref)) (some guardPos) .immediate
        (.stop eqNextInc)).expand .truth)
    let l : RewritePF 0 := .letSet thisDref (.implies guardPos (.next eqNextInc))
    (q.Satisfies rewriteTrace rewritePO true head1Env 0 ↔
      l.Satisfies rewriteTrace rewritePO true head1Env 0) ∧
    l.Satisfies rewriteTrace rewritePO true head1Env 0 := by
  have hx0 : collection PrimitiveExpressionExamples.model.toEffectiveCore
      (Structural.observed PrimitiveExpressionExamples.model rewriteTrace) integers head1Env 0 thisDref =
      some {integers.encode 5} := head1Dref_eval 0
  have hgdef : ∀ v ∈ integers.domain, guardPos.Defined rewriteTrace rewritePO (head1Env.push {v}) 0 := by
    rintro v ⟨z, rfl⟩
    refine ⟨(0 : Int) < z, ?_⟩
    simp only [rewritePO, PartialObservation.primitives, Atom.eval]
    change Constraints.lift₂ (· < ·) _
      (integer PrimitiveExpressionExamples.model.toEffectiveCore
        (Structural.observed PrimitiveExpressionExamples.model rewriteTrace) integers
        (head1Env.push {Sum.inr z}) 0 (.coerce (.set (.var 0)))) = some ((0 : Int) < z)
    rw [coerce_var0_singleton]
    rfl
  have hiff :
      (Formula.quant .all domInt
        (.implies (.and (.atom (Formula.relEqAtom thisDref)) guardPos) (.next eqNextInc))).Satisfies
        rewriteTrace rewritePO true head1Env 0 ↔
      (Formula.letSet thisDref (.implies guardPos (.next eqNextInc))).Satisfies
        rewriteTrace rewritePO true head1Env 0 := by
    refine Formula.quant_all_implies_and_satisfies_iff_letSet rewriteTrace rewritePO domInt thisDref
      (Formula.relEqAtom thisDref) guardPos (.next eqNextInc) true head1Env 0
      (domInt_eval head1Env 0) ⟨5, rfl⟩ hx0 ?_ ?_ hgdef
      (fun v hv _ => eqNextInc_defined v hv 1)
    · intro v _
      exact ⟨{integers.encode 5} = {v}, by
        simp only [rewritePO, PartialObservation.primitives, Formula.relEqAtom, Atom.eval,
          collection_shift, hx0, collection, SetExpr.eval, Environment.push_zero,
          Option.bind_some, Option.map_some]
        rfl⟩
    · intro v _
      simp [rewritePO, PartialObservation.canonical, PartialObservation.complete,
        PartialObservation.primitives, Formula.relEqAtom, Atom.eval,
        collection_shift, hx0, collection, SetExpr.eval, Environment.push_zero]
      exact eq_comm
  refine ⟨by simpa [Transitions.Chain.expand, Transitions.precondition, Transitions.step,
    Transitions.Chain.sequence_stop] using hiff, ?_⟩
  refine ⟨⟨{Sum.inr 5}, hx0, hgdef (Sum.inr 5) ⟨5, rfl⟩,
    fun _ => eqNextInc_defined (Sum.inr 5) ⟨5, rfl⟩ 1⟩, ?_⟩
  have hnext := scalar_increment_transition_agrees.2.2
  simp only [Formula.denote, ↓reduceIte] at hnext ⊢
  exact Or.inr hnext

-- [utest->req~behavioral-transition-sugar~1]
/-- Eventual transition persistence boundary (`this = v ->> this = v + 2` on `5 → 6 → 7`):
retaining `this = v` in the `strongUntil` persistence LHS matches the quantifier (both fail
because `t = 1` has `6 ≠ 5`), whereas dropping `this = v` to `True U (this = v + 2)`
unsoundly succeeds at `t = 2`. -/
theorem eventual_transition_persistence_boundary :
    let q : RewritePF 0 := .quant .all domInt
      ((Transitions.Chain.link (.atom (Formula.relEqAtom thisDref)) none .eventual
        (.stop eqNextPlusTwo)).expand .truth)
    let lKeep : RewritePF 0 :=
      .letSet thisDref (.strongUntil (.and .truth (.atom (Formula.relEqAtom thisDref))) eqNextPlusTwo)
    let lDrop : RewritePF 0 := .letSet thisDref (.strongUntil .truth eqNextPlusTwo)
    (q.denote rewriteTrace rewritePO.canonical true head1Env 0 ↔
      lKeep.denote rewriteTrace rewritePO.canonical true head1Env 0) ∧
    ¬ lKeep.denote rewriteTrace rewritePO.canonical true head1Env 0 ∧
    lDrop.denote rewriteTrace rewritePO.canonical true head1Env 0 := by
  have hx0 : collection PrimitiveExpressionExamples.model.toEffectiveCore
      (Structural.observed PrimitiveExpressionExamples.model rewriteTrace) integers head1Env 0 thisDref =
      some {Sum.inr 5} := head1Dref_eval 0
  have hlhs : rewritePO.canonical.domain thisDref head1Env 0 = {Sum.inr 5} := by
    simp [rewritePO, PartialObservation.canonical, PartialObservation.complete,
      PartialObservation.primitives, hx0]
  have hiff :
      (Formula.quant .all domInt
        ((Transitions.Chain.link (.atom (Formula.relEqAtom thisDref)) none .eventual
          (.stop eqNextPlusTwo)).expand .truth)).denote rewriteTrace rewritePO.canonical true head1Env 0 ↔
      (Formula.letSet thisDref
        (.strongUntil (.and .truth (.atom (Formula.relEqAtom thisDref))) eqNextPlusTwo)).denote
        rewriteTrace rewritePO.canonical true head1Env 0 := by
    refine Formula.quant_all_transition_eventual_iff_letSet rewriteTrace rewritePO.canonical domInt thisDref
      .truth (Formula.relEqAtom thisDref) none eqNextPlusTwo true head1Env 0 (w := Sum.inr 5) ?_ ?_ hlhs
    · rw [show rewritePO.canonical.domain domInt head1Env 0 = integers.domain by
        simp [rewritePO, PartialObservation.canonical, PartialObservation.complete,
          PartialObservation.primitives, domInt_eval head1Env 0]]
      exact ⟨5, rfl⟩
    · intro v _
      simp [rewritePO, PartialObservation.canonical, PartialObservation.complete,
        PartialObservation.primitives, Formula.relEqAtom, Atom.eval,
        collection_shift, hx0, collection, SetExpr.eval, Environment.push_zero, eq_comm]
  have hparent : ∀ j, rewriteTrace.ParentPresent head1Env.this j := fun j =>
    Or.inr ⟨Sum.inl 0, rfl, rewriteTrace_live_root j⟩
  have hplus2 : ∀ j,
      eqNextPlusTwo.denote rewriteTrace rewritePO.canonical true (head1Env.push {Sum.inr 5}) j ↔
        head1Val j = 7 := by
    intro j
    have hval : rewritePO.atom (.integerEqual (.coerce thisDref)
        (.binary .add (.coerce (.set (.var 0))) (.literal 2))) (head1Env.push {Sum.inr 5}) j =
        some (head1Val j = 5 + 2) := by
      simp only [rewritePO, PartialObservation.primitives, Atom.eval]
      rw [head1_coerce_thisDref, integer_binary_eval, coerce_var0_singleton]
      rfl
    simp [Formula.denote, polarity, PartialObservation.canonical, PartialObservation.complete,
      eqNextPlusTwo, hval]
  refine ⟨hiff, ?_, ?_⟩
  · intro h
    simp only [Formula.denote, hlhs, Lifetime.strongUntil] at h
    rcases h with ⟨j, _, hstop, hprev⟩
    have hj2 : ¬ j = 0 ∧ ¬ j = 1 := by
      rcases hstop with hnp | hsat
      · exact (hnp (hparent j)).elim
      · rw [hplus2 j] at hsat
        constructor <;> (rintro rfl; simp [head1Val] at hsat)
    have h1lt : 1 < j := by omega
    have hkeep1 := (hprev 1 (by omega) h1lt).2.2
    simp only [polarity, ↓reduceIte, PartialObservation.canonical,
      PartialObservation.complete, rewritePO, PartialObservation.primitives, Formula.relEqAtom, Atom.eval,
      collection_shift, head1Dref_eval 1, head1Val, collection, SetExpr.eval, Environment.push_zero,
      Option.bind_some, Option.map_some, Option.getD_some, Set.singleton_eq_singleton_iff] at hkeep1
    cases hkeep1
  · simp only [Formula.denote, hlhs, Lifetime.strongUntil]
    refine ⟨2, by omega, Or.inr ((hplus2 2).mpr (by simp [head1Val])),
      fun k _ _ => ⟨hparent k, trivial⟩⟩

-- [utest->req~behavioral-environments~1]
-- [utest->req~behavioral-reference-atoms~1]
/-- Item 1 (absent LHS `no x` under relational equality): `all` and `some x => let v = x`
both succeed vacuously, whereas bare `let v = x in (v = 1)` fails (`∅ ≠ {1}`). -/
theorem absent_lhs_relEq_vs_let :
    let q : RewritePF 0 :=
      .quant .all domInt (.implies (.atom (Formula.relEqAtom thisDref)) (varRelEqLit 1))
    let lGuarded : RewritePF 0 :=
      .implies (.atom (.inhabited thisDref)) (.letSet thisDref (varRelEqLit 1))
    let lBare : RewritePF 0 := .letSet thisDref (varRelEqLit 1)
    q.Satisfies rewriteTrace rewritePO true head2Env 0 ∧
    lGuarded.Satisfies rewriteTrace rewritePO true head2Env 0 ∧
    ¬ lBare.Satisfies rewriteTrace rewritePO true head2Env 0 := by
  have hiff := Formula.prim_relEq_subsingleton_satisfies_iff_inhabited_letSet
    PrimitiveExpressionExamples.model rewriteTrace integers domInt thisDref (varRelEqLit 1)
    true head2Env 0 (domInt_eval head2Env 0) head2Dref_eval_zero
    Set.subsingleton_empty (Set.empty_subset _)
    (fun v _ => varRelEqLit_defined 1 head2Env {v} 0)
    (fun _ => varRelEqLit_defined 1 head2Env ∅ 0)
  have hq : (Formula.quant .all domInt
      (.implies (.atom (Formula.relEqAtom thisDref)) (varRelEqLit 1))).Satisfies
      rewriteTrace rewritePO true head2Env 0 := by
    refine ⟨⟨integers.domain, domInt_eval head2Env 0, fun v _ =>
      ⟨⟨∅ = {v}, by
        simp only [rewritePO, PartialObservation.primitives, Formula.relEqAtom, Atom.eval,
          collection_shift, head2Dref_eval_zero, collection, SetExpr.eval, Environment.push_zero,
          Option.bind_some, Option.map_some]
        rfl⟩,
        varRelEqLit_defined 1 head2Env {v} 0⟩⟩, ?_⟩
    exact (Formula.prim_relEq_nonSingleton_vacuous_denote PrimitiveExpressionExamples.model
      rewriteTrace integers domInt thisDref (varRelEqLit 1) true head2Env 0
      (domInt_eval head2Env 0) head2Dref_eval_zero
      (fun v _ h => Set.singleton_ne_empty v h.symm)).mpr trivial
  refine ⟨hq, hiff.mp hq, ?_⟩
  intro hbare
  have htr := hbare.2
  simp only [Formula.denote, polarity, ↓reduceIte, PartialObservation.canonical,
    PartialObservation.complete, rewritePO, PartialObservation.primitives, head2Dref_eval_zero,
    Option.getD_some, varRelEqLit, Atom.eval, collection, SetExpr.eval, Environment.push_zero,
    Option.bind_some, Option.map_some] at htr
  exact Set.singleton_ne_empty (integers.encode 1) htr.symm

-- [utest->req~behavioral-integer-coercion~1]
-- [utest->req~behavioral-environments~1]
/-- Item 1 (absent LHS `no x` under coerced equality): `coerce ∅ = some 0` binds `v = 0`
(NOT vacuous!), so `all` agrees with `let v = .integer (.coerce x)` (holding for `v = 0`
and failing for `v = 1`), while `some x => let ...` disagrees on `v = 1`. -/
theorem absent_lhs_coerceEq_binds_zero :
    let qZero : RewritePF 0 :=
      .quant .all domInt (.implies (.atom (Formula.coerceEqAtom thisDref)) (varRelEqLit 0))
    let qOne : RewritePF 0 :=
      .quant .all domInt (.implies (.atom (Formula.coerceEqAtom thisDref)) (varRelEqLit 1))
    let lCoerceZero : RewritePF 0 := .letSet (.integer (.coerce thisDref)) (varRelEqLit 0)
    let lGuardedOne : RewritePF 0 := .implies (.atom (.inhabited thisDref))
      (.letSet (.integer (.coerce thisDref)) (varRelEqLit 1))
    qZero.Satisfies rewriteTrace rewritePO true head2Env 0 ∧
    lCoerceZero.Satisfies rewriteTrace rewritePO true head2Env 0 ∧
    ¬ qOne.Satisfies rewriteTrace rewritePO true head2Env 0 ∧
    lGuardedOne.Satisfies rewriteTrace rewritePO true head2Env 0 := by
  have hzero := Formula.prim_coerceEq_empty_binds_zero PrimitiveExpressionExamples.model
    rewriteTrace integers domInt thisDref (varRelEqLit 0) true head2Env 0
    (domInt_eval head2Env 0) head2Dref_eval_zero (fun v _ => varRelEqLit_defined 0 head2Env {v} 0)
  have hone := Formula.prim_coerceEq_empty_binds_zero PrimitiveExpressionExamples.model
    rewriteTrace integers domInt thisDref (varRelEqLit 1) true head2Env 0
    (domInt_eval head2Env 0) head2Dref_eval_zero (fun v _ => varRelEqLit_defined 1 head2Env {v} 0)
  have hcz := Formula.prim_coerceEq_finite_satisfies_iff_letSet_coerce PrimitiveExpressionExamples.model
    rewriteTrace integers domInt thisDref (varRelEqLit 0) true head2Env 0
    (domInt_eval head2Env 0) head2Dref_eval_zero Set.finite_empty (Set.empty_subset _)
    (fun v _ => varRelEqLit_defined 0 head2Env {v} 0)
  have hqz : (Formula.quant .all domInt
      (.implies (.atom (Formula.coerceEqAtom thisDref)) (varRelEqLit 0))).Satisfies
      rewriteTrace rewritePO true head2Env 0 :=
    hzero.mpr ⟨varRelEqLit_defined 0 head2Env {integers.encode 0} 0, by
      simp [Formula.denote, polarity, PartialObservation.canonical, PartialObservation.complete,
        PartialObservation.primitives, varRelEqLit, Atom.eval, collection, SetExpr.eval,
        Environment.push_zero]⟩
  refine ⟨hqz, hcz.mp hqz, ?_, ?_⟩
  · intro hbad
    have h1 := (hone.mp hbad).2
    simp only [Formula.denote, polarity, ↓reduceIte, PartialObservation.canonical,
      PartialObservation.complete, PartialObservation.primitives, varRelEqLit, Atom.eval,
      collection, SetExpr.eval, Environment.push_zero, Option.bind_some, Option.map_some,
      Option.getD_some, Set.singleton_eq_singleton_iff] at h1
    have h01 : (0 : Int) = 1 := integers.encode.injective h1
    omega
  · have hcol : collection PrimitiveExpressionExamples.model.toEffectiveCore
        (Structural.observed PrimitiveExpressionExamples.model rewriteTrace) integers head2Env 0
        (.integer (.coerce thisDref)) = some {integers.encode 0} := by
      simp [collection, integerValue, head2Dref_eval_zero, IntegerObservation.coerce_empty]
    refine ⟨⟨⟨(∅ : Set Object).Nonempty, by
      simp [rewritePO, PartialObservation.primitives, Atom.eval, head2Dref_eval_zero]⟩,
      {integers.encode 0}, hcol, varRelEqLit_defined 1 head2Env {integers.encode 0} 0⟩, ?_⟩
    exact Or.inl (by
      simp [Formula.denote, polarity, PartialObservation.canonical, PartialObservation.complete,
        rewritePO, PartialObservation.primitives, Atom.eval, head2Dref_eval_zero])

-- [utest->req~behavioral-reference-atoms~1]
/-- Item 1 (absent LHS `no x` under strict extraction): `extract ∅ = none`, so `all`,
`let v = .integer (.extract x)`, and `some x => let v = .integer (.extract x)` are ALL
undefined (`¬ Defined`), failing `Satisfies` in both signs. -/
theorem absent_lhs_extractEq_undefined :
    let q : RewritePF 0 := .quant .all domInt (.implies (.atom (Formula.extractEqAtom thisDref)) .truth)
    let l : RewritePF 0 := .letSet (.integer (.extract thisDref)) .truth
    let g : RewritePF 0 := .implies (.atom (.inhabited thisDref)) l
    ¬ q.Defined rewriteTrace rewritePO head2Env 0 ∧
    ¬ l.Defined rewriteTrace rewritePO head2Env 0 ∧
    ¬ g.Defined rewriteTrace rewritePO head2Env 0 :=
  Formula.prim_extractEq_nonSingleton_undefined PrimitiveExpressionExamples.model rewriteTrace
    integers domInt thisDref .truth head2Env 0 (domInt_eval head2Env 0) head2Dref_eval_zero
    (fun z h => Set.singleton_ne_empty (integers.encode z) h.symm)

-- [utest->req~behavioral-environments~1]
-- [utest->req~behavioral-reference-atoms~1]
/-- Item 2 (multi-valued LHS `{1, 2}` under relational equality): `all` succeeds vacuously
(`{1, 2} ≠ {v}`), while BOTH bare `let v = x` AND `some x => let v = x` fail! -/
theorem multivalued_lhs_relEq_vs_some_let :
    let q : RewritePF 0 :=
      .quant .all domInt (.implies (.atom (Formula.relEqAtom rootAllDref)) (varRelEqLit 99))
    let lBare : RewritePF 0 := .letSet rootAllDref (varRelEqLit 99)
    let lGuarded : RewritePF 0 := .implies (.atom (.inhabited rootAllDref)) lBare
    q.Satisfies rewriteTrace rewritePO true rootEnv 3 ∧
    ¬ lBare.Satisfies rewriteTrace rewritePO true rootEnv 3 ∧
    ¬ lGuarded.Satisfies rewriteTrace rewritePO true rootEnv 3 := by
  have hnotSing : ∀ v ∈ integers.domain, ({Sum.inr 1, Sum.inr 2} : Set Object) ≠ {v} := by
    intro v _ h
    have h1 : (Sum.inr 1 : Object) ∈ ({v} : Set Object) := h ▸ Set.mem_insert _ _
    have h2 : (Sum.inr 2 : Object) ∈ ({v} : Set Object) := h ▸ Set.mem_insert_of_mem _ rfl
    have heq : (Sum.inr 1 : Object) = Sum.inr 2 :=
      (Set.mem_singleton_iff.mp h1).trans (Set.mem_singleton_iff.mp h2).symm
    cases heq
  have hq : (Formula.quant .all domInt
      (.implies (.atom (Formula.relEqAtom rootAllDref)) (varRelEqLit 99))).Satisfies
      rewriteTrace rewritePO true rootEnv 3 := by
    refine ⟨⟨integers.domain, domInt_eval rootEnv 3, fun v _ =>
      ⟨⟨({Sum.inr 1, Sum.inr 2} : Set Object) = {v}, by
        simp [rewritePO, PartialObservation.primitives, Formula.relEqAtom, Atom.eval,
          collection_shift, rootAllDref_eval_three, collection, SetExpr.eval, Environment.push_zero]⟩,
        varRelEqLit_defined 99 rootEnv {v} 3⟩⟩, ?_⟩
    exact (Formula.prim_relEq_nonSingleton_vacuous_denote PrimitiveExpressionExamples.model
      rewriteTrace integers domInt rootAllDref (varRelEqLit 99) true rootEnv 3
      (domInt_eval rootEnv 3) rootAllDref_eval_three hnotSing).mpr trivial
  have hne : ({Sum.inr 1, Sum.inr 2} : Set Object) ≠ {integers.encode 99} :=
    hnotSing (integers.encode 99) ⟨99, rfl⟩
  have hbare_not : ¬ (Formula.letSet rootAllDref (varRelEqLit 99)).Satisfies
      rewriteTrace rewritePO true rootEnv 3 := by
    intro hb
    have htr := hb.2
    simp only [Formula.denote, polarity, ↓reduceIte, PartialObservation.canonical,
      PartialObservation.complete, rewritePO, PartialObservation.primitives, rootAllDref_eval_three,
      Option.getD_some, varRelEqLit, Atom.eval, collection, SetExpr.eval, Environment.push_zero,
      Option.bind_some, Option.map_some] at htr
    exact hne htr
  refine ⟨hq, hbare_not, ?_⟩
  intro hg
  rcases hg.2 with hno | hlet
  · apply hno
    simp only [PartialObservation.canonical, PartialObservation.complete, rewritePO,
      PartialObservation.primitives, Atom.eval, rootAllDref_eval_three, Option.map_some,
      Option.getD_some]
    exact ⟨Sum.inr 1, Set.mem_insert _ _⟩
  · exact hbare_not ⟨hg.1.2, hlet⟩

-- [utest->req~behavioral-integer-coercion~1]
-- [utest->req~behavioral-reference-atoms~1]
/-- Item 2 (multi-valued LHS `{1, 2}` under coerced vs. strict extraction):
coerced `all` binds the sum `3` and matches `let v = .integer (.coerce x)` (differing
from bare `let v = x`, which binds the 2-element set `{1, 2}`), while strict `extract`
is undefined (`¬ Defined`). -/
theorem multivalued_lhs_coerce_sums_and_extract_undefined :
    let qCoerce : RewritePF 0 :=
      .quant .all domInt (.implies (.atom (Formula.coerceEqAtom rootAllDref)) (varRelEqLit 3))
    let lCoerce : RewritePF 0 := .letSet (.integer (.coerce rootAllDref)) (varRelEqLit 3)
    let lBare : RewritePF 0 := .letSet rootAllDref (varRelEqLit 3)
    let qExtract : RewritePF 0 :=
      .quant .all domInt (.implies (.atom (Formula.extractEqAtom rootAllDref)) .truth)
    qCoerce.Satisfies rewriteTrace rewritePO true rootEnv 3 ∧
    lCoerce.Satisfies rewriteTrace rewritePO true rootEnv 3 ∧
    ¬ lBare.Satisfies rewriteTrace rewritePO true rootEnv 3 ∧
    ¬ qExtract.Defined rewriteTrace rewritePO rootEnv 3 := by
  have hfin : ({Sum.inr 1, Sum.inr 2} : Set Object).Finite :=
    (Set.finite_singleton _).insert _
  have htyped : ({Sum.inr 1, Sum.inr 2} : Set Object) ⊆ integers.domain := by
    rintro x (rfl | rfl)
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩
  have hsum : IntegerObservation.coerce integers ({Sum.inr 1, Sum.inr 2} : Set Object) = some 3 := by
    rw [IntegerObservation.coerce_finite integers hfin htyped]
    have hfs : hfin.toFinset = {Sum.inr 1, Sum.inr 2} := by
      ext x; simp
    rw [hfs, Finset.sum_pair (by intro h; cases h)]
    rfl
  have hcol : collection PrimitiveExpressionExamples.model.toEffectiveCore
      (Structural.observed PrimitiveExpressionExamples.model rewriteTrace) integers rootEnv 3
      (.integer (.coerce rootAllDref)) = some {integers.encode 3} := by
    simp [collection, integerValue, rootAllDref_eval_three, hsum]
  have hlc : (Formula.letSet (.integer (.coerce rootAllDref)) (varRelEqLit 3)).Satisfies
      rewriteTrace rewritePO true rootEnv 3 := by
    refine ⟨⟨{integers.encode 3}, hcol, varRelEqLit_defined 3 rootEnv {integers.encode 3} 3⟩, ?_⟩
    have hcdom : rewritePO.canonical.domain (.integer (.coerce rootAllDref)) rootEnv 3 =
        {integers.encode 3} := by
      simp [rewritePO, PartialObservation.canonical, PartialObservation.complete,
        PartialObservation.primitives, hcol]
    change (varRelEqLit 3).denote rewriteTrace rewritePO.canonical true
      (rootEnv.push (rewritePO.canonical.domain (.integer (.coerce rootAllDref)) rootEnv 3)) 3
    rw [hcdom]
    simp [Formula.denote, polarity, PartialObservation.canonical, PartialObservation.complete,
      rewritePO, PartialObservation.primitives, varRelEqLit, Atom.eval, collection, SetExpr.eval,
      Environment.push_zero]
  have hiff := Formula.prim_coerceEq_finite_satisfies_iff_letSet_coerce
    PrimitiveExpressionExamples.model rewriteTrace integers domInt rootAllDref (varRelEqLit 3)
    true rootEnv 3 (domInt_eval rootEnv 3) rootAllDref_eval_three hfin htyped
    (fun v _ => varRelEqLit_defined 3 rootEnv {v} 3)
  have hbare_not : ¬ (Formula.letSet rootAllDref (varRelEqLit 3)).Satisfies
      rewriteTrace rewritePO true rootEnv 3 := by
    intro hb
    have htr := hb.2
    simp only [Formula.denote, polarity, ↓reduceIte, PartialObservation.canonical,
      PartialObservation.complete, rewritePO, PartialObservation.primitives, rootAllDref_eval_three,
      Option.getD_some, varRelEqLit, Atom.eval, collection, SetExpr.eval, Environment.push_zero,
      Option.bind_some, Option.map_some] at htr
    have h1 : (Sum.inr 1 : Object) ∈ ({integers.encode 3} : Set Object) := htr ▸ Set.mem_insert _ _
    have h13 : (1 : Int) = 3 := integers.encode.injective (Set.mem_singleton_iff.mp h1)
    omega
  have hnotSing : ∀ z : Int, ({Sum.inr 1, Sum.inr 2} : Set Object) ≠ {integers.encode z} := by
    intro z h
    have h1 : (Sum.inr 1 : Object) ∈ ({integers.encode z} : Set Object) := h ▸ Set.mem_insert _ _
    have h2 : (Sum.inr 2 : Object) ∈ ({integers.encode z} : Set Object) := h ▸ Set.mem_insert_of_mem _ rfl
    have heq : (Sum.inr 1 : Object) = Sum.inr 2 :=
      (Set.mem_singleton_iff.mp h1).trans (Set.mem_singleton_iff.mp h2).symm
    cases heq
  exact ⟨hiff.mpr hlc, hlc, hbare_not,
    (Formula.prim_extractEq_nonSingleton_undefined PrimitiveExpressionExamples.model rewriteTrace
      integers domInt rootAllDref .truth rootEnv 3 (domInt_eval rootEnv 3) rootAllDref_eval_three
      hnotSing).1⟩

-- [utest->req~behavioral-reference-atoms~1]
/-- Item 4 (strict `Defined` gap — partial division in `body`): even on a valid non-zero
scalar `x = {5}`, `let v = x in (10 / v > 0)` is `Defined` and `Satisfies`, whereas
`all v : integer | (x = v => 10 / v > 0)` is `¬ Defined` (hence fails `Satisfies` in both
signs) because `v = 0 ∈ integer` triggers division by zero. -/
theorem strict_defined_div_zero_gap :
    let q : RewritePF 0 :=
      .quant .all domInt (.implies (.atom (Formula.relEqAtom thisDref)) divTenByVarPos)
    let l : RewritePF 0 := .letSet thisDref divTenByVarPos
    l.Satisfies rewriteTrace rewritePO true head1Env 0 ∧
    ¬ q.Defined rewriteTrace rewritePO head1Env 0 ∧
    ¬ q.Satisfies rewriteTrace rewritePO true head1Env 0 ∧
    ¬ q.Satisfies rewriteTrace rewritePO false head1Env 0 := by
  have hx0 : collection PrimitiveExpressionExamples.model.toEffectiveCore
      (Structural.observed PrimitiveExpressionExamples.model rewriteTrace) integers head1Env 0 thisDref =
      some {Sum.inr 5} := head1Dref_eval 0
  have hval5 : rewritePO.atom
      (.less (.literal 0) (.binary .divide (.literal 10) (.coerce (.set (.var 0)))))
      (head1Env.push {Sum.inr 5}) 0 = some ((0 : Int) < 2) := by
    simp only [rewritePO, PartialObservation.primitives, Atom.eval]
    rw [integer_binary_eval, coerce_var0_singleton]
    rfl
  have hl : (Formula.letSet thisDref divTenByVarPos).Satisfies
      rewriteTrace rewritePO true head1Env 0 := by
    refine ⟨⟨{Sum.inr 5}, hx0, (0 : Int) < 2, hval5⟩, ?_⟩
    have hcdom : rewritePO.canonical.domain thisDref head1Env 0 = {Sum.inr 5} := by
      simp [rewritePO, PartialObservation.canonical, PartialObservation.complete,
        PartialObservation.primitives, hx0]
    change divTenByVarPos.denote rewriteTrace rewritePO.canonical true
      (head1Env.push (rewritePO.canonical.domain thisDref head1Env 0)) 0
    rw [hcdom]
    change rewritePO.canonical.atom _ (head1Env.push {Sum.inr 5}) 0
    simp only [PartialObservation.canonical, PartialObservation.complete, hval5, Option.getD_some]
    omega
  have hnotdef : ¬ (Formula.quant .all domInt
      (.implies (.atom (Formula.relEqAtom thisDref)) divTenByVarPos)).Defined
      rewriteTrace rewritePO head1Env 0 := by
    rintro ⟨Dom, hdom', hall⟩
    simp only [rewritePO, PartialObservation.primitives] at hdom'
    rw [domInt_eval head1Env 0] at hdom'
    cases hdom'
    obtain ⟨p, hp⟩ := (hall (Sum.inr 0) ⟨0, rfl⟩).2
    have hnone0 : rewritePO.atom
        (.less (.literal 0) (.binary .divide (.literal 10) (.coerce (.set (.var 0)))))
        (head1Env.push {Sum.inr 0}) 0 = none := by
      simp only [rewritePO, PartialObservation.primitives, Atom.eval]
      rw [integer_binary_eval, coerce_var0_singleton]
      rfl
    change rewritePO.atom _ (head1Env.push {Sum.inr 0}) 0 = some p at hp
    rw [hnone0] at hp
    cases hp
  exact ⟨hl, hnotdef, Formula.undefined_neither rewriteTrace rewritePO _ head1Env 0 hnotdef⟩

-- [utest->req~behavioral-reference-atoms~1]
/-- Item 4 (reverse strict `Defined` gap — absent scalar extraction in `some x => let v = x`):
on absent `head2` (`x = ∅`), relational `all v : integer | (x = v => extract(v) = extract(v))`
is `Defined` and `Satisfies` (every `v ∈ integer` is a singleton), whereas
`some x => let v = x in (extract(v) = extract(v))` is `¬ Defined` because strict D3
evaluates the consequent with `v = ∅` (`extract ∅ = none`). -/
theorem strict_defined_empty_extract_gap :
    let q : RewritePF 0 :=
      .quant .all domInt (.implies (.atom (Formula.relEqAtom thisDref)) extractVarSelfEq)
    let g : RewritePF 0 :=
      .implies (.atom (.inhabited thisDref)) (.letSet thisDref extractVarSelfEq)
    q.Satisfies rewriteTrace rewritePO true head2Env 0 ∧
    ¬ g.Defined rewriteTrace rewritePO head2Env 0 ∧
    ¬ g.Satisfies rewriteTrace rewritePO true head2Env 0 ∧
    ¬ g.Satisfies rewriteTrace rewritePO false head2Env 0 := by
  have hq : (Formula.quant .all domInt
      (.implies (.atom (Formula.relEqAtom thisDref)) extractVarSelfEq)).Satisfies
      rewriteTrace rewritePO true head2Env 0 := by
    refine ⟨⟨integers.domain, domInt_eval head2Env 0, fun v hv =>
      ⟨⟨∅ = {v}, by
        simp only [rewritePO, PartialObservation.primitives, Formula.relEqAtom, Atom.eval,
          collection_shift, head2Dref_eval_zero, collection, SetExpr.eval, Environment.push_zero,
          Option.bind_some, Option.map_some]
        rfl⟩,
        ⟨integers.decode v = integers.decode v, by
          rcases hv with ⟨z, rfl⟩
          have hex : integers.extract {integers.encode z} = some z :=
            (integers.extract_eq_some_iff _ _).mpr rfl
          simp [rewritePO, PartialObservation.primitives, Atom.eval,
            integer, integerValue, collection, SetExpr.eval, Environment.push_zero,
            hex, Constraints.lift₂]⟩⟩⟩, ?_⟩
    exact (Formula.prim_relEq_nonSingleton_vacuous_denote PrimitiveExpressionExamples.model
      rewriteTrace integers domInt thisDref extractVarSelfEq true head2Env 0
      (domInt_eval head2Env 0) head2Dref_eval_zero
      (fun v _ h => Set.singleton_ne_empty v h.symm)).mpr trivial
  have hnotdef : ¬ (Formula.implies (.atom (.inhabited thisDref))
      (.letSet thisDref extractVarSelfEq)).Defined rewriteTrace rewritePO head2Env 0 := by
    rintro ⟨_, S, hs, p, hp⟩
    simp only [rewritePO, PartialObservation.primitives] at hs
    rw [head2Dref_eval_zero] at hs
    cases hs
    have hnone : integers.extract ∅ = none :=
      (integers.extract_none_iff ∅).mpr (by rintro ⟨u, hu, _⟩; exact Set.singleton_ne_empty u hu.symm)
    simp only [rewritePO, PartialObservation.primitives, Atom.eval,
      integer, integerValue, collection, SetExpr.eval, Environment.push_zero,
      Option.bind_some, hnone, Option.map_none, Constraints.lift₂, Option.bind_none] at hp
    cases hp
  exact ⟨hq, hnotdef, Formula.undefined_neither rewriteTrace rewritePO _ head2Env 0 hnotdef⟩

-- [utest->req~behavioral-environments~1]
-- [utest->req~behavioral-reference-atoms~1]
/-- One-way compiler rewrite witness (arbitrary `body`, arbitrary sign `s`, NO
universal definedness assumption on `body`): on `rewriteTrace`, satisfaction of
the equality-guarded quantifier implies satisfaction of the corresponding `let`
target across all three equality modes. -/
theorem one_way_compiler_rewrite_witness (body : RewritePF 1) (s : Bool) :
    ((Formula.quant .all domInt (.implies (.atom (Formula.relEqAtom thisDref)) body)).Satisfies
        rewriteTrace rewritePO s head1Env 0 →
      (Formula.letSet thisDref body).Satisfies rewriteTrace rewritePO s head1Env 0) ∧
    ((Formula.quant .all domInt (.implies (.atom (Formula.coerceEqAtom rootAllDref)) body)).Satisfies
        rewriteTrace rewritePO s rootEnv 3 →
      (Formula.letSet (.integer (.coerce rootAllDref)) body).Satisfies
        rewriteTrace rewritePO s rootEnv 3) ∧
    ((Formula.quant .all domInt (.implies (.atom (Formula.extractEqAtom thisDref)) body)).Satisfies
        rewriteTrace rewritePO s head1Env 0 →
      (Formula.letSet thisDref body).Satisfies rewriteTrace rewritePO s head1Env 0 ∧
      (Formula.letSet (.integer (.extract thisDref)) body).Satisfies
        rewriteTrace rewritePO s head1Env 0 ∧
      (Formula.implies (.atom (.inhabited thisDref))
        (.letSet (.integer (.extract thisDref)) body)).Satisfies
          rewriteTrace rewritePO s head1Env 0) := by
  have hfin : ({Sum.inr 1, Sum.inr 2} : Set Object).Finite :=
    (Set.finite_singleton _).insert _
  have htyped : ({Sum.inr 1, Sum.inr 2} : Set Object) ⊆ integers.domain := by
    rintro x (rfl | rfl)
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩
  exact ⟨
    Formula.prim_relEq_singleton_satisfies_implies_letSet PrimitiveExpressionExamples.model
      rewriteTrace integers domInt thisDref body s head1Env 0 (z := 5)
      (domInt_eval head1Env 0) (head1Dref_eval 0),
    Formula.prim_coerceEq_finite_satisfies_implies_letSet_coerce PrimitiveExpressionExamples.model
      rewriteTrace integers domInt rootAllDref body s rootEnv 3
      (domInt_eval rootEnv 3) rootAllDref_eval_three hfin htyped,
    Formula.prim_extractEq_singleton_satisfies_implies_letSet PrimitiveExpressionExamples.model
      rewriteTrace integers domInt thisDref body s head1Env 0 (z := 5)
      (domInt_eval head1Env 0) (head1Dref_eval 0)⟩

end EqualityGuardedRewriteExamples

end Clafer.Behavioral.LetCaptureExamples
