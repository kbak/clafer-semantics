module

public import Clafer.Behavioral.QuantifierPruning
public import Clafer.Behavioral.PrimitiveExpressionExamples
public import Mathlib.Tactic.FinCases

/-!
# Concrete admissible-trace witnesses for quantifier pruning and symmetric-pair folding

Exercises every theorem and soundness boundary of
`Clafer.Behavioral.QuantifierPruning` on an independently admitted
infinite-integer `Structural.Core` trace (`pruningTrace`) using genuine
`PrimitiveExpression.Atom` and `PartialObservation.primitives` formulas:

1. **D3 dead-branch short-circuiting** (`implies`, `and`, `or`) when the
   skipped branch is defined vs. undefined (`10 / 0 > 0`) in BOTH source signs.
2. **Static singleton inequality vs. optional `∅ = ∅` boundary**:
   two reference heads `h1` (`⊆ {1}`) and `h2` (`⊆ {2}`) on `pruningTrace`:
   - `t = 0`: `{1}` vs `{2}` → `some False` (both non-empty),
   - `t = 1`: `{1}` vs `∅` → `some False` (left non-empty),
   - `t = 2`: `∅` vs `∅` → `some True` (`∅ = ∅`, pruning unsound!).
3. **Symmetric-pair folding** for `all`, `some`, `no` (`disj` and non-`disj`)
   and **composed fold + dead-pair prune** on a 3-element domain `{1, 2, 3}`.
4. **Boundary 1 (`one` / `lone`)**: on `{1, 2}` with symmetric `u + v = 3`,
   both pair-counting and nested `one`/`lone` flip from FALSE to TRUE under
   `i < j` folding.
5. **Boundary 2 (truth-symmetric, definedness-asymmetric body)**: on `{1, 0}`
   with `(10 / u = 10) || True`, canonical truth is symmetric in both signs yet
   `Defined` holds on `(1, 0)` and fails on `(0, 1)`, so folding `i < j`
   unsoundly flips `all` from undefined to satisfied.
6. **Boundary 3 (non-associative decimal rounding product)**: on `{4, 7}` with
   `(((u * 6 + 5) / 10) * v + 5) / 10 = 1` (1-decimal-digit half-up rounded
   product on `0.4, 0.6, 0.7`), folding `i < j` evaluates only `(4, 7) ↦ 1`
   (TRUE) while unfolded `i ≠ j` also evaluates `(7, 4) ↦ 2 ≠ 1` (FALSE).
7. **Disjoint guard vs. domain restriction diagonal boundary**: on `{1, 2}` with
   `10 / (u - v) = 10 / (u - v)`, domain-restricted `disj` succeeds while
   guarded `u ≠ v => body` is undefined on diagonal `(1, 1)`.
-/

@[expose] public section
namespace Clafer.Behavioral.QuantifierPruningExamples
open QuantifierPruning PrimitiveExpressionExamples PrimitiveExpression
open Semantics Constraints DPGraph.Predicates

/-! ## Admissible infinite-integer trace for static-singleton & D3 witnesses -/

/-- Admissible infinite-integer trace on `PrimitiveExpressionExamples.model`:
- `t = 0`: `head1 (.inl 1) ↦ 1`, `head2 (.inl 2) ↦ 2` (both non-empty)
- `t = 1`: `head1 (.inl 1) ↦ 1`, `head2 (.inl 2)` absent (`∅`)
- `t ≥ 2`: both `head1` and `head2` absent (`∅ = ∅`). -/
def pruningTrace : Trace (Fin 3) Object where
  identities := PrimitiveExpressionExamples.pool
  live t :=
    if t = 0 then Set.univ
    else if t = 1 then Set.univ \ {Sum.inl 2}
    else Set.univ \ {Sum.inl 1, Sum.inl 2}
  deref t d x y := d = 1 ∧
    ((x = Sum.inl 1 ∧ t ≤ 1 ∧ y = Sum.inr 1) ∨
     (x = Sum.inl 2 ∧ t = 0 ∧ y = Sum.inr 2))

noncomputable abbrev pruningPO :=
  PartialObservation.primitives PrimitiveExpressionExamples.model pruningTrace integers

abbrev PruningPF (n : Nat) :=
  Formula (PrimitiveExpression.Atom (Fin 3)) (CollectionExpr (Fin 3)) n

def rootEnv : Environment Object 0 := .closed (Sum.inl 0)
def pairHeadEnv : Environment Object 2 := ((rootEnv.push {Sum.inl 1}).push {Sum.inl 2})

def h1Dref : CollectionExpr (Fin 3) 2 := .set (.step (.deref 1) (.var 1))
def h2Dref : CollectionExpr (Fin 3) 2 := .set (.step (.deref 1) (.var 0))

private theorem pruningTrace_live_root (t : Nat) : (Sum.inl 0 : Object) ∈ pruningTrace.live t := by
  by_cases h0 : t = 0
  · simp [pruningTrace, h0]
  · by_cases h1 : t = 1 <;> simp [pruningTrace, h0, h1]

private theorem pruningTrace_live_inr (t : Nat) (z : Int) :
    (Sum.inr z : Object) ∈ pruningTrace.live t := by
  by_cases h0 : t = 0
  · simp [pruningTrace, h0]
  · by_cases h1 : t = 1 <;> simp [pruningTrace, h0, h1]

private theorem pruningTrace_head1_live_iff (t : Nat) :
    (Sum.inl 1 : Object) ∈ pruningTrace.live t ↔ t ≤ 1 := by
  by_cases h0 : t = 0
  · subst h0; simp [pruningTrace]
  · by_cases h1 : t = 1
    · subst h1; simp [pruningTrace]
    · have hgt : ¬ t ≤ 1 := by omega
      simp [pruningTrace, h0, h1, hgt]

private theorem pruningTrace_head2_live_iff (t : Nat) :
    (Sum.inl 2 : Object) ∈ pruningTrace.live t ↔ t = 0 := by
  by_cases h0 : t = 0
  · subst h0; simp [pruningTrace]
  · by_cases h1 : t = 1 <;> simp [pruningTrace, h0, h1]

private theorem pruningTrace_heads (t : Nat) (d : Fin 3) (x : Object) :
    x ∈ (pruningTrace.raw PrimitiveExpressionExamples.model.toEffectiveCore t).head d ↔
      x ∈ pruningTrace.live t ∧ PrimitiveExpressionExamples.pool.directType x = d := by
  simp [Trace.raw, pruningTrace]

private theorem pruningTrace_containment (t : Nat) (d : Fin 3) (p x : Object) :
    (pruningTrace.raw PrimitiveExpressionExamples.model.toEffectiveCore t).contains d p x ↔
      p ∈ pruningTrace.live t ∧ x ∈ pruningTrace.live t ∧
      PrimitiveExpressionExamples.pool.parent x = some p ∧
      PrimitiveExpressionExamples.pool.directType x = d ∧ d ≠ 0 := by
  change (p ∈ pruningTrace.live t ∧ x ∈ pruningTrace.live t ∧
    PrimitiveExpressionExamples.pool.parent x = some p) ∧
    PrimitiveExpressionExamples.model.toEffectiveCore.Ancestor
      (PrimitiveExpressionExamples.pool.directType x) d ∧
    (if d = 0 then none else some (0 : Fin 3)) ≠ none ↔ _
  simp [PrimitiveExpressionExamples.ancestry, and_assoc]

-- [utest->req~behavioral-structural-compatibility~1]
theorem pruningTrace_admissible :
    Structural.Admissible PrimitiveExpressionExamples.model pruningTrace := by
  refine ⟨PrimitiveExpressionExamples.wellFormed, ?_⟩
  have hid := PrimitiveExpressionExamples.valid.identities
  constructor
  · exact ⟨hid.root_type, hid.root_only, hid.concrete, hid.root_parent,
      hid.parent_exists, hid.parent_typed⟩
  · exact pruningTrace_live_root
  · intro t x p _ hp
    have hx : x ≠ Sum.inl 0 := by
      intro he; subst x; simp [pruningTrace, PrimitiveExpressionExamples.pool] at hp
    have hpar : p = Sum.inl 0 := by
      simpa [pruningTrace, PrimitiveExpressionExamples.pool, hx] using hp.symm
    subst p
    exact pruningTrace_live_root t
  · intro t
    constructor
    · constructor
      · intro d p x h
        rw [pruningTrace_containment] at h
        have hx : x ≠ Sum.inl 0 := by
          intro he; subst x; exact h.2.2.2.2 h.2.2.2.1.symm
        have hp : p = Sum.inl 0 := by
          simpa [PrimitiveExpressionExamples.pool, hx] using h.2.2.1.symm
        subst p
        exact ⟨(pruningTrace_heads t d x).mpr ⟨h.2.1, h.2.2.2.1⟩, 0,
          by simp [PrimitiveExpressionExamples.model, h.2.2.2.2],
          (pruningTrace_heads t 0 _).mpr ⟨pruningTrace_live_root t, rfl⟩⟩
      · intro d x y h
        rcases h with ⟨rfl, ⟨rfl, ht, rfl⟩ | ⟨rfl, ht, rfl⟩⟩
        · exact ⟨(pruningTrace_heads t 1 _).mpr ⟨(pruningTrace_head1_live_iff t).mpr ht, rfl⟩,
            2, rfl, (pruningTrace_heads t 2 _).mpr ⟨pruningTrace_live_inr t 1, rfl⟩⟩
        · exact ⟨(pruningTrace_heads t 1 _).mpr ⟨(pruningTrace_head2_live_iff t).mpr ht, rfl⟩,
            2, rfl, (pruningTrace_heads t 2 _).mpr ⟨pruningTrace_live_inr t 2, rfl⟩⟩
    · intro x
      rw [pruningTrace_heads]
      constructor
      · intro h
        cases x with
        | inl i => fin_cases i <;> simp_all [PrimitiveExpressionExamples.pool, PrimitiveExpressionExamples.model, pruningTrace]
        | inr z => simp [PrimitiveExpressionExamples.pool, PrimitiveExpressionExamples.model] at h
      · rintro rfl
        exact ⟨pruningTrace_live_root t, rfl⟩
    · intro d hd hx
      rw [pruningTrace_heads] at hx
      exact hd hx.2.symm
    · intro d s hs; cases hs
    · intro d hd; cases hd
    · intro d p hd x hx
      rw [pruningTrace_heads] at hx
      have hn : d ≠ 0 := by intro he; subst d; cases hd
      have hp : p = 0 := by simpa [PrimitiveExpressionExamples.model, hn] using hd.symm
      subst p
      have hnroot : x ≠ Sum.inl 0 := by intro he; subst x; exact hn hx.2.symm
      refine ⟨Sum.inl 0,
        (pruningTrace_containment t d _ x).mpr
          ⟨pruningTrace_live_root t, hx.1, by simp [PrimitiveExpressionExamples.pool, hnroot], hx.2, hn⟩,
        ?_⟩
      intro y hy
      have hpar := ((pruningTrace_containment t d y x).mp hy).2.2.1
      simpa [PrimitiveExpressionExamples.pool, hnroot] using hpar.symm
    · intro d c hd x hx
      have he : d = 1 := by
        by_contra hn
        simp [PrimitiveExpressionExamples.model, hn, MCS.ReferenceTo.target] at hd
      subst d
      rw [pruningTrace_heads] at hx
      cases x with
      | inl i =>
        fin_cases i
        · simp [PrimitiveExpressionExamples.pool] at hx
        · have ht : t ≤ 1 := (pruningTrace_head1_live_iff t).mp hx.1
          refine ⟨Sum.inr 1, ⟨rfl, Or.inl ⟨rfl, ht, rfl⟩⟩, ?_⟩
          rintro y ⟨_, ⟨_, _, rfl⟩ | ⟨hbad, _⟩⟩
          · rfl
          · cases hbad
        · have ht : t = 0 := (pruningTrace_head2_live_iff t).mp hx.1
          refine ⟨Sum.inr 2, ⟨rfl, Or.inr ⟨rfl, ht, rfl⟩⟩, ?_⟩
          rintro y ⟨_, ⟨hbad, _⟩ | ⟨_, _, rfl⟩⟩
          · cases hbad
          · rfl
      | inr z => simp [PrimitiveExpressionExamples.pool] at hx
    · intro d e x y z hy hz
      rcases hy with ⟨_, ⟨rfl, _, rfl⟩ | ⟨rfl, _, rfl⟩⟩ <;>
        rcases hz with ⟨_, ⟨h1, _, rfl⟩ | ⟨h2, _, rfl⟩⟩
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
      rw [pruningTrace_heads] at hd he
      exact Or.inl ((PrimitiveExpressionExamples.ancestry d e).mpr (hd.2.symm.trans he.2))
    · intro x hx
      by_cases hr : x = Sum.inl 0
      · subst x; exact .refl
      · exact Relation.ReflTransGen.single ⟨PrimitiveExpressionExamples.pool.directType x,
          (pruningTrace_containment t _ _ x).mpr
            ⟨pruningTrace_live_root t, hx,
              by change PrimitiveExpressionExamples.pool.parent x = some (Sum.inl 0); simp [PrimitiveExpressionExamples.pool, hr],
              rfl, by
                cases x with
                | inl i => fin_cases i <;> simp_all [PrimitiveExpressionExamples.pool]
                | inr z => simp [PrimitiveExpressionExamples.pool]⟩⟩

private theorem owner_one_eq {o : Fin 3}
    (ho : InheritedReference.Owner PrimitiveExpressionExamples.model.family 1 o) : o = 1 := by
  cases ho with
  | declared _ => rfl
  | inherited hsup _ => simp [PrimitiveExpressionExamples.model] at hsup

private theorem h1Dref_eval (t : Nat) :
    collection PrimitiveExpressionExamples.model.toEffectiveCore
      (Structural.observed PrimitiveExpressionExamples.model pruningTrace) integers pairHeadEnv t h1Dref =
      some (if t ≤ 1 then {Sum.inr 1} else ∅) := by
  simp only [h1Dref, collection, Option.some.injEq]
  ext y
  simp only [SetExpr.eval, Step.image, Step.relation, Structural.observed, pairHeadEnv,
    Environment.push, Set.mem_ofPred_eq]
  change (∃ x, x ∈ ({Sum.inl 1} : Set Object) ∧ _) ↔ _
  simp only [Set.mem_singleton_iff, exists_eq_left]
  by_cases ht : t ≤ 1
  · simp only [ht, ↓reduceIte, Set.mem_singleton_iff]
    constructor
    · rintro ⟨_, _, o, ho, _, h⟩
      have ho1 := owner_one_eq ho; subst ho1
      rcases h with ⟨_, ⟨_, _, rfl⟩ | ⟨hbad, _⟩⟩
      · rfl
      · cases hbad
    · rintro rfl
      exact ⟨(pruningTrace_head1_live_iff t).mpr ht, pruningTrace_live_inr t 1,
        ⟨1, .declared (by simp [PrimitiveExpressionExamples.model]),
          (pruningTrace_heads t 1 _).mpr ⟨(pruningTrace_head1_live_iff t).mpr ht, rfl⟩,
          rfl, Or.inl ⟨rfl, ht, rfl⟩⟩⟩
  · simp only [ht, ↓reduceIte, Set.mem_empty_iff_false, iff_false]
    rintro ⟨hlive, _, _⟩
    exact ht ((pruningTrace_head1_live_iff t).mp hlive)

private theorem h2Dref_eval (t : Nat) :
    collection PrimitiveExpressionExamples.model.toEffectiveCore
      (Structural.observed PrimitiveExpressionExamples.model pruningTrace) integers pairHeadEnv t h2Dref =
      some (if t = 0 then {Sum.inr 2} else ∅) := by
  simp only [h2Dref, collection, Option.some.injEq]
  ext y
  simp only [SetExpr.eval, Step.image, Step.relation, Structural.observed, pairHeadEnv,
    Environment.push, Set.mem_ofPred_eq]
  change (∃ x, x ∈ ({Sum.inl 2} : Set Object) ∧ _) ↔ _
  simp only [Set.mem_singleton_iff, exists_eq_left]
  by_cases ht : t = 0
  · simp only [ht, ↓reduceIte, Set.mem_singleton_iff]
    constructor
    · rintro ⟨_, _, o, ho, _, h⟩
      have ho1 := owner_one_eq ho; subst ho1
      rcases h with ⟨_, ⟨hbad, _⟩ | ⟨_, _, rfl⟩⟩
      · cases hbad
      · rfl
    · rintro rfl
      exact ⟨(pruningTrace_head2_live_iff 0).mpr rfl, pruningTrace_live_inr 0 2,
        ⟨1, .declared (by simp [PrimitiveExpressionExamples.model]),
          (pruningTrace_heads 0 1 _).mpr ⟨(pruningTrace_head2_live_iff 0).mpr rfl, rfl⟩,
          rfl, Or.inr ⟨rfl, rfl, rfl⟩⟩⟩
  · simp only [ht, ↓reduceIte, Set.mem_empty_iff_false, iff_false]
    rintro ⟨hlive, _, _⟩
    exact ht ((pruningTrace_head2_live_iff t).mp hlive)

private theorem integer_binary_eval {n : Nat} (ρ : Environment Object n) (t : Nat)
    (op : Arithmetic.Binary) (a b : IntegerExpr (Fin 3) n) :
    integer PrimitiveExpressionExamples.model.toEffectiveCore
      (Structural.observed PrimitiveExpressionExamples.model pruningTrace) integers ρ t
      (.binary op a b) =
      op.eval
        (integer PrimitiveExpressionExamples.model.toEffectiveCore
          (Structural.observed PrimitiveExpressionExamples.model pruningTrace) integers ρ t a)
        (integer PrimitiveExpressionExamples.model.toEffectiveCore
          (Structural.observed PrimitiveExpressionExamples.model pruningTrace) integers ρ t b) := by
  unfold integer
  simp only [integerValue, Option.map_map]
  cases op.eval
      (Option.map ULift.down
        (integerValue PrimitiveExpressionExamples.model.toEffectiveCore
          (Structural.observed PrimitiveExpressionExamples.model pruningTrace) integers ρ t a))
      (Option.map ULift.down
        (integerValue PrimitiveExpressionExamples.model.toEffectiveCore
          (Structural.observed PrimitiveExpressionExamples.model pruningTrace) integers ρ t b)) <;> rfl

private theorem coerce_var_singleton {n : Nat} (ρ : Environment Object n) (i : Fin n)
    (z : Int) (t : Nat) (h : ρ.lookup i = {Sum.inr z}) :
    integer PrimitiveExpressionExamples.model.toEffectiveCore
      (Structural.observed PrimitiveExpressionExamples.model pruningTrace) integers ρ t
      (.coerce (.set (.var i))) = some z := by
  rw [coerce_eval]
  have heq : collection PrimitiveExpressionExamples.model.toEffectiveCore
      (Structural.observed PrimitiveExpressionExamples.model pruningTrace) integers ρ t
      (.set (.var i)) = some {integers.encode z} := by
    simp [collection, SetExpr.eval, h, integers]
  rw [heq, Option.bind_some, IntegerObservation.coerce_singleton]

/-! ## Witness 1: D3 dead-branch short-circuiting (`implies`, `and`, `or`) -/

def falseGuard : PruningPF 0 := .atom (.equal (.literal 1) (.literal 2))
def trueGuard : PruningPF 0 := .atom (.equal (.literal 1) (.literal 1))
def defBody : PruningPF 0 :=
  .atom (.less (.literal 0) (.binary .divide (.literal 10) (.literal 2)))
def undefBody : PruningPF 0 :=
  .atom (.less (.literal 0) (.binary .divide (.literal 10) (.literal 0)))

private theorem falseGuard_eval :
    pruningPO.atom (.equal (.literal 1) (.literal 2)) rootEnv 0 = some False := by
  have hne : ({Sum.inr (1 : Int)} : Set Object) ≠ {Sum.inr 2} := by
    intro h
    have hm : (Sum.inr (1 : Int) : Object) ∈ ({Sum.inr 2} : Set Object) := h ▸ rfl
    simp at hm
  simp [pruningPO, PartialObservation.primitives, Atom.eval, collection, integers, hne]

private theorem trueGuard_eval :
    pruningPO.atom (.equal (.literal 1) (.literal 1)) rootEnv 0 = some True := by
  simp [pruningPO, PartialObservation.primitives, Atom.eval, collection]

private theorem defBody_defined : defBody.Defined pruningTrace pruningPO rootEnv 0 := by
  refine ⟨(0 : Int) < (10 : Int).tdiv 2, ?_⟩
  simp only [pruningPO, PartialObservation.primitives, Atom.eval, integer_binary_eval]
  rfl

private theorem undefBody_not_defined : ¬ undefBody.Defined pruningTrace pruningPO rootEnv 0 := by
  rintro ⟨p, hp⟩
  simp only [pruningPO, PartialObservation.primitives, Atom.eval, integer_binary_eval] at hp
  simp [Arithmetic.Binary.eval, integer, integerValue, Constraints.lift₂] at hp

-- [utest->req~behavioral-reference-atoms~1]
/-- Dead-branch `implies` with defined consequent agrees with `truth` in both
signs; with undefined consequent (`10 / 0 > 0`), short-circuiting to `truth`
is unsound because `implies` is undefined while `truth` satisfies `true`. -/
theorem dead_implies_defined_vs_undef :
    (∀ s : Bool, (falseGuard.implies defBody).Satisfies pruningTrace pruningPO s rootEnv 0 ↔
      Formula.truth.Satisfies pruningTrace pruningPO s rootEnv 0) ∧
    (falseGuard.implies defBody).Satisfies pruningTrace pruningPO true rootEnv 0 ∧
    ¬ (falseGuard.implies undefBody).Satisfies pruningTrace pruningPO true rootEnv 0 ∧
    ¬ (falseGuard.implies undefBody).Satisfies pruningTrace pruningPO false rootEnv 0 ∧
    Formula.truth.Satisfies pruningTrace pruningPO true rootEnv 0 := by
  have hdef := (implies_atom_false_shortCircuit_satisfies_iff_defined pruningTrace pruningPO
    (.equal (.literal 1) (.literal 2)) defBody rootEnv 0 falseGuard_eval).mpr defBody_defined
  have hundef : ¬ (falseGuard.implies undefBody).Defined pruningTrace pruningPO rootEnv 0 :=
    fun h => undefBody_not_defined h.2
  exact ⟨hdef, (hdef true).mpr ⟨trivial, trivial⟩,
    (Formula.undefined_neither pruningTrace pruningPO _ rootEnv 0 hundef).1,
    (Formula.undefined_neither pruningTrace pruningPO _ rootEnv 0 hundef).2,
    ⟨trivial, trivial⟩⟩

-- [utest->req~behavioral-reference-atoms~1]
/-- Dead-branch `and` with defined RHS agrees with `!truth` in both signs; with
undefined RHS (`10 / 0 > 0`), short-circuiting to `!truth` fails in the
**negative** polarity (`s = false`)! -/
theorem dead_and_defined_vs_undef :
    (∀ s : Bool, (falseGuard.and defBody).Satisfies pruningTrace pruningPO s rootEnv 0 ↔
      Formula.truth.not.Satisfies pruningTrace pruningPO s rootEnv 0) ∧
    (falseGuard.and defBody).Satisfies pruningTrace pruningPO false rootEnv 0 ∧
    ¬ (falseGuard.and undefBody).Satisfies pruningTrace pruningPO true rootEnv 0 ∧
    ¬ (falseGuard.and undefBody).Satisfies pruningTrace pruningPO false rootEnv 0 ∧
    Formula.truth.not.Satisfies pruningTrace pruningPO false rootEnv 0 := by
  have hdef := (and_atom_false_shortCircuit_satisfies_iff_defined pruningTrace pruningPO
    (.equal (.literal 1) (.literal 2)) defBody rootEnv 0 falseGuard_eval).mpr defBody_defined
  have hundef : ¬ (falseGuard.and undefBody).Defined pruningTrace pruningPO rootEnv 0 :=
    fun h => undefBody_not_defined h.2
  exact ⟨hdef, (hdef false).mpr ⟨trivial, trivial⟩,
    (Formula.undefined_neither pruningTrace pruningPO _ rootEnv 0 hundef).1,
    (Formula.undefined_neither pruningTrace pruningPO _ rootEnv 0 hundef).2,
    ⟨trivial, trivial⟩⟩

-- [utest->req~behavioral-reference-atoms~1]
/-- Dead-branch `or` with defined RHS agrees with `truth` in both signs; with
undefined RHS (`10 / 0 > 0`), short-circuiting to `truth` fails in `s = true`. -/
theorem dead_or_defined_vs_undef :
    (∀ s : Bool, (trueGuard.or defBody).Satisfies pruningTrace pruningPO s rootEnv 0 ↔
      Formula.truth.Satisfies pruningTrace pruningPO s rootEnv 0) ∧
    (trueGuard.or defBody).Satisfies pruningTrace pruningPO true rootEnv 0 ∧
    ¬ (trueGuard.or undefBody).Satisfies pruningTrace pruningPO true rootEnv 0 ∧
    ¬ (trueGuard.or undefBody).Satisfies pruningTrace pruningPO false rootEnv 0 ∧
    Formula.truth.Satisfies pruningTrace pruningPO true rootEnv 0 := by
  have hdef := (or_atom_true_shortCircuit_satisfies_iff_defined pruningTrace pruningPO
    (.equal (.literal 1) (.literal 1)) defBody rootEnv 0 trueGuard_eval).mpr defBody_defined
  have hundef : ¬ (trueGuard.or undefBody).Defined pruningTrace pruningPO rootEnv 0 :=
    fun h => undefBody_not_defined h.2
  exact ⟨hdef, (hdef true).mpr ⟨trivial, trivial⟩,
    (Formula.undefined_neither pruningTrace pruningPO _ rootEnv 0 hundef).1,
    (Formula.undefined_neither pruningTrace pruningPO _ rootEnv 0 hundef).2,
    ⟨trivial, trivial⟩⟩

/-! ## Witness 2: Static singleton inequality vs. optional `∅ = ∅` boundary -/

-- [utest->req~behavioral-reference-atoms~1]
/-- `h1.dref ⊆ {1}` and `h2.dref ⊆ {2}` on `pruningTrace`:
- `t = 0` (`{1}` vs `{2}`): `h1.dref = h2.dref` is `some False`, so
  `(h1.dref = h2.dref => !truth)` short-circuits to `truth` (TRUE).
- `t = 1` (`{1}` vs `∅`): still `some False` (left non-empty!), so
  `(h1.dref = h2.dref => !truth)` still holds (TRUE).
- `t = 2` (`∅` vs `∅`): BOTH empty, so `h1.dref = h2.dref` is **`some True`**,
  making `(h1.dref = h2.dref => !truth)` FALSE (pruning as dead is UNSOUND!). -/
theorem static_singleton_and_optional_empty_boundary :
    let eqAtom : PrimitiveExpression.Atom (Fin 3) 2 := .equal h1Dref h2Dref
    let guardedFalse : PruningPF 2 := .implies (.atom eqAtom) (.not .truth)
    pruningPO.atom eqAtom pairHeadEnv 0 = some False ∧
    pruningPO.atom eqAtom pairHeadEnv 1 = some False ∧
    pruningPO.atom eqAtom pairHeadEnv 2 = some True ∧
    guardedFalse.Satisfies pruningTrace pruningPO true pairHeadEnv 0 ∧
    guardedFalse.Satisfies pruningTrace pruningPO true pairHeadEnv 1 ∧
    ¬ guardedFalse.Satisfies pruningTrace pruningPO true pairHeadEnv 2 := by
  have h12 : (Sum.inr (1 : Int) : Object) ≠ Sum.inr 2 := by decide
  have he0 : pruningPO.atom (.equal h1Dref h2Dref) pairHeadEnv 0 = some False :=
    prim_equal_false_of_singleton_nonempty PrimitiveExpressionExamples.model pruningTrace integers
      pairHeadEnv 0 h1Dref h2Dref (by simpa using h1Dref_eval 0) (by simpa using h2Dref_eval 0)
      (Set.Subset.refl _) (Set.Subset.refl _) h12 (Or.inl ⟨Sum.inr 1, rfl⟩)
  have he1 : pruningPO.atom (.equal h1Dref h2Dref) pairHeadEnv 1 = some False :=
    prim_equal_false_of_singleton_nonempty PrimitiveExpressionExamples.model pruningTrace integers
      pairHeadEnv 1 h1Dref h2Dref (by simpa using h1Dref_eval 1) (by simpa using h2Dref_eval 1)
      (Set.Subset.refl _) (Set.empty_subset _) h12 (Or.inl ⟨Sum.inr 1, rfl⟩)
  have he2 : pruningPO.atom (.equal h1Dref h2Dref) pairHeadEnv 2 = some True :=
    prim_equal_true_of_both_empty PrimitiveExpressionExamples.model pruningTrace integers
      pairHeadEnv 2 h1Dref h2Dref (by simpa using h1Dref_eval 2) (by simpa using h2Dref_eval 2)
  have hsat0 : ((Formula.atom (.equal h1Dref h2Dref)).implies (.not .truth)).Satisfies
      pruningTrace pruningPO true pairHeadEnv 0 :=
    ((implies_atom_false_shortCircuit_satisfies_iff_defined pruningTrace pruningPO
      (.equal h1Dref h2Dref) (.not .truth) pairHeadEnv 0 he0).mpr trivial true).mpr ⟨trivial, trivial⟩
  have hsat1 : ((Formula.atom (.equal h1Dref h2Dref)).implies (.not .truth)).Satisfies
      pruningTrace pruningPO true pairHeadEnv 1 :=
    ((implies_atom_false_shortCircuit_satisfies_iff_defined pruningTrace pruningPO
      (.equal h1Dref h2Dref) (.not .truth) pairHeadEnv 1 he1).mpr trivial true).mpr ⟨trivial, trivial⟩
  have hunsat2 : ¬ ((Formula.atom (.equal h1Dref h2Dref)).implies (.not .truth)).Satisfies
      pruningTrace pruningPO true pairHeadEnv 2 := by
    rintro ⟨_, hden⟩
    simp [Formula.denote, polarity, PartialObservation.canonical, PartialObservation.complete, he2] at hden
  exact ⟨he0, he1, he2, hsat0, hsat1, hunsat2⟩

/-! ## Witness 3: 3-element symmetric-pair folding (`all`/`some`/`no`) + fold-and-prune -/

/-- Domain tags for 3-element symmetric-pair folding over `{1, 2, 3}` with
genuine `PrimitiveExpression.Atom (Fin 3)` formulas. -/
inductive TriDom : Nat → Type where
  | dom3 : TriDom 0
  | all3 : TriDom 1
  | disj3 : TriDom 1
  | lt3 : TriDom 1
  | le3 : TriDom 1
  | aliveLt3 : TriDom 1

def xs3 : Fin 3 → Object
  | 0 => Sum.inr 1
  | 1 => Sum.inr 2
  | 2 => Sum.inr 3

private theorem xs3_inj : Function.Injective xs3 := by
  intro i j h
  fin_cases i <;> fin_cases j <;> simp [xs3] at h <;> rfl

/-- Alive predicate on `Fin 3 × Fin 3` marking upper-triangular pair `(0, 2)`
(`(1, 3)`) as dead and `(0, 1)`, `(1, 2)` as alive, matching the statically
false `u + v = 10` guard used in `symm_fold_and_prune_agrees`. -/
def alive3 (i j : Fin 3) : Prop := ¬ (i = 0 ∧ j = 2)

noncomputable def triPO : PartialObservation (PrimitiveExpression.Atom (Fin 3)) TriDom Object where
  atom a ρ t := pruningPO.atom a ρ t
  domain {n} d ρ _ := match n, d with
    | 0, .dom3 => some (Set.range xs3)
    | 1, .all3 => some (Set.range xs3)
    | 1, .disj3 => some (Set.range xs3 \ ρ.lookup 0)
    | 1, .lt3 =>
        some {y | ∃ i j : Fin 3, ρ.lookup 0 = {xs3 i} ∧ i < j ∧ y = xs3 j}
    | 1, .le3 =>
        some {y | ∃ i j : Fin 3, ρ.lookup 0 = {xs3 i} ∧ i ≤ j ∧ y = xs3 j}
    | 1, .aliveLt3 =>
        some {y | ∃ i j : Fin 3, ρ.lookup 0 = {xs3 i} ∧ i < j ∧ alive3 i j ∧ y = xs3 j}

abbrev TriPF (n : Nat) := Formula (PrimitiveExpression.Atom (Fin 3)) TriDom n

def sumGtTwo : TriPF 2 :=
  .atom (.less (.literal 2) (.binary .add (.coerce (.set (.var 1))) (.coerce (.set (.var 0)))))

def sumEqFive : TriPF 2 :=
  .atom (.integerEqual (.binary .add (.coerce (.set (.var 1))) (.coerce (.set (.var 0))))
    (.literal 5))

def sumEqTen : TriPF 2 :=
  .atom (.integerEqual (.binary .add (.coerce (.set (.var 1))) (.coerce (.set (.var 0))))
    (.literal 10))

private theorem tri_sum_eval (a b : Int) (op_val : Int) :
    triPO.atom (.integerEqual (.binary .add (.coerce (.set (.var 1))) (.coerce (.set (.var 0))))
      (.literal op_val)) ((rootEnv.push {Sum.inr a}).push {Sum.inr b}) 0 =
      some (a + b = op_val) := by
  simp only [triPO, pruningPO, PartialObservation.primitives, Atom.eval, integer_binary_eval]
  rw [coerce_var_singleton _ 1 a 0 rfl, coerce_var_singleton _ 0 b 0 rfl]
  rfl

private theorem tri_sum_gt_eval (a b : Int) :
    triPO.atom (.less (.literal 2) (.binary .add (.coerce (.set (.var 1))) (.coerce (.set (.var 0)))))
      ((rootEnv.push {Sum.inr a}).push {Sum.inr b}) 0 = some ((2 : Int) < a + b) := by
  simp only [triPO, pruningPO, PartialObservation.primitives, Atom.eval, integer_binary_eval]
  rw [coerce_var_singleton _ 1 a 0 rfl, coerce_var_singleton _ 0 b 0 rfl]
  rfl

private theorem triPO_lt3 (i : Fin 3) :
    triPO.domain .lt3 (rootEnv.push {xs3 i}) 0 = some {y | ∃ j : Fin 3, i < j ∧ y = xs3 j} := by
  simp only [triPO, Environment.push_zero, Option.some.injEq]
  ext y
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨i', j, heq, hij, rfl⟩
    have hi : i' = i := xs3_inj (Set.singleton_eq_singleton_iff.mp heq.symm)
    subst hi
    exact ⟨j, hij, rfl⟩
  · rintro ⟨j, hij, rfl⟩
    exact ⟨i, j, rfl, hij, rfl⟩

private theorem triPO_le3 (i : Fin 3) :
    triPO.domain .le3 (rootEnv.push {xs3 i}) 0 = some {y | ∃ j : Fin 3, i ≤ j ∧ y = xs3 j} := by
  simp only [triPO, Environment.push_zero, Option.some.injEq]
  ext y
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨i', j, heq, hij, rfl⟩
    have hi : i' = i := xs3_inj (Set.singleton_eq_singleton_iff.mp heq.symm)
    subst hi
    exact ⟨j, hij, rfl⟩
  · rintro ⟨j, hij, rfl⟩
    exact ⟨i, j, rfl, hij, rfl⟩

private theorem triPO_aliveLt3 (i : Fin 3) :
    triPO.domain .aliveLt3 (rootEnv.push {xs3 i}) 0 =
      some {y | ∃ j : Fin 3, i < j ∧ alive3 i j ∧ y = xs3 j} := by
  simp only [triPO, Environment.push_zero, Option.some.injEq]
  ext y
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨i', j, heq, hij, ha, rfl⟩
    have hi : i' = i := xs3_inj (Set.singleton_eq_singleton_iff.mp heq.symm)
    subst hi
    exact ⟨j, hij, ha, rfl⟩
  · rintro ⟨j, hij, ha, rfl⟩
    exact ⟨i, j, rfl, hij, ha, rfl⟩

-- [utest->req~behavioral-formula-denotation~1]
-- [utest->req~behavioral-reference-atoms~1]
/-- 3-element domain `{1, 2, 3}` witnesses symmetric-pair folding for `all`,
`some`, and `no` in BOTH `disj` (`i ≠ j` ↔ `i < j`) and non-`disj` (`i, j` ↔ `i ≤ j`)
forms, across BOTH source signs `true` and `false`! -/
theorem symm_fold_all_some_no_agrees :
    (∀ s : Bool,
      (Formula.quant .all .dom3 (.quant .all .disj3 sumGtTwo)).Satisfies pruningTrace triPO s rootEnv 0 ↔
      (Formula.quant .all .dom3 (.quant .all .lt3 sumGtTwo)).Satisfies pruningTrace triPO s rootEnv 0) ∧
    (Formula.quant .all .dom3 (.quant .all .lt3 sumGtTwo)).Satisfies pruningTrace triPO true rootEnv 0 ∧
    (∀ s : Bool,
      (Formula.quant .all .dom3 (.quant .all .all3 sumGtTwo)).Satisfies pruningTrace triPO s rootEnv 0 ↔
      (Formula.quant .all .dom3 (.quant .all .le3 sumGtTwo)).Satisfies pruningTrace triPO s rootEnv 0) ∧
    ¬ (Formula.quant .all .dom3 (.quant .all .le3 sumGtTwo)).Satisfies pruningTrace triPO true rootEnv 0 ∧
    (∀ s : Bool,
      (Formula.quant .some .dom3 (.quant .some .disj3 sumEqFive)).Satisfies pruningTrace triPO s rootEnv 0 ↔
      (Formula.quant .some .dom3 (.quant .some .lt3 sumEqFive)).Satisfies pruningTrace triPO s rootEnv 0) ∧
    (Formula.quant .some .dom3 (.quant .some .lt3 sumEqFive)).Satisfies pruningTrace triPO true rootEnv 0 ∧
    (∀ s : Bool,
      (Formula.quant .no .dom3 (.quant .some .disj3 sumEqTen)).Satisfies pruningTrace triPO s rootEnv 0 ↔
      (Formula.quant .no .dom3 (.quant .some .lt3 sumEqTen)).Satisfies pruningTrace triPO s rootEnv 0) ∧
    (Formula.quant .no .dom3 (.quant .some .lt3 sumEqTen)).Satisfies pruningTrace triPO true rootEnv 0 ∧
    (∀ s : Bool,
      (Formula.quant .some .dom3 (.quant .some .all3 sumEqFive)).Satisfies pruningTrace triPO s rootEnv 0 ↔
      (Formula.quant .some .dom3 (.quant .some .le3 sumEqFive)).Satisfies pruningTrace triPO s rootEnv 0) ∧
    (Formula.quant .some .dom3 (.quant .some .le3 sumEqFive)).Satisfies pruningTrace triPO true rootEnv 0 ∧
    (∀ s : Bool,
      (Formula.quant .no .dom3 (.quant .some .all3 sumEqTen)).Satisfies pruningTrace triPO s rootEnv 0 ↔
      (Formula.quant .no .dom3 (.quant .some .le3 sumEqTen)).Satisfies pruningTrace triPO s rootEnv 0) ∧
    (Formula.quant .no .dom3 (.quant .some .le3 sumEqTen)).Satisfies pruningTrace triPO true rootEnv 0 := by
  have hGtTruth : BodyTruthSymm pruningTrace triPO.canonical sumGtTwo rootEnv 0 (Set.range xs3) := by
    rintro s _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
    fin_cases i <;> fin_cases j <;>
      simp [sumGtTwo, xs3, Formula.denote, polarity, PartialObservation.canonical,
        PartialObservation.complete, tri_sum_gt_eval, Int.add_comm]
  have hGtDef : BodyDefinedSymm pruningTrace triPO sumGtTwo rootEnv 0 (Set.range xs3) := by
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
    fin_cases i <;> fin_cases j <;>
      simp [sumGtTwo, xs3, Formula.Defined, tri_sum_gt_eval]
  have hEq5Truth : BodyTruthSymm pruningTrace triPO.canonical sumEqFive rootEnv 0 (Set.range xs3) := by
    rintro s _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
    fin_cases i <;> fin_cases j <;>
      simp [sumEqFive, xs3, Formula.denote, polarity, PartialObservation.canonical,
        PartialObservation.complete, tri_sum_eval, Int.add_comm]
  have hEq5Def : BodyDefinedSymm pruningTrace triPO sumEqFive rootEnv 0 (Set.range xs3) := by
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
    fin_cases i <;> fin_cases j <;>
      simp [sumEqFive, xs3, Formula.Defined, tri_sum_eval]
  have hEq10Truth : BodyTruthSymm pruningTrace triPO.canonical sumEqTen rootEnv 0 (Set.range xs3) := by
    rintro s _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
    fin_cases i <;> fin_cases j <;>
      simp [sumEqTen, xs3, Formula.denote, polarity, PartialObservation.canonical,
        PartialObservation.complete, tri_sum_eval, Int.add_comm]
  have hEq10Def : BodyDefinedSymm pruningTrace triPO sumEqTen rootEnv 0 (Set.range xs3) := by
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
    fin_cases i <;> fin_cases j <;>
      simp [sumEqTen, xs3, Formula.Defined, tri_sum_eval]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro s
    exact quant_all_disj_symm_fold_satisfies pruningTrace triPO .dom3 .disj3 .lt3 sumGtTwo
      s rootEnv 0 xs3 xs3_inj rfl (fun _ => rfl) triPO_lt3
      (fun s a ha b hb _ => hGtTruth s a ha b hb) (fun a ha b hb _ => hGtDef a ha b hb)
  · refine ⟨⟨Set.range xs3, rfl, ?_⟩, ?_⟩
    · rintro _ ⟨i, rfl⟩
      refine ⟨_, triPO_lt3 i, ?_⟩
      rintro _ ⟨j, _, rfl⟩
      fin_cases i <;> fin_cases j <;> exact ⟨_, tri_sum_gt_eval _ _⟩
    · simp only [Formula.denote, ↓reduceIte, PartialObservation.canonical, PartialObservation.complete]
      rintro _ ⟨i, rfl⟩
      have hlt := triPO_lt3 i
      simp only [hlt, Option.getD_some]
      rintro _ ⟨j, hij, rfl⟩
      fin_cases i <;> fin_cases j <;> simp at hij <;>
        simp [sumGtTwo, xs3, Formula.denote, polarity, tri_sum_gt_eval]
  · intro s
    exact quant_all_nonDisj_symm_fold_satisfies pruningTrace triPO .dom3 .all3 .le3 sumGtTwo
      s rootEnv 0 xs3 rfl (fun _ => rfl) triPO_le3 hGtTruth hGtDef
  · rintro ⟨_, hden⟩
    have h0 := hden (xs3 0) ⟨0, rfl⟩ (xs3 0) (by
      have hle := triPO_le3 0
      simp only [PartialObservation.canonical, PartialObservation.complete, hle, Option.getD_some]
      exact ⟨0, le_rfl, rfl⟩)
    simp [sumGtTwo, xs3, Formula.denote, polarity, PartialObservation.canonical,
      PartialObservation.complete, tri_sum_gt_eval] at h0
  · intro s
    exact quant_some_disj_symm_fold_satisfies pruningTrace triPO .dom3 .disj3 .lt3 sumEqFive
      s rootEnv 0 xs3 xs3_inj rfl (fun _ => rfl) triPO_lt3
      (fun s a ha b hb _ => hEq5Truth s a ha b hb) (fun a ha b hb _ => hEq5Def a ha b hb)
  · refine ⟨⟨Set.range xs3, rfl, ?_⟩, ?_⟩
    · rintro _ ⟨i, rfl⟩
      refine ⟨_, triPO_lt3 i, ?_⟩
      rintro _ ⟨j, _, rfl⟩
      fin_cases i <;> fin_cases j <;> exact ⟨_, tri_sum_eval _ _ _⟩
    · refine ⟨xs3 1, ⟨1, rfl⟩, xs3 2, ?_, ?_⟩
      · have hlt := triPO_lt3 1
        simp only [PartialObservation.canonical, PartialObservation.complete, hlt, Option.getD_some]
        exact ⟨2, by decide, rfl⟩
      · simp [sumEqFive, xs3, Formula.denote, polarity, PartialObservation.canonical,
          PartialObservation.complete, tri_sum_eval]
  · intro s
    exact quant_no_disj_symm_fold_satisfies pruningTrace triPO .dom3 .disj3 .lt3 sumEqTen
      s rootEnv 0 xs3 xs3_inj rfl (fun _ => rfl) triPO_lt3
      (fun s a ha b hb _ => hEq10Truth s a ha b hb) (fun a ha b hb _ => hEq10Def a ha b hb)
  · refine ⟨⟨Set.range xs3, rfl, ?_⟩, ?_⟩
    · rintro _ ⟨i, rfl⟩
      refine ⟨_, triPO_lt3 i, ?_⟩
      rintro _ ⟨j, _, rfl⟩
      fin_cases i <;> fin_cases j <;> exact ⟨_, tri_sum_eval _ _ _⟩
    · simp only [Formula.denote, ↓reduceIte, PartialObservation.canonical, PartialObservation.complete]
      rintro _ ⟨i, rfl⟩
      have hlt := triPO_lt3 i
      simp only [hlt, Option.getD_some]
      rintro _ ⟨j, hij, rfl⟩
      fin_cases i <;> fin_cases j <;> simp at hij <;>
        simp [sumEqTen, xs3, Formula.denote, polarity, tri_sum_eval]
  · intro s
    exact quant_some_nonDisj_symm_fold_satisfies pruningTrace triPO .dom3 .all3 .le3 sumEqFive
      s rootEnv 0 xs3 rfl (fun _ => rfl) triPO_le3 hEq5Truth hEq5Def
  · refine ⟨⟨Set.range xs3, rfl, ?_⟩, ?_⟩
    · rintro _ ⟨i, rfl⟩
      refine ⟨_, triPO_le3 i, ?_⟩
      rintro _ ⟨j, _, rfl⟩
      fin_cases i <;> fin_cases j <;> exact ⟨_, tri_sum_eval _ _ _⟩
    · refine ⟨xs3 1, ⟨1, rfl⟩, xs3 2, ?_, ?_⟩
      · have hle := triPO_le3 1
        simp only [PartialObservation.canonical, PartialObservation.complete, hle, Option.getD_some]
        exact ⟨2, by decide, rfl⟩
      · simp [sumEqFive, xs3, Formula.denote, polarity, PartialObservation.canonical,
          PartialObservation.complete, tri_sum_eval]
  · intro s
    exact quant_no_nonDisj_symm_fold_satisfies pruningTrace triPO .dom3 .all3 .le3 sumEqTen
      s rootEnv 0 xs3 rfl (fun _ => rfl) triPO_le3 hEq10Truth hEq10Def
  · refine ⟨⟨Set.range xs3, rfl, ?_⟩, ?_⟩
    · rintro _ ⟨i, rfl⟩
      refine ⟨_, triPO_le3 i, ?_⟩
      rintro _ ⟨j, _, rfl⟩
      fin_cases i <;> fin_cases j <;> exact ⟨_, tri_sum_eval _ _ _⟩
    · simp only [Formula.denote, ↓reduceIte, PartialObservation.canonical, PartialObservation.complete]
      rintro _ ⟨i, rfl⟩
      have hle := triPO_le3 i
      simp only [hle, Option.getD_some]
      rintro _ ⟨j, hij, rfl⟩
      fin_cases i <;> fin_cases j <;> simp at hij <;>
        simp [sumEqTen, xs3, Formula.denote, polarity, tri_sum_eval]

-- [utest->req~behavioral-formula-denotation~1]
-- [utest->req~behavioral-reference-atoms~1]
/-- Composed symmetric-pair folding and dead-pair pruning on `{1, 2, 3}`:
for guard `u + v = 10` (statically false on `(1, 3)`), pruning dead
upper-triangular pair `(0, 2)` together with symmetric-pair folding preserves
`Satisfies` in BOTH source signs. -/
theorem symm_fold_and_prune_agrees :
    let body : TriPF 2 := .implies (.atom (.integerEqual
      (.binary .add (.coerce (.set (.var 1))) (.coerce (.set (.var 0)))) (.literal 10))) sumGtTwo
    ∀ s : Bool,
      (Formula.quant .all .dom3 (.quant .all .disj3 body)).Satisfies pruningTrace triPO s rootEnv 0 ↔
      (Formula.quant .all .dom3 (.quant .all .aliveLt3 body)).Satisfies pruningTrace triPO s rootEnv 0 := by
  intro body s
  refine quant_all_disj_symm_fold_and_prune_satisfies pruningTrace triPO .dom3 .disj3 .lt3 .aliveLt3
    (.integerEqual (.binary .add (.coerce (.set (.var 1))) (.coerce (.set (.var 0)))) (.literal 10))
    sumGtTwo s rootEnv 0 xs3 xs3_inj alive3 rfl (fun _ => rfl) triPO_lt3 triPO_aliveLt3 ?_ ?_ ?_ ?_
  · rintro s' _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ _
    fin_cases i <;> fin_cases j <;> cases s' <;>
      simp [Formula.denote, polarity, PartialObservation.canonical, PartialObservation.complete,
        sumGtTwo, xs3, tri_sum_eval, tri_sum_gt_eval, Int.add_comm]
  · rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ _
    fin_cases i <;> fin_cases j <;>
      simp [Formula.Defined, sumGtTwo, xs3, tri_sum_eval, tri_sum_gt_eval]
  · intro i j hij hna
    have h02 : i = 0 ∧ j = 2 := by
      unfold alive3 at hna; exact Classical.not_not.mp hna
    rcases h02 with ⟨rfl, rfl⟩
    have h := tri_sum_eval 1 3 10
    simpa [xs3] using h
  · intro i j _ _
    fin_cases i <;> fin_cases j <;> exact ⟨_, tri_sum_gt_eval _ _⟩

/-! ## Witness 4: Boundary 1 — `one` and `lone` fail under symmetric-pair folding -/

def dom12 : CollectionExpr (Fin 3) 0 := .union (.literal 1) (.literal 2)
def disj12 : CollectionExpr (Fin 3) 1 := .diff (.union (.literal 1) (.literal 2)) (.set (.var 0))
def lt12 : CollectionExpr (Fin 3) 1 := .diff (.literal 2) (.set (.var 0))

def sumEqThree : PruningPF 2 :=
  .atom (.integerEqual (.binary .add (.coerce (.set (.var 1))) (.coerce (.set (.var 0))))
    (.literal 3))

private theorem dom12_eval :
    pruningPO.domain dom12 rootEnv 0 = some {Sum.inr 1, Sum.inr 2} := by
  simp [pruningPO, PartialObservation.primitives, dom12, collection, Constraints.lift₂,
    integers, Set.union_singleton, Set.pair_comm]

private theorem disj12_at_1 :
    pruningPO.domain disj12 (rootEnv.push {Sum.inr 1}) 0 = some {Sum.inr 2} := by
  simp only [pruningPO, PartialObservation.primitives, disj12, collection, SetExpr.eval,
    Environment.push_zero, Constraints.lift₂, integers, Option.bind_some, Option.map_some,
    Option.some.injEq]
  ext x
  simp only [Set.mem_sdiff, Set.mem_union, Set.mem_singleton_iff]
  constructor
  · rintro ⟨rfl | rfl, hne⟩
    · exact (hne rfl).elim
    · rfl
  · rintro rfl
    exact ⟨Or.inr rfl, by decide⟩

private theorem disj12_at_2 :
    pruningPO.domain disj12 (rootEnv.push {Sum.inr 2}) 0 = some {Sum.inr 1} := by
  simp only [pruningPO, PartialObservation.primitives, disj12, collection, SetExpr.eval,
    Environment.push_zero, Constraints.lift₂, integers, Option.bind_some, Option.map_some,
    Option.some.injEq]
  ext x
  simp only [Set.mem_sdiff, Set.mem_union, Set.mem_singleton_iff]
  constructor
  · rintro ⟨rfl | rfl, hne⟩
    · rfl
    · exact (hne rfl).elim
  · rintro rfl
    exact ⟨Or.inl rfl, by decide⟩

private theorem lt12_at_1 :
    pruningPO.domain lt12 (rootEnv.push {Sum.inr 1}) 0 = some {Sum.inr 2} := by
  simp only [pruningPO, PartialObservation.primitives, lt12, collection, SetExpr.eval,
    Environment.push_zero, Constraints.lift₂, integers, Option.bind_some, Option.map_some,
    Option.some.injEq]
  ext x
  simp only [Set.mem_sdiff, Set.mem_singleton_iff]
  exact ⟨And.left, fun hx => ⟨hx, by subst hx; decide⟩⟩

private theorem lt12_at_2 :
    pruningPO.domain lt12 (rootEnv.push {Sum.inr 2}) 0 = some ∅ := by
  simp [pruningPO, PartialObservation.primitives, lt12, collection, SetExpr.eval,
    Environment.push_zero, Constraints.lift₂, integers]

-- [utest->req~behavioral-formula-denotation~1]
/-- Boundary 1 (`one` / `lone` counting quantifiers fail under pair folding) on
`{1, 2}` with symmetric `u + v = 3`, proved for BOTH multi-variable ordered-pair
quantification AND nested `Formula.quant .one` / `Formula.quant .lone`! -/
theorem one_and_lone_disj_fold_boundary :
    let xs : Fin 2 → Int := fun i => if i = 0 then 1 else 2
    let disjPairs : Set (Int × Int) := {p | p.1 ∈ ({1, 2} : Set Int) ∧ p.2 ∈ ({1, 2} : Set Int) ∧ p.1 ≠ p.2}
    let foldPairs : Set (Int × Int) := {p | ∃ i j : Fin 2, i < j ∧ p = (xs i, xs j)}
    (¬ Quantifier.one.eval disjPairs (fun p => p.1 + p.2 = 3) ∧
     Quantifier.one.eval foldPairs (fun p => p.1 + p.2 = 3) ∧
     ¬ Quantifier.lone.eval disjPairs (fun p => p.1 + p.2 = 3) ∧
     Quantifier.lone.eval foldPairs (fun p => p.1 + p.2 = 3)) ∧
    (¬ (Formula.quant .one dom12 (.quant .one disj12 sumEqThree)).Satisfies pruningTrace pruningPO true rootEnv 0 ∧
     (Formula.quant .one dom12 (.quant .one lt12 sumEqThree)).Satisfies pruningTrace pruningPO true rootEnv 0 ∧
     ¬ (Formula.quant .lone dom12 (.quant .some disj12 sumEqThree)).Satisfies pruningTrace pruningPO true rootEnv 0 ∧
     (Formula.quant .lone dom12 (.quant .some lt12 sumEqThree)).Satisfies pruningTrace pruningPO true rootEnv 0) := by
  refine ⟨one_and_lone_disj_pair_fold_unsound (P := fun x y : Int => x + y = 3)
      (by decide : (1 : Int) ≠ 2) (fun x y => by rw [Int.add_comm]) (by decide), ?_⟩
  have h12 : pruningPO.atom (.integerEqual (.binary .add (.coerce (.set (.var 1))) (.coerce (.set (.var 0))))
      (.literal 3)) ((rootEnv.push {Sum.inr 1}).push {Sum.inr 2}) 0 = some ((1 : Int) + 2 = 3) :=
    tri_sum_eval 1 2 3
  have h21 : pruningPO.atom (.integerEqual (.binary .add (.coerce (.set (.var 1))) (.coerce (.set (.var 0))))
      (.literal 3)) ((rootEnv.push {Sum.inr 2}).push {Sum.inr 1}) 0 = some ((2 : Int) + 1 = 3) :=
    tri_sum_eval 2 1 3
  exact formula_one_and_lone_disj_fold_unsound pruningTrace pruningPO dom12 disj12 lt12 sumEqThree
    rootEnv 0 (by decide : (Sum.inr (1 : Int) : Object) ≠ Sum.inr 2)
    dom12_eval disj12_at_1 disj12_at_2 lt12_at_1 lt12_at_2
    ⟨_, h12⟩ ⟨_, h21⟩
    (by simp [sumEqThree, Formula.raw, PartialObservation.canonical, PartialObservation.complete, h12])
    (by simp [sumEqThree, Formula.raw, PartialObservation.canonical, PartialObservation.complete, h21])

/-! ## Witness 5: Boundary 2 — Truth-symmetric yet definedness-asymmetric body -/

def dom10 : CollectionExpr (Fin 3) 0 := .union (.literal 1) (.literal 0)
def disj10 : CollectionExpr (Fin 3) 1 := .diff (.union (.literal 1) (.literal 0)) (.set (.var 0))
def lt10 : CollectionExpr (Fin 3) 1 := .diff (.literal 0) (.set (.var 0))

/-- `(10 / u = 10) || True`: canonical truth is `True` (positive) / `False`
(negative) on BOTH `(1, 0)` and `(0, 1)`, yet `Defined` holds on `(1, 0)` and
fails on `(0, 1)` due to `10 / 0`. -/
def asymmDefBody : PruningPF 2 :=
  .or (.atom (.integerEqual (.binary .divide (.literal 10) (.coerce (.set (.var 1)))) (.literal 10)))
    .truth

def xs10 : Fin 2 → Object
  | 0 => Sum.inr 1
  | 1 => Sum.inr 0

private theorem xs10_inj : Function.Injective xs10 := by
  intro i j h
  fin_cases i <;> fin_cases j <;> simp [xs10] at h <;> rfl

private theorem range_xs10 : Set.range xs10 = {Sum.inr 1, Sum.inr 0} := by
  ext x
  simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨i, rfl⟩
    fin_cases i <;> simp [xs10]
  · rintro (rfl | rfl)
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩

-- [utest->req~behavioral-reference-atoms~1]
/-- Boundary 2 (truth-symmetric yet definedness-asymmetric body): on `{1, 0}`
with `(10 / u = 10) || True`, canonical truth is symmetric in both signs,
folded `all i < j` satisfies `Satisfies true` (evaluating only `(1, 0)`), and
unfolded `all disj` fails `Satisfies` in BOTH signs (undefined at `(0, 1)`). -/
theorem defined_asymm_fold_boundary :
    BodyDisjTruthSymm pruningTrace pruningPO.canonical asymmDefBody rootEnv 0 (Set.range xs10) ∧
    (Formula.quant .all dom10 (.quant .all lt10 asymmDefBody)).Satisfies pruningTrace pruningPO true rootEnv 0 ∧
    ¬ (Formula.quant .all dom10 (.quant .all disj10 asymmDefBody)).Satisfies pruningTrace pruningPO true rootEnv 0 ∧
    ¬ (Formula.quant .all dom10 (.quant .all disj10 asymmDefBody)).Satisfies pruningTrace pruningPO false rootEnv 0 := by
  have hOuter : pruningPO.domain dom10 rootEnv 0 = some (Set.range xs10) := by
    rw [range_xs10]
    simp [pruningPO, PartialObservation.primitives, dom10, collection, Constraints.lift₂,
      integers, Set.union_singleton, Set.pair_comm]
  have hDisj : ∀ i : Fin 2, pruningPO.domain disj10 (rootEnv.push {xs10 i}) 0 =
      some (Set.range xs10 \ {xs10 i}) := by
    intro i
    rw [range_xs10]
    simp [pruningPO, PartialObservation.primitives, disj10, collection, SetExpr.eval,
      Environment.push_zero, Constraints.lift₂, integers, Set.union_singleton, Set.pair_comm]
  have hLt : ∀ i : Fin 2, pruningPO.domain lt10 (rootEnv.push {xs10 i}) 0 =
      some {y | ∃ j : Fin 2, i < j ∧ y = xs10 j} := by
    intro i
    fin_cases i
    · simp only [pruningPO, PartialObservation.primitives, lt10, collection, SetExpr.eval,
        Environment.push_zero, Constraints.lift₂, integers, xs10, Option.bind_some, Option.map_some,
        Option.some.injEq]
      ext y
      simp only [Set.mem_sdiff, Set.mem_singleton_iff, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨rfl, _⟩; exact ⟨1, by decide, rfl⟩
      · rintro ⟨j, hj, rfl⟩
        have hj1 : j = 1 := by omega
        subst hj1
        exact ⟨rfl, by decide⟩
    · simp only [pruningPO, PartialObservation.primitives, lt10, collection, SetExpr.eval,
        Environment.push_zero, Constraints.lift₂, integers, xs10, Option.bind_some, Option.map_some,
        Option.some.injEq]
      ext y
      simp only [Set.mem_sdiff, Set.mem_singleton_iff, Set.mem_ofPred_eq, Function.Embedding.coeFn_mk,
        and_not_self, false_iff]
      rintro ⟨j, hj, _⟩
      fin_cases j <;> simp at hj
  have hTruthSymm : BodyDisjTruthSymm pruningTrace pruningPO.canonical asymmDefBody rootEnv 0 (Set.range xs10) := by
    intro s _ _ _ _ _
    cases s <;> simp [asymmDefBody, Formula.denote, polarity]
  have hDef01 : asymmDefBody.Defined pruningTrace pruningPO ((rootEnv.push {xs10 0}).push {xs10 1}) 0 := by
    refine ⟨⟨(10 : Int).tdiv 1 = 10, ?_⟩, trivial⟩
    simp only [pruningPO, PartialObservation.primitives, xs10, Atom.eval, integer_binary_eval]
    rw [coerce_var_singleton _ 1 1 0 rfl]
    rfl
  have hTrue01 : asymmDefBody.denote pruningTrace pruningPO.canonical true
      ((rootEnv.push {xs10 0}).push {xs10 1}) 0 := by
    simp [asymmDefBody, Formula.denote, polarity]
  have hUndef10 : ¬ asymmDefBody.Defined pruningTrace pruningPO
      ((rootEnv.push {xs10 1}).push {xs10 0}) 0 := by
    rintro ⟨⟨p, hp⟩, _⟩
    simp only [pruningPO, PartialObservation.primitives, xs10, Atom.eval, integer_binary_eval] at hp
    rw [coerce_var_singleton _ 1 0 0 rfl] at hp
    simp [Arithmetic.Binary.eval, integer, integerValue, Constraints.lift₂] at hp
  exact truth_symm_defined_asymm_fold_unsound pruningTrace pruningPO dom10 disj10 lt10 asymmDefBody
    rootEnv 0 xs10 xs10_inj hOuter hDisj hLt hTruthSymm hDef01 hTrue01 hUndef10

/-! ## Witness 6: Boundary 3 — Non-associative decimal rounding product in `PrimitiveExpression` -/

def dom47 : CollectionExpr (Fin 3) 0 := .union (.literal 4) (.literal 7)
def disj47 : CollectionExpr (Fin 3) 1 := .diff (.union (.literal 4) (.literal 7)) (.set (.var 0))
def lt47 : CollectionExpr (Fin 3) 1 := .diff (.literal 7) (.set (.var 0))

/-- Genuine `PrimitiveExpression` encoding of 1-decimal-digit half-up rounded
multiplication `(x * y + 5) / 10`. -/
def roundMul10Expr {n : Nat} (x y : IntegerExpr (Fin 3) n) : IntegerExpr (Fin 3) n :=
  .binary .divide (.binary .add (.binary .multiply x y) (.literal 5)) (.literal 10)

/-- `roundMul10(roundMul10(u, 6), v) = 1`: models decimal `product_values ((u ++ 0.6) ++ v) = 0.1`. -/
def roundMulBody : PruningPF 2 :=
  .atom (.integerEqual
    (roundMul10Expr (roundMul10Expr (.coerce (.set (.var 1))) (.literal 6))
      (.coerce (.set (.var 0))))
    (.literal 1))

private theorem roundMulBody_eval (u v : Int) :
    pruningPO.atom (.integerEqual
        (roundMul10Expr (roundMul10Expr (.coerce (.set (.var 1))) (.literal 6))
          (.coerce (.set (.var 0))))
        (.literal 1))
      ((rootEnv.push {Sum.inr u}).push {Sum.inr v}) 0 =
      some (roundMul10Int (roundMul10Int u 6) v = 1) := by
  simp only [pruningPO, PartialObservation.primitives, roundMul10Expr, Atom.eval, integer_binary_eval]
  rw [coerce_var_singleton _ 1 u 0 rfl, coerce_var_singleton _ 0 v 0 rfl]
  rfl

-- [utest->req~behavioral-formula-denotation~1]
/-- Boundary 3 (non-associative decimal rounding product breaking swap symmetry)
directly as a `PrimitiveExpression` `Formula` on `{4, 7}`:
- `roundMul10` is commutative (`roundMul10_comm`), yet non-associative
  (`(4 ⊗ 6) ⊗ 7 = 1 ≠ 2 = (7 ⊗ 6) ⊗ 4`),
- Folded `all i < j` evaluates only `(4, 7) ↦ 1 = 1` and SATISFIES `true`,
- Unfolded `all disj` also evaluates `(7, 4) ↦ 2 ≠ 1` and FAILS `Satisfies true`! -/
theorem roundMul10_primitive_fold_boundary :
    (roundMul10 (roundMul10 4 6) 7 = 1 ∧ roundMul10 (roundMul10 7 6) 4 = 2) ∧
    (Formula.quant .all dom47 (.quant .all lt47 roundMulBody)).Satisfies pruningTrace pruningPO true rootEnv 0 ∧
    ¬ (Formula.quant .all dom47 (.quant .all disj47 roundMulBody)).Satisfies pruningTrace pruningPO true rootEnv 0 := by
  have hDom : pruningPO.domain dom47 rootEnv 0 = some {Sum.inr 4, Sum.inr 7} := by
    simp [pruningPO, PartialObservation.primitives, dom47, collection, Constraints.lift₂,
      integers, Set.union_singleton, Set.pair_comm]
  have hLt4 : pruningPO.domain lt47 (rootEnv.push {Sum.inr 4}) 0 = some {Sum.inr 7} := by
    simp only [pruningPO, PartialObservation.primitives, lt47, collection, SetExpr.eval,
      Environment.push_zero, Constraints.lift₂, integers, Option.bind_some, Option.map_some,
      Option.some.injEq]
    ext x
    simp only [Set.mem_sdiff, Set.mem_singleton_iff]
    exact ⟨And.left, fun hx => ⟨hx, by subst hx; decide⟩⟩
  have hLt7 : pruningPO.domain lt47 (rootEnv.push {Sum.inr 7}) 0 = some ∅ := by
    simp [pruningPO, PartialObservation.primitives, lt47, collection, SetExpr.eval,
      Environment.push_zero, Constraints.lift₂, integers]
  have hDisj7 : pruningPO.domain disj47 (rootEnv.push {Sum.inr 7}) 0 = some {Sum.inr 4} := by
    simp only [pruningPO, PartialObservation.primitives, disj47, collection, SetExpr.eval,
      Environment.push_zero, Constraints.lift₂, integers, Option.bind_some, Option.map_some,
      Option.some.injEq]
    ext x
    simp only [Set.mem_sdiff, Set.mem_union, Set.mem_singleton_iff]
    constructor
    · rintro ⟨rfl | rfl, hne⟩
      · rfl
      · exact (hne rfl).elim
    · rintro rfl
      exact ⟨Or.inl rfl, by decide⟩
  refine ⟨⟨rfl, rfl⟩, ?_, ?_⟩
  · refine ⟨⟨{Sum.inr 4, Sum.inr 7}, hDom, ?_⟩, ?_⟩
    · rintro x (rfl | rfl)
      · refine ⟨{Sum.inr 7}, hLt4, ?_⟩
        rintro y rfl
        exact ⟨_, roundMulBody_eval 4 7⟩
      · exact ⟨∅, hLt7, fun _ hy => hy.elim⟩
    · simp only [Formula.denote, ↓reduceIte, PartialObservation.canonical, PartialObservation.complete,
        hDom, Option.getD_some]
      rintro x (rfl | rfl)
      · simp only [hLt4, Option.getD_some]
        rintro y rfl
        have he := roundMulBody_eval 4 7
        simp only [roundMulBody, Formula.denote, polarity, ↓reduceIte, he, Option.getD_some]
        decide
      · simp only [hLt7, Option.getD_some]
        intro _ hy; exact hy.elim
  · rintro ⟨_, hden⟩
    simp only [Formula.denote, ↓reduceIte, PartialObservation.canonical, PartialObservation.complete,
      hDom, Option.getD_some] at hden
    have h7 := hden (Sum.inr 7) (Or.inr rfl)
    simp only [hDisj7, Option.getD_some] at h7
    have h74 := h7 (Sum.inr 4) rfl
    have he := roundMulBody_eval 7 4
    simp only [roundMulBody, Formula.denote, polarity, ↓reduceIte, he, Option.getD_some] at h74
    exact (by decide : roundMul10Int (roundMul10Int 7 6) 4 ≠ 1) h74

/-! ## Witness 7: Disjoint guard (`u ≠ v => 10 / (u - v) = ...`) diagonal boundary -/

def all12 : CollectionExpr (Fin 3) 1 := .union (.literal 1) (.literal 2)

def divDiffBody : PruningPF 2 :=
  .atom (.integerEqual
    (.binary .divide (.literal 10)
      (.binary .subtract (.coerce (.set (.var 1))) (.coerce (.set (.var 0)))))
    (.binary .divide (.literal 10)
      (.binary .subtract (.coerce (.set (.var 1))) (.coerce (.set (.var 0))))))

def neqVars : PruningPF 2 :=
  .not (.atom (.equal (.set (.var 1)) (.set (.var 0))))

-- [utest->req~behavioral-reference-atoms~1]
/-- Diagonal D3 boundary between domain-restricted `all disj u; v | 10/(u-v) = 10/(u-v)`
and guarded `all u; v | (u != v => 10/(u-v) = 10/(u-v))` on `{1, 2}`:
- Domain-restricted `disj` (and folded `i < j`) never evaluates diagonal `(1, 1)`
  and SATISFIES `true`.
- Guarded `u != v => body` evaluates `body` on `(1, 1)` under strict D3 and is
  UNDEFINED (`¬ Satisfies true ∧ ¬ Satisfies false`)! -/
theorem disj_guard_diagonal_definedness_boundary :
    (Formula.quant .all dom12 (.quant .all disj12 divDiffBody)).Satisfies pruningTrace pruningPO true rootEnv 0 ∧
    (Formula.quant .all dom12 (.quant .all lt12 divDiffBody)).Satisfies pruningTrace pruningPO true rootEnv 0 ∧
    ¬ (Formula.quant .all dom12 (.quant .all all12 (.implies neqVars divDiffBody))).Satisfies
        pruningTrace pruningPO true rootEnv 0 ∧
    ¬ (Formula.quant .all dom12 (.quant .all all12 (.implies neqVars divDiffBody))).Satisfies
        pruningTrace pruningPO false rootEnv 0 := by
  have h12eval : pruningPO.atom (.integerEqual
      (.binary .divide (.literal 10) (.binary .subtract (.coerce (.set (.var 1))) (.coerce (.set (.var 0)))))
      (.binary .divide (.literal 10) (.binary .subtract (.coerce (.set (.var 1))) (.coerce (.set (.var 0))))))
      ((rootEnv.push {Sum.inr 1}).push {Sum.inr 2}) 0 = some True := by
    simp only [pruningPO, PartialObservation.primitives, Atom.eval, integer_binary_eval]
    rw [coerce_var_singleton _ 1 1 0 rfl, coerce_var_singleton _ 0 2 0 rfl]
    simp [Arithmetic.Binary.eval, Arithmetic.Binary.apply, integer, integerValue, Constraints.lift₂]
  have h21eval : pruningPO.atom (.integerEqual
      (.binary .divide (.literal 10) (.binary .subtract (.coerce (.set (.var 1))) (.coerce (.set (.var 0)))))
      (.binary .divide (.literal 10) (.binary .subtract (.coerce (.set (.var 1))) (.coerce (.set (.var 0))))))
      ((rootEnv.push {Sum.inr 2}).push {Sum.inr 1}) 0 = some True := by
    simp only [pruningPO, PartialObservation.primitives, Atom.eval, integer_binary_eval]
    rw [coerce_var_singleton _ 1 2 0 rfl, coerce_var_singleton _ 0 1 0 rfl]
    simp [Arithmetic.Binary.eval, Arithmetic.Binary.apply, integer, integerValue, Constraints.lift₂]
  have h11undef : ¬ divDiffBody.Defined pruningTrace pruningPO
      ((rootEnv.push {Sum.inr 1}).push {Sum.inr 1}) 0 := by
    rintro ⟨p, hp⟩
    simp only [pruningPO, PartialObservation.primitives, Atom.eval, integer_binary_eval] at hp
    rw [coerce_var_singleton _ 1 1 0 rfl, coerce_var_singleton _ 0 1 0 rfl] at hp
    simp [Arithmetic.Binary.eval, Arithmetic.Binary.apply, integer, integerValue, Constraints.lift₂] at hp
  have hAll12 : pruningPO.domain all12 (rootEnv.push {Sum.inr 1}) 0 = some {Sum.inr 1, Sum.inr 2} := by
    simp [pruningPO, PartialObservation.primitives, all12, collection, Constraints.lift₂,
      integers, Set.union_singleton, Set.pair_comm]
  have hGuardUndef : ¬ (Formula.quant .all dom12 (.quant .all all12 (.implies neqVars divDiffBody))).Defined
      pruningTrace pruningPO rootEnv 0 := by
    rintro ⟨S, hS, hall⟩
    rw [dom12_eval] at hS; cases hS
    obtain ⟨T, hT, hinner⟩ := hall (Sum.inr 1) (Or.inl rfl)
    rw [hAll12] at hT; cases hT
    exact h11undef (hinner (Sum.inr 1) (Or.inl rfl)).2
  refine ⟨?_, ?_, (Formula.undefined_neither pruningTrace pruningPO _ rootEnv 0 hGuardUndef).1,
    (Formula.undefined_neither pruningTrace pruningPO _ rootEnv 0 hGuardUndef).2⟩
  · refine ⟨⟨{Sum.inr 1, Sum.inr 2}, dom12_eval, ?_⟩, ?_⟩
    · rintro x (rfl | rfl)
      · exact ⟨{Sum.inr 2}, disj12_at_1, fun y hy => by rw [Set.mem_singleton_iff.mp hy]; exact ⟨True, h12eval⟩⟩
      · exact ⟨{Sum.inr 1}, disj12_at_2, fun y hy => by rw [Set.mem_singleton_iff.mp hy]; exact ⟨True, h21eval⟩⟩
    · simp only [Formula.denote, ↓reduceIte, PartialObservation.canonical, PartialObservation.complete,
        dom12_eval, Option.getD_some]
      rintro x (rfl | rfl)
      · simp only [disj12_at_1, Option.getD_some]
        rintro y rfl
        simp [divDiffBody, Formula.denote, polarity, h12eval]
      · simp only [disj12_at_2, Option.getD_some]
        rintro y rfl
        simp [divDiffBody, Formula.denote, polarity, h21eval]
  · refine ⟨⟨{Sum.inr 1, Sum.inr 2}, dom12_eval, ?_⟩, ?_⟩
    · rintro x (rfl | rfl)
      · exact ⟨{Sum.inr 2}, lt12_at_1, fun y hy => by rw [Set.mem_singleton_iff.mp hy]; exact ⟨True, h12eval⟩⟩
      · exact ⟨∅, lt12_at_2, fun _ hy => hy.elim⟩
    · simp only [Formula.denote, ↓reduceIte, PartialObservation.canonical, PartialObservation.complete,
        dom12_eval, Option.getD_some]
      rintro x (rfl | rfl)
      · simp only [lt12_at_1, Option.getD_some]
        rintro y rfl
        simp [divDiffBody, Formula.denote, polarity, h12eval]
      · simp only [lt12_at_2, Option.getD_some]
        intro _ hy; exact hy.elim

end Clafer.Behavioral.QuantifierPruningExamples
