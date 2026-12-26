module

public import Clafer.Behavioral.FiniteSetIntersection
public import Clafer.Behavioral.PrimitiveExpressionExamples
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Tactic.FinCases

/-!
# Concrete witnesses and counterexamples for finite-domain set intersection, clique cover, and monotonic lookup rewrites

Kernel-checked positive witnesses and negative counterexamples for
`Clafer.Behavioral.FiniteSetIntersection` (`gsdlab/clafer-semantics#447`,
`gsdlab/chocosolver#194` / PR #222):

1. Exact PB lowering across all six `CardOp`s and extreme bounds `k ∈ {-1, 0, 1, 5}`,
   plus `no` (2-SAT clauses), `some`, `lone`, and `one`.
2. Missing-domain-coverage counterexample (`x = 3 ∉ D = {0, 1, 2}` in `A ∩ B = {2, 3}`):
   `pbCount = 1 < 2 = (A ∩ B).ncard`, so unguarded `pbCount ≤ 1` unsoundly yields `True`.
3. D3 strict-definedness counterexample: undefined operand (`none` and
   `CollectionExpr.integer (.binary .divide (.literal 1) (.literal 0))`) makes
   `#(A ∩ B) ≤ 1` undefined (`none`), failing `Formula.Satisfies` in both polarities.
4. Disjoint clique-cover witnesses: slack (`sum = 3 ≤ 4`), exact cover (`sum = 4 = |D|`),
   over-capacity UNSAT (`sum = 5 > 4`), and non-disjoint overlapping boundary (`sum = 6 > 4`).
5. Strictly increasing (`![10, 20, 35, 50]`), strictly decreasing (`![50, 35, 20, 10]`),
   and non-strict monotonic plateau (`![5, 5, 10]`) counterexample breaking all six
   comparison bi-implications.
-/

@[expose] public section
namespace Clafer.Behavioral.FiniteSetIntersectionExamples

open Clafer.Behavioral
open Clafer.Behavioral.FiniteSetIntersection
open scoped BigOperators

/-! ## 1. Finite-domain PB lowering & multiplicity quantifiers -/

def dom4 : Finset Nat := {0, 1, 2, 3}
def dom3 : Finset Nat := {0, 1, 2}

def setA : Set Nat := ({0, 2} : Finset Nat)
def setB : Set Nat := ({1, 2, 3} : Finset Nat)

def setA0 : Set Nat := ({0, 1} : Finset Nat)
def setB0 : Set Nat := ({2, 3} : Finset Nat)

def setB2 : Set Nat := ({0, 2, 3} : Finset Nat)

def setA_uncov : Set Nat := ({0, 2, 3} : Finset Nat)
def setB_uncov : Set Nat := ({2, 3} : Finset Nat)

def modelAB : IndicatorModel dom4 setA setB where
  inA x := x == 0 || x == 2
  inB x := x == 1 || x == 2 || x == 3
  both x := (x == 0 || x == 2) && (x == 1 || x == 2 || x == 3)
  inA_spec x _ := by simp [setA]
  inB_spec x _ := by simp [setB, or_assoc]
  both_spec _ _ := rfl

def modelDisj : IndicatorModel dom4 setA0 setB0 where
  inA x := x == 0 || x == 1
  inB x := x == 2 || x == 3
  both x := (x == 0 || x == 1) && (x == 2 || x == 3)
  inA_spec x _ := by simp [setA0]
  inB_spec x _ := by simp [setB0]
  both_spec _ _ := rfl

def modelTwo : IndicatorModel dom4 setA setB2 where
  inA x := x == 0 || x == 2
  inB x := x == 0 || x == 2 || x == 3
  both x := (x == 0 || x == 2) && (x == 0 || x == 2 || x == 3)
  inA_spec x _ := by simp [setA]
  inB_spec x _ := by simp [setB2, or_assoc]
  both_spec _ _ := rfl

theorem setAB_bothCovered : BothCoveredBy dom4 setA setB := by
  constructor <;> intro x hx <;> simp [setA, setB, dom4] at hx ⊢ <;> omega

theorem setAB_pbCount_eq_one : pbCount dom4 (inInter setA setB) = 1 := by
  rw [← indicatorModel_sum_eq_pbCount modelAB]
  decide

theorem setDisj_bothCovered : BothCoveredBy dom4 setA0 setB0 := by
  constructor <;> intro x hx <;> simp [setA0, setB0, dom4] at hx ⊢ <;> omega

theorem setDisj_pbCount_eq_zero : pbCount dom4 (inInter setA0 setB0) = 0 := by
  rw [← indicatorModel_sum_eq_pbCount modelDisj]
  decide

theorem setTwo_bothCovered : BothCoveredBy dom4 setA setB2 := by
  constructor <;> intro x hx <;> simp [setA, setB2, dom4] at hx ⊢ <;> omega

theorem setTwo_pbCount_eq_two : pbCount dom4 (inInter setA setB2) = 2 := by
  rw [← indicatorModel_sum_eq_pbCount modelTwo]
  decide

-- [utest->req~behavioral-reference-atoms~1]
/-- Positive witness: `pbCount` agrees with `(A ∩ B).ncard` across all six `CardOp`s
and extreme integer thresholds `k ∈ {-1, 0, 1, 5}` (including `k < 0` and `k > |D|`). -/
theorem pb_cardOp_all_thresholds_witness :
    (setA ∩ setB).ncard = 1 ∧
    (∀ op : CardOp, ∀ k : Int,
      op.eval ((setA ∩ setB).ncard : Int) k ↔ op.eval (modelAB.sum : Int) k) ∧
    (¬ CardOp.le.eval ((setA ∩ setB).ncard : Int) (-1)) ∧
    (CardOp.gt.eval ((setA ∩ setB).ncard : Int) 0) ∧
    (CardOp.eq.eval ((setA ∩ setB).ncard : Int) 1) ∧
    (CardOp.lt.eval ((setA ∩ setB).ncard : Int) 5) := by
  have hnc : (setA ∩ setB).ncard = 1 := by
    rw [ncard_inter_eq_pbCount_of_both dom4 setA setB setAB_bothCovered, setAB_pbCount_eq_one]
  refine ⟨hnc,
    fun op k => cardOp_inter_iff_indicatorSum modelAB setAB_bothCovered.inter_covered op k,
    ?_, ?_, ?_, ?_⟩ <;> simp [hnc, CardOp.eval]

-- [utest->req~behavioral-reference-atoms~1]
/-- Positive witness: `no (A₀ ∩ B₀)` holds iff every 2-SAT clause `!inA[i] ∨ !inB[i]`
holds on `D` and `pbCount = 0`. -/
theorem no_inter_twoSat_witness :
    setA0 ∩ setB0 = ∅ ∧
    (∀ x ∈ dom4, modelDisj.inA x = false ∨ modelDisj.inB x = false) ∧
    pbCount dom4 (inInter setA0 setB0) = 0 := by
  have hzero := setDisj_pbCount_eq_zero
  have hempty : setA0 ∩ setB0 = ∅ :=
    (no_inter_iff_pbCount_zero dom4 setA0 setB0 setDisj_bothCovered.inter_covered).mpr hzero
  have h2sat := (no_inter_iff_twoSat modelDisj setDisj_bothCovered.inter_covered).mp hempty
  exact ⟨hempty, h2sat, hzero⟩

-- [utest->req~behavioral-reference-atoms~1]
/-- Positive/negative witness separating `some`, `lone`, and `one` across
cardinalities 0 (`setA0 ∩ setB0`), 1 (`setA ∩ setB`), and 2 (`setA ∩ setB2`). -/
theorem quantifiers_zero_one_two_witness :
    (¬ (setA0 ∩ setB0).Nonempty ∧ (setA0 ∩ setB0).Subsingleton ∧ ¬ (∃! x, x ∈ setA0 ∩ setB0)) ∧
    ((setA ∩ setB).Nonempty ∧ (setA ∩ setB).Subsingleton ∧ (∃! x, x ∈ setA ∩ setB)) ∧
    ((setA ∩ setB2).Nonempty ∧ ¬ (setA ∩ setB2).Subsingleton ∧ ¬ (∃! x, x ∈ setA ∩ setB2)) := by
  have h0 := setDisj_pbCount_eq_zero
  have h1 := setAB_pbCount_eq_one
  have h2 := setTwo_pbCount_eq_two
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
  · rw [some_inter_iff_pbCount_ge_one dom4 setA0 setB0 setDisj_bothCovered.inter_covered, h0]
    decide
  · rw [subsingleton_inter_iff_pbCount_le_one dom4 setA0 setB0 setDisj_bothCovered.inter_covered, h0]
    decide
  · rw [unique_inter_iff_pbCount_eq_one dom4 setA0 setB0 setDisj_bothCovered.inter_covered, h0]
    decide
  · rw [some_inter_iff_pbCount_ge_one dom4 setA setB setAB_bothCovered.inter_covered, h1]
  · rw [subsingleton_inter_iff_pbCount_le_one dom4 setA setB setAB_bothCovered.inter_covered, h1]
  · rw [unique_inter_iff_pbCount_eq_one dom4 setA setB setAB_bothCovered.inter_covered, h1]
  · rw [some_inter_iff_pbCount_ge_one dom4 setA setB2 setTwo_bothCovered.inter_covered, h2]
    decide
  · rw [subsingleton_inter_iff_pbCount_le_one dom4 setA setB2 setTwo_bothCovered.inter_covered, h2]
    decide
  · rw [unique_inter_iff_pbCount_eq_one dom4 setA setB2 setTwo_bothCovered.inter_covered, h2]
    decide

/-! ## 2. Missing domain coverage & D3 undefined-operand counterexamples -/

def modelUncov : IndicatorModel dom3 setA_uncov setB_uncov where
  inA x := x == 0 || x == 2 || x == 3
  inB x := x == 2 || x == 3
  both x := (x == 0 || x == 2 || x == 3) && (x == 2 || x == 3)
  inA_spec x _ := by simp [setA_uncov, or_assoc]
  inB_spec x _ := by simp [setB_uncov]
  both_spec _ _ := rfl

-- [utest->req~behavioral-reference-atoms~1]
/-- Counterexample 1 (missing domain coverage): `x = 3 ∈ A ∩ B` with `3 ∉ dom3 = {0, 1, 2}`.
`pbCount dom3 (inInter A B) = 1 < 2 = (A ∩ B).ncard`, so unguarded `pbCount ≤ 1`
evaluates to `True` while the true constraint `#(A ∩ B) ≤ 1` is `False`! -/
theorem missing_domain_coverage_counterexample :
    pbCount dom3 (inInter setA_uncov setB_uncov) = 1 ∧
    (setA_uncov ∩ setB_uncov).ncard = 2 ∧
    pbCount dom3 (inInter setA_uncov setB_uncov) < (setA_uncov ∩ setB_uncov).ncard ∧
    CardOp.le.eval (pbCount dom3 (inInter setA_uncov setB_uncov) : Int) 1 ∧
    ¬ CardOp.le.eval ((setA_uncov ∩ setB_uncov).ncard : Int) 1 := by
  have hpb : pbCount dom3 (inInter setA_uncov setB_uncov) = 1 := by
    rw [← indicatorModel_sum_eq_pbCount modelUncov]
    decide
  have hcov4 : CoveredBy dom4 (setA_uncov ∩ setB_uncov) := by
    intro x hx
    simp [setA_uncov, setB_uncov, dom4] at hx ⊢
    omega
  have hnc : (setA_uncov ∩ setB_uncov).ncard = 2 := by
    rw [ncard_inter_eq_pbCount dom4 setA_uncov setB_uncov hcov4]
    let m4 : IndicatorModel dom4 setA_uncov setB_uncov :=
      { inA := fun x => x == 0 || x == 2 || x == 3
        inB := fun x => x == 2 || x == 3
        both := fun x => (x == 0 || x == 2 || x == 3) && (x == 2 || x == 3)
        inA_spec := fun x _ => by simp [setA_uncov, or_assoc]
        inB_spec := fun x _ => by simp [setB_uncov]
        both_spec := fun _ _ => rfl }
    rw [← indicatorModel_sum_eq_pbCount m4]
    decide
  have hlt : pbCount dom3 (inInter setA_uncov setB_uncov) < (setA_uncov ∩ setB_uncov).ncard :=
    pbCount_undercounts_of_uncovered dom3 setA_uncov setB_uncov
      (inter_finite_of_covered hcov4)
      (x₀ := 3)
      (by simp [setA_uncov, setB_uncov])
      (by decide)
  refine ⟨hpb, hnc, hlt, ?_, ?_⟩ <;> simp [hpb, hnc, CardOp.eval]

/-- Undefined division-by-zero collection expression (`1 / 0`). -/
def divZeroCollection : CollectionExpr (Fin 3) 0 :=
  .integer (.binary .divide (.literal 1) (.literal 0))

/-- `#((1 / 0) ∩ {0}) ≤ 1` encoded in `Formula` as `¬ (1 < #((1 / 0) ∩ {0}))`. -/
def divZeroInterLeOneFormula :
    Formula (PrimitiveExpression.Atom (Fin 3)) (CollectionExpr (Fin 3)) 0 :=
  .not (.atom (.less (.literal 1) (.cardinality (.inter divZeroCollection (.literal 0)))))

-- [utest->req~behavioral-reference-atoms~1]
/-- Counterexample 2 (D3 undefined operand):
- At the `Option (Set U)` layer, `partialInterCard .le 1 none (some {0}) = none ≠ some True`.
- At the `PartialObservation.primitives` layer, `#((1 / 0) ∩ {0}) ≤ 1` fails
  `Formula.Satisfies` in BOTH polarities (`true` and `false`). -/
theorem undefined_operand_d3_counterexample :
    partialInterCard .le 1 (none : Option (Set Nat)) (some ({0} : Set Nat)) = none ∧
    partialInterCard .le 1 (none : Option (Set Nat)) (some ({0} : Set Nat)) ≠ some True ∧
    ¬ divZeroInterLeOneFormula.Satisfies PrimitiveExpressionExamples.trace
        (PartialObservation.primitives PrimitiveExpressionExamples.model
          PrimitiveExpressionExamples.trace PrimitiveExpressionExamples.integers)
        true (.closed (.inl 0)) 0 ∧
    ¬ divZeroInterLeOneFormula.Satisfies PrimitiveExpressionExamples.trace
        (PartialObservation.primitives PrimitiveExpressionExamples.model
          PrimitiveExpressionExamples.trace PrimitiveExpressionExamples.integers)
        false (.closed (.inl 0)) 0 := by
  have hnone : PrimitiveExpression.collection
      PrimitiveExpressionExamples.model.toEffectiveCore
      (Structural.observed PrimitiveExpressionExamples.model PrimitiveExpressionExamples.trace)
      PrimitiveExpressionExamples.integers (.closed (.inl 0)) 0 divZeroCollection = none := by
    simp [divZeroCollection, PrimitiveExpression.collection, PrimitiveExpression.integerValue,
      Arithmetic.Binary.eval, Arithmetic.Binary.apply]
  have hneither := prim_inter_le_undefined_neither
    PrimitiveExpressionExamples.model PrimitiveExpressionExamples.trace
    PrimitiveExpressionExamples.integers (.closed (.inl 0)) 0
    divZeroCollection (.literal 0) 1 hnone
  exact ⟨rfl, partialInterCard_none_ne_some_true .le 1 _, hneither.1, hneither.2⟩

/-! ## 3. Exact disjoint clique-cover witnesses -/

def cliqueSlack : Fin 2 → Finset Nat := ![{0}, {1, 2}]
def cliqueSlackSizes : Fin 2 → Nat := ![1, 2]

def cliqueExact : Fin 3 → Finset Nat := ![{0}, {1, 2}, {3}]
def cliqueExactSizes : Fin 3 → Nat := ![1, 2, 1]

def cliqueOverSizes : Fin 3 → Nat := ![2, 2, 1]

def cliqueOverlap : Fin 3 → Finset Nat := ![{0, 1}, {1, 2}, {2, 3}]

-- [utest->req~behavioral-reference-atoms~1]
/-- Disjoint clique with slack (`|D| = 4`, sizes `[1, 2]`, sum `3 ≤ 4`):
feasible disjoint subsets inside `D`, leaving element `3 ∈ D` uncovered. -/
theorem disjoint_clique_slack_witness :
    (∀ i, cliqueSlack i ⊆ dom4) ∧
    (Pairwise fun i j => Disjoint (cliqueSlack i) (cliqueSlack j)) ∧
    (∑ i, cliqueSlackSizes i ≤ dom4.card) ∧
    (3 ∈ dom4 ∧ ∀ i, 3 ∉ cliqueSlack i) := by
  have hsub : ∀ i, cliqueSlack i ⊆ dom4 := by
    intro i; fin_cases i <;> decide
  have hdisj : Pairwise fun i j => Disjoint (cliqueSlack i) (cliqueSlack j) := by
    intro i j hij; fin_cases i <;> fin_cases j <;> simp_all [cliqueSlack]
  have hcard : ∀ i, (cliqueSlack i).card = cliqueSlackSizes i := by
    intro i; fin_cases i <;> decide
  refine ⟨hsub, hdisj, disjoint_clique_sum_le_card dom4 cliqueSlack cliqueSlackSizes hsub hdisj hcard,
    by decide, fun i => by fin_cases i <;> decide⟩

-- [utest->req~behavioral-reference-atoms~1]
/-- Exact disjoint clique cover (`|D| = 4`, sizes `[1, 2, 1]`, sum `4 = |D|`):
every element of `D` belongs to a unique clique member `S i`. -/
theorem disjoint_clique_exact_cover_witness :
    (∀ i, cliqueExact i ⊆ dom4) ∧
    (Pairwise fun i j => Disjoint (cliqueExact i) (cliqueExact j)) ∧
    (∑ i, cliqueExactSizes i = dom4.card) ∧
    (∀ x ∈ dom4, ∃! i, x ∈ cliqueExact i) := by
  have hsub : ∀ i, cliqueExact i ⊆ dom4 := by
    intro i; fin_cases i <;> decide
  have hdisj : Pairwise fun i j => Disjoint (cliqueExact i) (cliqueExact j) := by
    intro i j hij; fin_cases i <;> fin_cases j <;> simp_all [cliqueExact]
  have hcard : ∀ i, (cliqueExact i).card = cliqueExactSizes i := by
    intro i; fin_cases i <;> decide
  have hsum : ∑ i, cliqueExactSizes i = dom4.card := by decide
  exact ⟨hsub, hdisj, hsum,
    disjoint_clique_exact_unique_cover dom4 cliqueExact cliqueExactSizes hsub hdisj hcard hsum⟩

-- [utest->req~behavioral-reference-atoms~1]
/-- Over-capacity clique UNSAT witness: no 3 pairwise-disjoint subsets of `dom4`
(`|D| = 4`) can have sizes `[2, 2, 1]` (`sum = 5 > 4`). -/
theorem disjoint_clique_over_capacity_unsat :
    ¬ ∃ S : Fin 3 → Finset Nat,
      (∀ i, S i ⊆ dom4) ∧
      (Pairwise fun i j => Disjoint (S i) (S j)) ∧
      (∀ i, (S i).card = cliqueOverSizes i) := by
  rintro ⟨S, hsub, hdisj, hcard⟩
  exact disjoint_clique_unsat_of_sum_gt dom4 S cliqueOverSizes hsub hdisj hcard (by decide)

-- [utest->req~behavioral-reference-atoms~1]
/-- Boundary witness: dropping pairwise disjointness allows overlapping subsets
of `dom4` whose cardinalities sum to `6 > 4 = |D|`. -/
theorem non_disjoint_clique_sum_exceeds_card_witness :
    (∀ i, cliqueOverlap i ⊆ dom4) ∧
    (dom4.card < ∑ i, (cliqueOverlap i).card) ∧
    ¬ (Pairwise fun i j => Disjoint (cliqueOverlap i) (cliqueOverlap j)) := by
  refine ⟨fun i => by fin_cases i <;> decide, by decide, ?_⟩
  intro hdisj
  have h01 : Disjoint (cliqueOverlap 0) (cliqueOverlap 1) := hdisj (by decide)
  exact Finset.disjoint_left.mp h01 (by decide : 1 ∈ cliqueOverlap 0) (by decide : 1 ∈ cliqueOverlap 1)

/-! ## 4. Monotonic lookup comparison rewrite witnesses & plateau counterexample -/

def incTable : Fin 4 → Int := ![10, 20, 35, 50]
def decTable : Fin 4 → Int := ![50, 35, 20, 10]
def plateauTable : Fin 3 → Int := ![5, 5, 10]

-- [utest->req~behavioral-reference-atoms~1]
/-- Strictly increasing lookup table `![10, 20, 35, 50]` preserves all six
comparison operators across all pairs `(a, b) : Fin 4 × Fin 4`. -/
theorem strict_increasing_table_witness :
    StrictMono incTable ∧
    ∀ (op : CardOp) (a b : Fin 4),
      op.evalOrder (incTable a) (incTable b) ↔ op.evalOrder a b := by
  have hmono : StrictMono incTable := by
    rw [strictMono_fin_iff_adjacent]
    intro i hi
    match i with
    | 0 => change incTable 0 < incTable 1; decide
    | 1 => change incTable 1 < incTable 2; decide
    | 2 => change incTable 2 < incTable 3; decide
    | n + 3 => omega
  exact ⟨hmono, fun op a b =>
    strictMonoOn_cardOp_iff (hmono.strictMonoOn Set.univ) op trivial trivial⟩

-- [utest->req~behavioral-reference-atoms~1]
/-- Strictly decreasing lookup table `![50, 35, 20, 10]` flips `< ↔ >` and
`≤ ↔ ≥` while preserving `=` and `≠` across all pairs `(a, b) : Fin 4 × Fin 4`. -/
theorem strict_decreasing_table_witness :
    StrictAnti decTable ∧
    ∀ (op : CardOp) (a b : Fin 4),
      op.evalOrder (decTable a) (decTable b) ↔ op.flip.evalOrder a b := by
  have hanti : StrictAnti decTable := by
    rw [strictAnti_fin_iff_adjacent]
    intro i hi
    match i with
    | 0 => change decTable 1 < decTable 0; decide
    | 1 => change decTable 2 < decTable 1; decide
    | 2 => change decTable 3 < decTable 2; decide
    | n + 3 => omega
  exact ⟨hanti, fun op a b =>
    strictAntiOn_cardOp_iff (hanti.strictAntiOn Set.univ) op trivial trivial⟩

-- [utest->req~behavioral-reference-atoms~1]
/-- Counterexample 3 (non-strict monotonicity plateau): `plateauTable = ![5, 5, 10]`
is `Monotone` (`MonotoneOn` on `Set.univ`), NOT `StrictMono`, and breaks all six
comparison bi-implications (`<`, `≤`, `=`, `≠`, `>`, `≥`) on the plateau indices
`{0, 1}` (at `(0, 1)` and `(1, 0)`). -/
theorem non_strict_monotone_plateau_counterexample :
    Monotone plateauTable ∧
    ¬ StrictMono plateauTable ∧
    ¬ (plateauTable 0 < plateauTable 1) ∧
    ¬ (plateauTable 0 < plateauTable 1 ↔ (0 : Fin 3) < 1) ∧
    ¬ (plateauTable 1 ≤ plateauTable 0 ↔ (1 : Fin 3) ≤ 0) ∧
    ¬ (plateauTable 0 = plateauTable 1 ↔ (0 : Fin 3) = 1) ∧
    ¬ (plateauTable 0 ≠ plateauTable 1 ↔ (0 : Fin 3) ≠ 1) ∧
    ¬ (plateauTable 1 > plateauTable 0 ↔ (1 : Fin 3) > 0) ∧
    ¬ (plateauTable 0 ≥ plateauTable 1 ↔ (0 : Fin 3) ≥ 1) := by
  have hmono : Monotone plateauTable := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> first | decide | exact absurd hab (by decide)
  have hnot_strict : ¬ StrictMono plateauTable := by
    intro hs
    have hlt : plateauTable 0 < plateauTable 1 := hs (by decide : (0 : Fin 3) < 1)
    exact absurd hlt (by decide)
  have hplat := plateau_breaks_all_cardOps (f := plateauTable)
    (a := (0 : Fin 3)) (b := (1 : Fin 3)) (by decide) rfl
  exact ⟨hmono, hnot_strict, by decide, hplat.1, hplat.2.1, hplat.2.2.1,
    hplat.2.2.2.1, hplat.2.2.2.2.1, hplat.2.2.2.2.2⟩

end Clafer.Behavioral.FiniteSetIntersectionExamples
