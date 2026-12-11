module

public import Clafer.BendVerificationFinite
public import Clafer.Verification.Examples
public import Clafer.BendInheritedRealizationExamples
public import Mathlib.Tactic.FinCases

/-!
# Finite structural checker, diagnostics and representation witnesses for Bend

Independent Lean oracle mirroring `bend/Clafer/verification_finite/` for `#395`
(Milestone 4.1, `Clafer.Verification.Finite` & `Clafer.Verification.Representation`):
- reuses the exact finite fixtures of `Clafer.Verification.Examples` (including
  `treeOverlapCand` and `distinctTreesCand` decoded from `separateTrees` /
  `treeOverlap` / `distinctTrees`) so fixture drift is impossible,
- proves kernel-checked witnesses for `bag_satisfies`, `set_not_satisfies`,
  `nested_satisfies`, `nested_reachable`, `unused_chain_satisfies`,
  `overlapping_failedPredicates_eq`, `collapse_mutant_killed`,
  `upper_bound_mutant_killed`, `supported_checker_compat_witness`, and
  `finite_model_representable_witness`, and
- exports the exact 29-element executable observation vector `observations`
  verified by kernel reduction (`observations_exact : ... := rfl`) and proved
  equal to the canonical `Verification.check` vector via `bendCheck_eq_check`.
-/

@[expose] public section

namespace Clafer.BendVerificationFiniteExamples

open DPGraph DPGraph.Predicates
open Clafer.MCS Clafer.Compile Clafer.Semantics Clafer.Verification
open Clafer.Verification.Examples
open Clafer.BendVerificationFinite

/-! ## 1. Decoded separate-tree candidates and guarded-fragment candidate -/

-- [impl->req~clafer-checker-witnesses~1]
/-- Canonical finite `Candidate 5` decoded from `treeOverlap` against `separateTrees`. -/
def treeOverlapCand : Candidate 5 :=
  treeOverlap.decode separateTrees (by decide)

/-- Canonical finite `Candidate 5` decoded from `distinctTrees` against `separateTrees`. -/
def distinctTreesCand : Candidate 5 :=
  distinctTrees.decode separateTrees (by decide)

/-- Finite candidate for the 3-declaration guarded-fragment AST
(`BendInheritedRealizationExamples.guardedAst`), realizing `guardedConfig`. -/
def guardedCand : BendCandidate 3 2 where
  root := 0
  head d x := (d == 0 && x == 0) || (d != 0 && x == 1)
  contains d p x := d == 1 && p == 0 && x == 1
  deref _ _ _ := false

theorem guardedCand_realize :
    realize guardedCand.toCandidate = BendInheritedRealizationExamples.guardedConfig := by
  unfold realize guardedCand BendCandidate.toCandidate BendInheritedRealizationExamples.guardedConfig
  congr 1
  · funext d
    ext x
    fin_cases d <;> fin_cases x <;>
      simp [BendInheritedRealizationExamples.g0, BendInheritedRealizationExamples.g1]
  · funext d p x
    apply propext
    fin_cases d <;> fin_cases p <;> fin_cases x <;>
      simp [BendInheritedRealizationExamples.g0, BendInheritedRealizationExamples.g1]
  · funext d x t
    simp

/-! ## 2. Kernel-checked whole-model, diagnostic, mutant, compatibility and representation witnesses -/

-- [proof->req~clafer-checker-witnesses~1]
/-- Bag reference fixture satisfies independent `StructuralSatisfies` via `bendCheck_correct`. -/
theorem bag_satisfies :
    StructuralSatisfies (refs false) (realize (BendCandidate.ofCandidate bag).toCandidate) :=
  (bendCheck_correct (refs false) (.ofCandidate bag) refs_valid refs_supported).mp (by decide)

/-- Set reference semantics rejects duplicate `(parent, target)` occurrences. -/
theorem set_not_satisfies :
    ¬ StructuralSatisfies (refs true) (realize (BendCandidate.ofCandidate bag).toCandidate) := by
  intro h
  have hchk : bendCheck (refs true) (.ofCandidate bag) = true :=
    (bendCheck_eq_true_iff _ _).mpr ((bendChecks_iff _ _).mpr h)
  have hfalse : bendCheck (refs true) (.ofCandidate bag) = false := by decide
  rw [hfalse] at hchk
  cases hchk

/-- Nested inheritance fixture satisfies independent `StructuralSatisfies` via `bendCheck_correct`. -/
theorem nested_satisfies :
    StructuralSatisfies inheritance (realize (BendCandidate.ofCandidate nested).toCandidate) :=
  (bendCheck_correct inheritance (.ofCandidate nested) inheritance_valid inheritance_supported).mp
    (by decide)

/-- Every object in `nested` is containment-reachable from the root. -/
theorem nested_reachable (x : Fin nested.size) :
    (realize (BendCandidate.ofCandidate nested).toCandidate).Reaches x :=
  structural_reaches inheritance_valid inheritance_supported nested_satisfies x

/-- Admitted unused abstract inheritance chain satisfies `StructuralSatisfies` with root only. -/
theorem unused_chain_satisfies :
    StructuralSatisfies unusedChain (realize (BendCandidate.ofCandidate onlyRoot).toCandidate) :=
  (bendCheck_correct unusedChain (.ofCandidate onlyRoot) unused_chain_valid unused_chain_supported).mp
    (by decide)

/-- Unrelated-class overlap fails solely the `#87` declaration-disjointness predicate. -/
theorem overlapping_failedPredicates_eq :
    bendFailedPredicates (refs false ⟨2, .finite 2⟩ ⟨2, .finite 2⟩) (.ofCandidate overlapping) =
      [.declarationDisjoint] := by decide

-- [utest->req~clafer-finite-checker~1]
/-- Duplicate-target collapse mutant is killed by `bag` under `optional` bounds. -/
theorem collapse_mutant_killed :
    bendCheck (refs false optional) (.ofCandidate bag) = false ∧
    bendCheckCollapsed (refs false optional) (.ofCandidate bag) = true := by decide

/-- Omitted upper-bound mutant is killed by `bag` under `optional` bounds. -/
theorem upper_bound_mutant_killed :
    bendCheck (refs false optional) (.ofCandidate bag) = false ∧
    bendCheckUpperBoundMutant (refs false optional) (.ofCandidate bag) = true := by decide

-- [proof->req~clafer-checker-witnesses~1]
/-- Guarded-fragment compatibility witness tying `bendCheck` on the erased AST core
to `Realization.Satisfies` on `Realization.Core.ofInput` via `bendSupportedCheckerCompatibility`. -/
theorem supported_checker_compat_witness :
    bendCheck (EffectiveCore.erase BendInheritedRealizationExamples.guardedInput) guardedCand = true ∧
    Realization.Satisfies
      (Realization.Core.ofInput BendInheritedRealizationExamples.guardedInput)
      (realize guardedCand.toCandidate) := by
  have hsat : Realization.Satisfies
      (Realization.Core.ofInput BendInheritedRealizationExamples.guardedInput)
      (realize guardedCand.toCandidate) := by
    rw [guardedCand_realize]
    exact BendInheritedRealizationExamples.guardedConfig_satisfies
  exact ⟨(bendSupportedCheckerCompatibility
    BendInheritedRealizationExamples.guardedInput
    BendInheritedRealizationExamples.guardedCore_selected
    BendInheritedRealizationExamples.guardedCore_supported
    guardedCand).mpr hsat, hsat⟩

-- [proof->req~clafer-checker-witnesses~1]
/-- Finite-model representability witness on the 4-object bag-reference model
`(refs false, realize bag)`, instantiating `bendFiniteModelRepresentable_ofFintype`. -/
theorem finite_model_representable_witness :
    ∃ size : Nat, ∃ c : BendCandidate 3 size, ∃ e : Fin 4 ≃ Fin size,
      realize c.toCandidate =
        (SpanModel.normalize (refs false)
          ((realize bag).interpret (refs false)) bag.root).rename e ∧
      bendCheck (refs false) c = true := by
  have hsplit :=
    ((realize bag).structural_model_iff (refs false) refs_valid refs_supported).mp bag_satisfies
  obtain ⟨htyped, hglob, hmodel⟩ := hsplit
  have hnorm :
      SpanModel.normalize (refs false) ((realize bag).interpret (refs false)) bag.root =
        realize bag :=
    normalize_interpret_eq (refs false) (realize bag) htyped
  have hglob' :
      (SpanModel.normalize (refs false)
        ((realize bag).interpret (refs false)) bag.root).GlobalConditions (refs false) := by
    rw [hnorm]
    exact hglob
  exact bendFiniteModelRepresentable_ofFintype (refs false)
    ((realize bag).interpret (refs false)) bag.root refs_valid refs_supported hmodel hglob'

/-- Constructive `BendDecidableConfig` witness on the same 4-object bag-reference model. -/
theorem finite_model_representable_constructive_witness :
    ∃ c : BendCandidate 3 4, ∃ e : Fin 4 ≃ Fin 4,
      realize c.toCandidate =
        (SpanModel.normalize (refs false)
          ((realize bag).interpret (refs false)) bag.root).rename e ∧
      bendCheck (refs false) c = true := by
  have hsplit :=
    ((realize bag).structural_model_iff (refs false) refs_valid refs_supported).mp bag_satisfies
  obtain ⟨htyped, hglob, hmodel⟩ := hsplit
  have hnorm :
      SpanModel.normalize (refs false) ((realize bag).interpret (refs false)) bag.root =
        realize bag :=
    normalize_interpret_eq (refs false) (realize bag) htyped
  have hglob' :
      (SpanModel.normalize (refs false)
        ((realize bag).interpret (refs false)) bag.root).GlobalConditions (refs false) := by
    rw [hnorm]
    exact hglob
  let cfg : BendDecidableConfig
      (SpanModel.normalize (refs false) ((realize bag).interpret (refs false)) bag.root) :=
    { size := 4
      equiv := Equiv.refl (Fin 4)
      headBool := bag.head
      containsBool := bag.contains
      derefBool := bag.deref
      head_iff := fun d x => by rw [hnorm]; rfl
      contains_iff := fun d p x => by rw [hnorm]; rfl
      deref_iff := fun d x t => by rw [hnorm]; rfl }
  exact bendFiniteModelRepresentable (refs false)
    ((realize bag).interpret (refs false)) bag.root refs_valid refs_supported hmodel hglob' cfg

/-! ## 3. Executable 29-Element Comparison Oracle (`Comparison.bend`) -/

def b2n (b : Bool) : Nat := if b then 1 else 0

-- [utest->req~clafer-checker-witnesses~1]
-- [utest->req~clafer-finite-checker~1]
/-- Exact 29-element finite-checker observation vector aligned with
`bend/Clafer/verification_finite/`. -/
def observations : List Nat :=
  [ b2n (bendCheck (refs true ⟨2, .finite 3⟩ unrestricted) (.ofCandidate bag)),
    b2n (bendCheck (refs false unrestricted unrestricted) (.ofCandidate bag)),
    b2n (bendCheck (refs false unrestricted ⟨3, .finite 3⟩) (.ofCandidate bag)),
    b2n (bendCheck (refs false unrestricted ⟨2, .finite 2⟩) (.ofCandidate bag)),
    b2n (bendCheck (refs false ⟨0, .finite 0⟩ unrestricted) (.ofCandidate bag)),
    b2n (bendCheck (refs false ⟨3, .unbounded⟩ unrestricted) (.ofCandidate bag)),
    b2n (bendCheck (refs false ⟨2, .finite 3⟩ unrestricted) (.ofCandidate missingTarget)),
    b2n (bendCheck (refs false ⟨2, .finite 3⟩ unrestricted) (.ofCandidate collapsed)),
    b2n (bendCheck (refs true ⟨0, .finite 1⟩ unrestricted) (.ofCandidate collapsed)),
    b2n (bendCheck (refs false ⟨0, .finite 0⟩ unrestricted) (.ofCandidate noOccurrences)),
    b2n (bendCheck (refs true ⟨0, .finite 1⟩ unrestricted) (.ofCandidate noOccurrences)),
    b2n (bendCheck (refs false ⟨2, .finite 2⟩ ⟨2, .finite 2⟩) (.ofCandidate overlapping)),
    (bendFailedPredicates (refs false ⟨2, .finite 2⟩ ⟨2, .finite 2⟩) (.ofCandidate overlapping)).length,
    b2n (bendCheck inheritance (.ofCandidate nested)),
    b2n (bendCheck inheritance (.ofCandidate siblingOverlap)),
    b2n (bendCheck inheritance (.ofCandidate nestedOverlap)),
    b2n (bendCheck inheritance (.ofCandidate uncovered)),
    b2n (bendCheck inheritance (.ofCandidate emptyClasses)),
    b2n (bendCheck inheritance (.ofCandidate missingChild)),
    b2n (bendCheck relaxedGroup (.ofCandidate missingChild)),
    b2n (bendCheck separateTrees (.ofCandidate treeOverlapCand)),
    b2n (bendCheck separateTrees (.ofCandidate distinctTreesCand)),
    b2n (bendCheck cyclic (.ofCandidate cycle)),
    b2n (bendCheck twoParents (.ofCandidate sharedTarget)),
    b2n (bendCheck twoParents (.ofCandidate multipleParents)),
    b2n (bendCheck twoParents (.ofCandidate multipleTargets)),
    b2n (bendCheck unusedChain (.ofCandidate onlyRoot)),
    b2n (bendCheck (refs false ⟨2, .finite 3⟩ unrestricted) (.ofCandidate bag)),
    b2n (bendCheck (refs false ⟨0, .finite 1⟩ unrestricted) (.ofCandidate bag)) ]

/-- Canonical `Verification.check` evaluation of the same 29-element vector. -/
def canonicalObservations : List Nat :=
  [ b2n (check (refs true ⟨2, .finite 3⟩ unrestricted) bag),
    b2n (check (refs false unrestricted unrestricted) bag),
    b2n (check (refs false unrestricted ⟨3, .finite 3⟩) bag),
    b2n (check (refs false unrestricted ⟨2, .finite 2⟩) bag),
    b2n (check (refs false ⟨0, .finite 0⟩ unrestricted) bag),
    b2n (check (refs false ⟨3, .unbounded⟩ unrestricted) bag),
    b2n (check (refs false ⟨2, .finite 3⟩ unrestricted) missingTarget),
    b2n (check (refs false ⟨2, .finite 3⟩ unrestricted) collapsed),
    b2n (check (refs true ⟨0, .finite 1⟩ unrestricted) collapsed),
    b2n (check (refs false ⟨0, .finite 0⟩ unrestricted) noOccurrences),
    b2n (check (refs true ⟨0, .finite 1⟩ unrestricted) noOccurrences),
    b2n (check (refs false ⟨2, .finite 2⟩ ⟨2, .finite 2⟩) overlapping),
    (bendFailedPredicates (refs false ⟨2, .finite 2⟩ ⟨2, .finite 2⟩) (.ofCandidate overlapping)).length,
    b2n (check inheritance nested),
    b2n (check inheritance siblingOverlap),
    b2n (check inheritance nestedOverlap),
    b2n (check inheritance uncovered),
    b2n (check inheritance emptyClasses),
    b2n (check inheritance missingChild),
    b2n (check relaxedGroup missingChild),
    b2n (check separateTrees treeOverlapCand),
    b2n (check separateTrees distinctTreesCand),
    b2n (check cyclic cycle),
    b2n (check twoParents sharedTarget),
    b2n (check twoParents multipleParents),
    b2n (check twoParents multipleTargets),
    b2n (check unusedChain onlyRoot),
    b2n (check (refs false ⟨2, .finite 3⟩ unrestricted) bag),
    b2n (check (refs false ⟨0, .finite 1⟩ unrestricted) bag) ]

theorem observations_eq_canonical : observations = canonicalObservations := by
  unfold observations canonicalObservations
  simp only [bendCheck_eq_check, BendCandidate.toCandidate_ofCandidate]

-- [utest->req~clafer-checker-witnesses~1]
-- [utest->req~clafer-finite-checker~1]
theorem observations_exact :
    observations =
      [0, 1, 1, 0, 0, 0, 0, 0, 1, 1, 1, 0, 1, 1, 0, 0, 0, 1, 0, 1, 0, 1, 1, 1, 0, 0, 1, 1, 0] := rfl

end Clafer.BendVerificationFiniteExamples
