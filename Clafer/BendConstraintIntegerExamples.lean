module

public import Clafer.BendConstraintInteger
public import Clafer.Constraints.IntegerExamples

/-!
# Integer extraction and Appendix 6 version-navigation witnesses

Independent Lean oracle mirroring `bend/Clafer/constraint_integer/` for `#383`:
reuses the Appendix 6 resolved AST fragment, 6-class / 6-map support, accepted
Q7 `display.version >= server.version` comparison (`not (display.version < server.version)`),
and unbounded `Sum (Fin 5) Int` model family from `Clafer.Constraints.IntegerExamples`,
bridged to `Clafer.BendConstraintInteger`.

Proves all 16 pinned observations:
1. Appendix 6 fragment well-formedness, 1..1 default multiplicities, support
   resolution, and constraint input validity (`1`),
2. greater version navigation `e = 2, d = 3` (`1`),
3. equal version navigation `e = 2, d = 2` (`1`),
4. lower version navigation `e = 3, d = 2` (`0`),
5. unbounded negative version navigation `e = -5, d = -5` reusing
   `IntegerExamples.negative_unbounded` (`1`),
6. empty display extraction returns `none` (`0`),
7. empty navigation extraction returns `none` (`0`),
8. multiple-value display extraction `{encode 1, encode 2}` returns `none` (`0`),
9. wrong-domain display extraction `{inl 0}` returns `none` (`0`),
10. empty server comparison returns `none` (`0`),
11. multiple-value server comparison `{encode 1, encode 2}` returns `none` (`0`),
12. wrong-domain server comparison `{inl 0}` returns `none` (`0`),
13. forged primitive integer annotation rejected (`0`),
14. single-site Q7 direction mutation preserves constraint input validity (`1`),
15. single-site Q7 direction mutation agrees on equal versions `2, 2` (`1`),
16. single-site Q7 direction mutation is separated on asymmetric versions `3, 2` (`1`).
-/

@[expose] public section

namespace Clafer.BendConstraintIntegerExamples

open Clafer.Constraints Clafer.Constraints.VersionNavigation
open Clafer.Constraints.IntegerExamples
open Clafer.BendConstraintInteger
open FormalCD.BendInteger FormalCD.BendIntegerOrder

/-! ## 1. Fragment Well-Formedness, Defaults, Support Resolution & Input (Witness 1) -/

-- [proof->req~clafer-version-navigation~1]
/-- Canonical Appendix 6 fragment well-formedness, defaulted 1..1 multiplicities,
support resolution, and typed constraint input validity. -/
theorem fragment_well_formed_and_resolved :
    VersionNavigation.fragment.WellFormed ∧
    (VersionNavigation.versionDecl.multiplicity.effective = Clafer.one ∧
     VersionNavigation.serverDecl.multiplicity.effective = Clafer.one) ∧
    VersionNavigation.support.Resolved VersionNavigation.fragment ∧
    VersionNavigation.constraint.Input VersionNavigation.fragment VersionNavigation.boundary :=
  ⟨VersionNavigation.fragment_wellFormed,
   VersionNavigation.default_multiplicities,
   VersionNavigation.support_resolved,
   VersionNavigation.constraint_input⟩

-- [proof->req~clafer-version-navigation~1]
/-- Matching Bend-side Appendix 6 fragment well-formedness, defaulted 1..1
multiplicities, support resolution, and typed constraint input validity. -/
theorem bend_fragment_well_formed_and_resolved :
    Nonempty (BendInputValidity.WellFormed Fragment.fragment.decode) ∧
    (Fragment.versionDecl.multiplicity.effective = Clafer.one ∧
     Fragment.serverDecl.multiplicity.effective = Clafer.one) ∧
    Nonempty (BendConstraintSupport.Resolved Fragment.fragment Fragment.support) ∧
    Nonempty (Fragment.constraint.Input Fragment.fragment Fragment.boundary) :=
  ⟨Fragment.fragment_wellFormed,
   Fragment.default_multiplicities,
   Fragment.support_resolved,
   Fragment.constraint_input⟩

/-! ## 2. Concrete Version Comparison Witnesses (Witnesses 2–5) -/

-- [proof->req~clafer-version-navigation~1]
theorem greater_true :
    compareVersions integers ((model 2 3).versionObjects {display.val})
      ((model 2 3).versionObjects ((model 2 3).serverObjects display)) = some true :=
  IntegerExamples.greater

-- [proof->req~clafer-version-navigation~1]
theorem equal_true :
    compareVersions integers ((model 2 2).versionObjects {display.val})
      ((model 2 2).versionObjects ((model 2 2).serverObjects display)) = some true :=
  IntegerExamples.equal

-- [proof->req~clafer-version-navigation~1]
theorem lower_false :
    compareVersions integers ((model 3 2).versionObjects {display.val})
      ((model 3 2).versionObjects ((model 3 2).serverObjects display)) = some false :=
  IntegerExamples.lower

-- [proof->req~clafer-version-navigation~1]
/-- Unbounded negative integer comparison `e = -5, d = -5`, explicitly reusing
`IntegerExamples.negative_unbounded`. -/
theorem negative_unbounded_true :
    compareVersions integers ((model (-5) (-5)).versionObjects {display.val})
      ((model (-5) (-5)).versionObjects ((model (-5) (-5)).serverObjects display)) = some true := by
  have h5 : (-4 : Int) - 1 = -5 := by decide
  have hneg : integers.extract {integers.encode (-5)} = some (-5) :=
    h5 ▸ IntegerExamples.negative_unbounded (-4)
  rw [IntegerExamples.display_objects, IntegerExamples.server_version_objects]
  simp [compareVersions, hneg]

/-- Every concrete `IntegerExamples.model e d` induces a `BendVersionModel`
whose relational `CompareVersionsValid` agrees with `compareVersions`. -/
noncomputable def bendModel (e d : Int) : BendVersionModel.{0,0} IntegerExamples.U :=
  BendVersionModel.ofOrdinary (model e d)

-- [proof->req~clafer-version-navigation~1]
theorem bend_comparison_valid (e d : Int) :
    Nonempty (CompareVersionsValid (Code.fromOrdinary integers)
      ((model e d).versionObjects {display.val})
      ((model e d).versionObjects ((model e d).serverObjects display))
      (some (decide (e ≤ d)))) := by
  rw [compareVersionsValid_exact _ (Code.fromOrdinary_valid integers),
    Code.ordinary_roundtrip integers]
  exact IntegerExamples.comparison_value e d

/-! ## 3. Partial Extraction & Undefined Operand Boundaries (Witnesses 6–12) -/

-- [proof->req~clafer-integer-extraction~1]
theorem empty_display_none : integers.extract ∅ = none :=
  IntegerExamples.empty

-- [proof->req~clafer-integer-extraction~1]
theorem empty_navigation_none :
    integers.extract ((model 2 3).versionObjects ∅) = none :=
  IntegerExamples.empty_navigation 2 3

-- [proof->req~clafer-integer-extraction~1]
theorem multiple_display_none :
    integers.extract {integers.encode 1, integers.encode 2} = none :=
  integers.extract_multiple (Set.mem_insert _ _)
    (Set.mem_insert_of_mem _ (Set.mem_singleton _)) (by decide)

-- [proof->req~clafer-integer-extraction~1]
theorem wrong_domain_display_none :
    integers.extract {Sum.inl (0 : Fin 5)} = none :=
  IntegerExamples.wrong_domain

-- [proof->req~clafer-version-navigation~1]
theorem empty_server_none :
    compareVersions integers {integers.encode 3} ∅ = none :=
  IntegerExamples.empty_server

-- [proof->req~clafer-version-navigation~1]
theorem multiple_server_none :
    compareVersions integers {integers.encode 3} {integers.encode 1, integers.encode 2} = none := by
  simp [compareVersions, integers.extract_encoded, multiple_display_none]

-- [proof->req~clafer-version-navigation~1]
theorem wrong_domain_server_none :
    compareVersions integers {integers.encode 3} {Sum.inl (0 : Fin 5)} = none :=
  IntegerExamples.wrong_domain_server

/-! ## 4. Forged Primitive Rejection (Witness 13) -/

-- [proof->req~clafer-integer-extraction~1]
theorem forged_primitive_rejected :
    ¬ IntegerExamples.badSupport.Resolved VersionNavigation.fragment :=
  IntegerExamples.forged_primitive_rejected

/-! ## 5. Single-Site Q7 Direction Candidate Mutation (Witnesses 14–16) -/

-- [impl->req~clafer-version-navigation~1]
/-- Parametric Appendix 6 comparison: `true` retains the accepted Q7 direction
`display.version >= server.version`; `false` mutates it to the reversed
`server.version >= display.version`. -/
def candidateComparison (keep : Bool) :
    Clafer.Constraints.Expr VersionNavigation.support [] .boolean :=
  if keep then
    .not (.less VersionNavigation.displayVersion VersionNavigation.serverVersion)
  else
    .not (.less VersionNavigation.serverVersion VersionNavigation.displayVersion)

-- [impl->req~clafer-version-navigation~1]
def candidateConstraint (keep : Bool) : Clafer.Constraints.Constraint :=
  ⟨VersionNavigation.support, [], candidateComparison keep⟩

-- [impl->req~clafer-version-navigation~1]
/-- Parametric scalar comparison on `(d, e)` where `d` is display version and
`e` is server version: `true` evaluates `e ≤ d`, `false` evaluates `d ≤ e`. -/
def candidateCompare (keep : Bool) (d e : Int) : Bool :=
  if keep then decide (e ≤ d) else decide (d ≤ e)

-- [proof->req~clafer-version-navigation~1]
theorem candidateConstraint_original :
    candidateConstraint true = VersionNavigation.constraint := rfl

-- [proof->req~clafer-version-navigation~1]
/-- Both the original and reversed-direction constraints satisfy `.Input` over
the Appendix 6 fragment and boundary; typing alone does not pin Q7's direction. -/
theorem candidate_input_valid (keep : Bool) :
    (candidateConstraint keep).Input VersionNavigation.fragment VersionNavigation.boundary where
  ast := VersionNavigation.fragment_wellFormed
  resolved := VersionNavigation.support_resolved
  boundary_resolved := VersionNavigation.constraint_input.boundary_resolved
  boundary := VersionNavigation.constraint_input.boundary
  locals_match := rfl
  domains := ⟨.nil⟩

-- [proof->req~clafer-version-navigation~1]
/-- Equal versions `d = 2, e = 2` agree under both Q7 directions. -/
theorem candidate_equal_agrees (keep : Bool) :
    candidateCompare keep 2 2 = true := by
  cases keep <;> rfl

-- [proof->req~clafer-version-navigation~1]
/-- Asymmetric versions `d = 3, e = 2` separate accepted Q7 (`true`) from the
reversed-direction mutation (`false`). -/
theorem candidate_direction_exact :
    candidateCompare true 3 2 = true ∧ candidateCompare false 3 2 = false :=
  ⟨rfl, rfl⟩

-- [proof->req~clafer-version-navigation~1]
theorem candidateCompare_true_matches_navigation (d e : Int) :
    some (candidateCompare true d e) =
      compareVersions integers ((model e d).versionObjects {display.val})
        ((model e d).versionObjects ((model e d).serverObjects display)) :=
  (IntegerExamples.comparison_value e d).symm

-- [proof->req~clafer-version-navigation~1]
theorem candidateCompare_matches_bendOrder (keep : Bool) (d e : Int) :
    candidateCompare keep d e =
      if keep then !intLt (fromInt d) (fromInt e) else !intLt (fromInt e) (fromInt d) := by
  cases keep
  · simp only [candidateCompare, Bool.false_eq_true, ↓reduceIte, intLt_not_eq_le]
    cases h : FormalCD.BendIntegerOrder.compare (fromInt d) (fromInt e)
    · have hnot : ¬ (d ≤ e) := by
        intro hle
        have := (FormalCD.BendIntegerOrder.all_integer_comparisons d e).mpr hle
        rw [this] at h
        cases h
      simp [hnot]
    · have hle := (FormalCD.BendIntegerOrder.all_integer_comparisons d e).mp h
      simp [hle]
  · simp only [candidateCompare, ↓reduceIte, intLt_not_eq_le]
    cases h : FormalCD.BendIntegerOrder.compare (fromInt e) (fromInt d)
    · have hnot : ¬ (e ≤ d) := by
        intro hle
        have := (FormalCD.BendIntegerOrder.all_integer_comparisons e d).mpr hle
        rw [this] at h
        cases h
      simp [hnot]
    · have hle := (FormalCD.BendIntegerOrder.all_integer_comparisons e d).mp h
      simp [hle]

/-! ## 6. Executable 16-Element Observation Vector (`Comparison.bend`) -/

def accept {P : Prop} (_ : P) : Nat := 1
def reject {P : Prop} (_ : ¬ P) : Nat := 0
def observeFalse {P : Prop} (_ : P) : Nat := 0
def observeNone {P : Prop} (_ : P) : Nat := 0

-- [itest->req~clafer-integer-extraction~1]
def observations : List Nat :=
  [accept fragment_well_formed_and_resolved,
   accept greater_true,
   accept equal_true,
   observeFalse lower_false,
   accept negative_unbounded_true,
   observeNone empty_display_none,
   observeNone empty_navigation_none,
   observeNone multiple_display_none,
   observeNone wrong_domain_display_none,
   observeNone empty_server_none,
   observeNone multiple_server_none,
   observeNone wrong_domain_server_none,
   reject forged_primitive_rejected,
   accept (candidate_input_valid true),
   accept (candidate_equal_agrees true),
   accept candidate_direction_exact]

-- [proof->req~clafer-integer-extraction~1]
theorem observations_exact :
    observations = [1, 1, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1] := rfl

end Clafer.BendConstraintIntegerExamples
