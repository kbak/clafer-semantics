module

public import Clafer.BendConstraintDenotation
public import Clafer.Constraints.DenotationExamples

/-!
# Independent constraint denotation witnesses for Bend

Independent Lean oracle mirroring `bend/Clafer/constraint_denotation/` for `#385`:
reuses `Clafer.Constraints.IntegerExamples`, `Clafer.Constraints.DenotationExamples`,
and `Clafer.BendConstraintDenotation` to prove all 16 pinned observations on
`IntegerExamples.model`:
1. Q3 intersection contains `display` (`1`),
2. Q3 intersection excludes `ecu` (`0`),
3. set difference contains `ecu` (`1`),
4. joined server navigation yields `ecu` (`1`),
5. signed arithmetic `(-3) - 4 = -7` (`1`),
6. version comparison greater `e = 2, d = 3` holds (`1`),
7. version comparison equal `e = 2, d = 2` holds (`1`),
8. version comparison lower `e = 3, d = 2` denotes `some ⟨False⟩` (`0`),
9. empty collection cardinality `0`, `no ∅` and `lone ∅` hold (`1`),
10. empty collection `some ∅` and `one ∅` denote `some ⟨False⟩` (`0`),
11. vacuous universal quantification over empty domain with undefined body holds (`1`),
12. undefined extraction strictly propagates through `<` and nonempty `all` (`0`),
13. cardinality of infinite integer extent `v_int` denotes `none` (`0`),
14. nested shadowing universal quantifier holds (`1`),
15. Q3 candidate mutation preserves typing `⊆ comp` and cardinality `1` for both `true` and `false` (`1`),
16. Q3 candidate intersection separates `true` (`display ∈ S`) from `false` (`display ∉ S`) (`1`).
-/

@[expose] public section

namespace Clafer.BendConstraintDenotationExamples

open Clafer.Constraints Clafer.Constraints.VersionNavigation
open Clafer.Constraints.IntegerExamples Clafer.Constraints.DenotationExamples
open Clafer.BendConstraintInteger Clafer.BendConstraintDenotation
open FormalCD.BendInteger FormalCD.BendIntegerOrder

/-! ## Shared Fixture Expressions on `IntegerExamples.model` -/

abbrev m23 : IntegerBinding VersionNavigation.support IntegerExamples.U :=
  (IntegerExamples.model 2 3).toIntegerBinding

abbrev envDisplay : Environment VersionNavigation.support IntegerExamples.U [] :=
  .closed IntegerExamples.display.val

def emptyInt {Γ : List (Clafer.Constraints.Local VersionNavigation.support)} :
    Clafer.Constraints.Expr VersionNavigation.support Γ (.collection (.objects 5)) :=
  .empty (.objects 5)

def undefLess {Γ : List (Clafer.Constraints.Local VersionNavigation.support)} :
    Clafer.Constraints.Expr VersionNavigation.support Γ .boolean :=
  .less (.integerOf rfl emptyInt) (.integer 0)

/-! ## 1. Q3 Intersection, Set Difference, and Joined Navigation (Witnesses 1–4) -/

-- [proof->req~clafer-constraint-semantic-laws~1]
theorem q3_intersection_has_display :
    ∃ S, (Clafer.Constraints.Expr.setOp .intersection DenotationExamples.comp
        DenotationExamples.self).denote m23 envDisplay = Option.some S ∧
      IntegerExamples.display.val ∈ S :=
  ⟨{IntegerExamples.atom 1}, DenotationExamples.intersection_common, rfl⟩

-- [proof->req~clafer-constraint-semantic-laws~1]
theorem q3_intersection_excludes_ecu :
    ¬ (∃ S, (Clafer.Constraints.Expr.setOp .intersection DenotationExamples.comp
        DenotationExamples.self).denote m23 envDisplay = Option.some S ∧
      IntegerExamples.ecu.val ∈ S) := by
  rintro ⟨S, hS, hecu⟩
  have hEq : S = {IntegerExamples.atom 1} :=
    Option.some.inj (hS.symm.trans DenotationExamples.intersection_common)
  subst hEq
  have h01 : IntegerExamples.atom 0 = IntegerExamples.atom 1 :=
    Set.mem_singleton_iff.mp hecu
  simp [IntegerExamples.atom] at h01

-- [proof->req~clafer-constraint-semantic-laws~1]
theorem difference_has_ecu :
    ∃ S, (Clafer.Constraints.Expr.setOp .difference DenotationExamples.comp
        DenotationExamples.self).denote m23 envDisplay = Option.some S ∧
      IntegerExamples.ecu.val ∈ S :=
  ⟨{IntegerExamples.atom 0}, DenotationExamples.difference_other, rfl⟩

-- [proof->req~clafer-constraint-denotation~1]
theorem joined_navigation_server_is_ecu :
    ∃ S, DenotationExamples.joinedServer.denote m23 envDisplay = Option.some S ∧
      IntegerExamples.ecu.val ∈ S :=
  ⟨{IntegerExamples.ecu.val}, DenotationExamples.joined_server, rfl⟩

/-! ## 2. Signed Arithmetic & Version Navigation Comparison (Witnesses 5–8) -/

-- [proof->req~clafer-constraint-denotation~1]
theorem signed_arithmetic_negative :
    (Clafer.Constraints.Expr.arithmetic .subtract (.integer (-3)) (.integer 4) :
      Clafer.Constraints.Expr VersionNavigation.support [] .integer).denote m23 envDisplay =
      Option.some ⟨-7⟩ :=
  DenotationExamples.arithmetic_negative

-- [proof->req~clafer-constraint-denotation~1]
theorem bend_signed_arithmetic_negative :
    BendArith.bendSub (fromInt (-3)) (fromInt 4) = fromInt (-7) ∧
    Nonempty (BendDenotes (BendVersionModel.ofOrdinary (IntegerExamples.model 2 3)).toBendIntegerBinding
      (.closed IntegerExamples.display.val)
      (BendConstraintTyping.Expr.arithmetic .subtract
        (.integer (fromInt (-3))) (.integer (fromInt 4)))
      (.integer (some (-7)))) := by
  refine ⟨rfl, ?_⟩
  exact ⟨BendDenotes.arithmetic_some .subtract
    (BendDenotes.integer (fromInt (-3)))
    (BendDenotes.integer (fromInt 4))⟩

-- [proof->req~clafer-constraint-semantic-laws~1]
theorem version_greater_holds :
    VersionNavigation.comparison.Holds
      (IntegerExamples.model 2 3).toIntegerBinding (.closed IntegerExamples.display.val) :=
  DenotationExamples.greater_version

-- [proof->req~clafer-constraint-semantic-laws~1]
theorem version_equal_holds :
    VersionNavigation.comparison.Holds
      (IntegerExamples.model 2 2).toIntegerBinding (.closed IntegerExamples.display.val) :=
  DenotationExamples.equal_version

-- [proof->req~clafer-constraint-semantic-laws~1]
theorem version_lower_false :
    VersionNavigation.comparison.denote
      (IntegerExamples.model 3 2).toIntegerBinding (.closed IntegerExamples.display.val) =
      Option.some ⟨False⟩ := by
  have h := Clafer.Constraints.VersionNavigation.comparison_agrees
    (IntegerExamples.model 3 2) IntegerExamples.display 2 3
    (IntegerExamples.display_objects 3 2) (IntegerExamples.server_version_objects 3 2)
  simpa using h

-- [proof->req~clafer-constraint-denotation~1]
/-- Bend-side Appendix 6 version comparison correspondence on any `(e, d)` instance
of `IntegerExamples.model`. -/
theorem bend_version_comparison_exact (e d : Int) :
    Nonempty (BendDenotes
      (BendVersionModel.ofOrdinary (IntegerExamples.model e d)).toBendIntegerBinding
      (.closed IntegerExamples.display.val)
      Fragment.comparison
      (.boolean (some (FormalCD.BendIntegerOrder.compare (fromInt e) (fromInt d))))) := by
  rw [Clafer.BendConstraintDenotation.VersionNavigation.comparison_denote_ofOrdinary]
  have hag := Clafer.Constraints.VersionNavigation.comparison_agrees
    (IntegerExamples.model e d) IntegerExamples.display d e
    (IntegerExamples.display_objects e d) (IntegerExamples.server_version_objects e d)
  rw [hag, decodeBool_some]
  congr 2
  exact propext (FormalCD.BendIntegerOrder.all_integer_comparisons e d).symm

/-! ## 3. Empty Collections, Strict Undefined Propagation, Infinite Cardinality, and Shadowing (Witnesses 9–14) -/

-- [proof->req~clafer-constraint-denotation~1]
theorem empty_cardinality_and_no_lone :
    (Clafer.Constraints.Expr.cardinality (.empty (.objects 2)) :
      Clafer.Constraints.Expr VersionNavigation.support [] _).denote m23 envDisplay =
      Option.some ⟨0⟩ ∧
    (Clafer.Constraints.Expr.no (.empty (.objects 2)) :
      Clafer.Constraints.Expr VersionNavigation.support [] _).Holds m23 envDisplay ∧
    (Clafer.Constraints.Expr.lone (.empty (.objects 2)) :
      Clafer.Constraints.Expr VersionNavigation.support [] _).Holds m23 envDisplay :=
  ⟨Clafer.Constraints.cardinality_empty m23 envDisplay (.objects 2),
   Clafer.Constraints.no_empty m23 envDisplay (.objects 2),
   Clafer.Constraints.lone_empty m23 envDisplay (.objects 2)⟩

-- [proof->req~clafer-constraint-denotation~1]
theorem empty_some_one_false :
    (Clafer.Constraints.Expr.some (.empty (.objects 2)) :
      Clafer.Constraints.Expr VersionNavigation.support [] _).denote m23 envDisplay =
      Option.some ⟨False⟩ ∧
    (Clafer.Constraints.Expr.one (.empty (.objects 2)) :
      Clafer.Constraints.Expr VersionNavigation.support [] _).denote m23 envDisplay =
      Option.some ⟨False⟩ :=
  ⟨Clafer.Constraints.some_empty m23 envDisplay (.objects 2),
   Clafer.Constraints.one_empty m23 envDisplay (.objects 2)⟩

-- [proof->req~clafer-constraint-semantic-laws~1]
theorem all_empty_vacuous_holds :
    (Clafer.Constraints.Expr.all DenotationExamples.outer (by simp)
      (.empty (.objects 2)) undefLess).Holds m23 envDisplay :=
  Clafer.Constraints.all_empty m23 envDisplay DenotationExamples.outer (by simp) undefLess

private theorem undefLess_none {Γ : List (Clafer.Constraints.Local VersionNavigation.support)}
    (ρ : Environment VersionNavigation.support IntegerExamples.U Γ) :
    undefLess.denote m23 ρ = none := by
  simp [undefLess, emptyInt, Clafer.Constraints.Expr.denote, lift₂]

-- [proof->req~clafer-constraint-semantic-laws~1]
theorem undefined_strict_propagates :
    (undefLess : Clafer.Constraints.Expr VersionNavigation.support [] _).denote m23 envDisplay = none ∧
    (Clafer.Constraints.Expr.all DenotationExamples.outer (by simp)
      DenotationExamples.comp undefLess).denote m23 envDisplay = none := by
  refine ⟨undefLess_none envDisplay, ?_⟩
  change universal (IntegerExamples.objects 2)
    (fun x => undefLess.denote m23 (envDisplay.push DenotationExamples.outer x)) = none
  exact universal_undefined _ _ (IntegerExamples.atom 0) (by simp [IntegerExamples.objects])
    (undefLess_none _)

-- [proof->req~clafer-constraint-denotation~1]
theorem infinite_extent_card_none :
    (Clafer.Constraints.Expr.cardinality (.extent 5) :
      Clafer.Constraints.Expr VersionNavigation.support [] _).denote m23 envDisplay = none := by
  have hinf : (IntegerExamples.objects 5).Infinite :=
    Set.infinite_range_of_injective Sum.inr_injective
  change finiteCard (IntegerExamples.objects 5) = none
  exact finiteCard_infinite _ hinf

-- [proof->req~clafer-constraint-environments~1]
theorem nested_shadowing_holds :
    (Clafer.Constraints.Expr.all DenotationExamples.outer (by simp) DenotationExamples.comp
      (.all DenotationExamples.inner (by simp [DenotationExamples.outer, DenotationExamples.inner])
        (.var .here) (.equal (.var .here) (.var (.there .here))))).Holds m23 envDisplay :=
  DenotationExamples.nested_shadowing

/-! ## 4. Single-Site Q3 Intersection Candidate Mutation (Witnesses 15–16) -/

-- [impl->req~clafer-constraint-semantic-laws~1]
/-- Parametric Q3 candidate expression: `true` uses accepted Q3 ordinary
intersection (`comp ∩ widen(this)`); `false` mutates it to set difference
(`comp \ widen(this)`), matching the SoSyM Figure 28 typo. -/
def candidateExpr (keep : Bool) :
    Clafer.Constraints.Expr VersionNavigation.support [] (.collection (.objects 2)) :=
  if keep then
    .setOp .intersection DenotationExamples.comp DenotationExamples.self
  else
    .setOp .difference DenotationExamples.comp DenotationExamples.self

-- [impl->req~clafer-constraint-semantic-laws~1]
def candidateSet (keep : Bool) : Set IntegerExamples.U :=
  if keep then
    collectionOp .intersection (IntegerExamples.objects 2) {IntegerExamples.display.val}
  else
    collectionOp .difference (IntegerExamples.objects 2) {IntegerExamples.display.val}

-- [proof->req~clafer-constraint-semantic-laws~1]
theorem candidateExpr_denotes (keep : Bool) :
    (candidateExpr keep).denote m23 envDisplay = Option.some (candidateSet keep) := by
  cases keep <;> rfl

private theorem candidateSet_true_eq : candidateSet true = {IntegerExamples.atom 1} := by
  have h := DenotationExamples.intersection_common
  have hd := candidateExpr_denotes true
  exact Option.some.inj (hd.symm.trans h)

private theorem candidateSet_false_eq : candidateSet false = {IntegerExamples.atom 0} := by
  have h := DenotationExamples.difference_other
  have hd := candidateExpr_denotes false
  exact Option.some.inj (hd.symm.trans h)

-- [proof->req~clafer-constraint-semantic-laws~1]
/-- Both accepted Q3 (`true`) and the Figure 28 difference mutation (`false`)
are well-typed subsets of `comp` with cardinality `1`. -/
theorem candidate_typed_and_card_one :
    (Collection.Typed m23 (.objects 2) (candidateSet true) ∧
      (candidateSet true).Finite ∧ (candidateSet true).ncard = 1) ∧
    (Collection.Typed m23 (.objects 2) (candidateSet false) ∧
      (candidateSet false).Finite ∧ (candidateSet false).ncard = 1) := by
  constructor
  · rw [candidateSet_true_eq]
    refine ⟨?_, Set.finite_singleton _, Set.ncard_singleton _⟩
    intro x hx
    cases Set.mem_singleton_iff.mp hx
    exact Or.inr rfl
  · rw [candidateSet_false_eq]
    refine ⟨?_, Set.finite_singleton _, Set.ncard_singleton _⟩
    intro x hx
    cases Set.mem_singleton_iff.mp hx
    exact Or.inl rfl

-- [proof->req~clafer-constraint-semantic-laws~1]
/-- Exact Q3 separation: `display ∈ candidateSet true`, while
`display ∉ candidateSet false`. -/
theorem candidate_q3_intersection_exact :
    IntegerExamples.display.val ∈ candidateSet true ∧
    IntegerExamples.display.val ∉ candidateSet false := by
  rw [candidateSet_true_eq, candidateSet_false_eq]
  refine ⟨rfl, ?_⟩
  intro hmem
  have h10 : IntegerExamples.atom 1 = IntegerExamples.atom 0 :=
    Set.mem_singleton_iff.mp hmem
  simp [IntegerExamples.atom] at h10

/-! ## 5. Executable 16-Element Observation Vector (`Comparison.bend`) -/

def accept {P : Prop} (_ : P) : Nat := 1
def reject {P : Prop} (_ : ¬ P) : Nat := 0
def observeFalse {P : Prop} (_ : P) : Nat := 0
def observeNone {P : Prop} (_ : P) : Nat := 0

-- [itest->req~clafer-integer-extraction~1]
def observations : List Nat :=
  [accept q3_intersection_has_display,
   reject q3_intersection_excludes_ecu,
   accept difference_has_ecu,
   accept joined_navigation_server_is_ecu,
   accept signed_arithmetic_negative,
   accept version_greater_holds,
   accept version_equal_holds,
   observeFalse version_lower_false,
   accept empty_cardinality_and_no_lone,
   observeFalse empty_some_one_false,
   accept all_empty_vacuous_holds,
   observeNone undefined_strict_propagates,
   observeNone infinite_extent_card_none,
   accept nested_shadowing_holds,
   accept candidate_typed_and_card_one,
   accept candidate_q3_intersection_exact]

-- [proof->req~clafer-integer-extraction~1]
theorem observations_exact :
    observations = [1, 0, 1, 1, 1, 1, 1, 0, 1, 0, 1, 0, 0, 1, 1, 1] := rfl

end Clafer.BendConstraintDenotationExamples
