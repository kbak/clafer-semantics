module
public import Clafer.BendCompileLocal

/-! Independent ordinary witnesses for SoSyM Figure 16/Table 4, §5.5 and §6.2.4.
Covers all six generated local declaration forms, effective versus unit map
multiplicities, bag-reference omission of target set-valuedness and literal keys,
non-identity key-leg permutation invariance, and rejection of a valid parallel-map
role mutation on SetFeature's key(2) binding. -/
@[expose] public section
namespace Clafer.BendCompileLocalExamples
open DPGraph DPGraph.BendMorphism FormalCD FormalCD.BendVocabulary
open BendShapeRoles BendMCSFamilies BendMCSFormulas BendCompileLocal

-- [impl->req~clafer-compile-formulas~1]
inductive Owner where
  | root
  | superItem
  | setFeature
  | bagFeature
  deriving DecidableEq

def defaultGroup : GroupMultiplicity := ⟨none, .bounds Clafer.unrestricted⟩
def twoToThree : Predicates.Range := ⟨2, .finite 3⟩
def zeroToTwo : Predicates.Range := ⟨0, .finite 2⟩

def row : Owner → Row Owner
  | .root =>
      ⟨none, .basic, none, .syntheticRoot, false, BendName.encode "root", Clafer.one, defaultGroup⟩
  | .superItem =>
      ⟨some .root, .set .root, none, .user, true, BendName.encode "c0_Super", Clafer.unrestricted, defaultGroup⟩
  | .setFeature =>
      ⟨some .root, .set .root, some .superItem, .user, false, BendName.encode "c0_Set", twoToThree, defaultGroup⟩
  | .bagFeature =>
      ⟨some .root, .bag .root, none, .user, false, BendName.encode "c0_Bag", zeroToTwo, defaultGroup⟩

-- [impl->req~clafer-compile-formulas~1]
def family : BendMCSFamilies.Code Owner where
  root := .root
  rows := row

def setParentMap : MapId family := .ordinary .setFeature ⟨.parent ()⟩
def setDerefMap : MapId family := .ordinary .setFeature ⟨.dereference ()⟩

def mapRoleIndex : MapId family → Nat
  | .ordinary _ ⟨.head _⟩ => 0
  | .ordinary _ ⟨.parent _⟩ => 1
  | .ordinary _ ⟨.target _ _⟩ => 2
  | .ordinary _ ⟨.dereference _⟩ => 3
  | .inclusion _ _ => 4

def rangeLower : Predicates.Symbol → Nat
  | .targetMultiplicity r => r.lower
  | _ => 0

def rangeUpper : Predicates.Symbol → Nat
  | .targetMultiplicity ⟨_, .finite hi⟩ => hi
  | _ => 0

-- [proof->req~clafer-compile-formulas~1]
theorem admitted : Nonempty (bank family).code.Admission :=
  admission_available family

-- [proof->req~clafer-compile-formulas~1]
theorem wellFormed : Nonempty (bank family).WellFormed :=
  wellFormed_available family

-- [proof->req~clafer-compile-formulas~1]
theorem ordinary_bank_wellFormed : (Compile.localFormulas family.decode).WellFormed :=
  Compile.localFormulas_wellFormed family.decode

def setValuedId : LocalId family := .setValued .setFeature ⟨.target () ()⟩ rfl
def multHeadId : LocalId family := .multiplicity .setFeature ⟨.head ()⟩
def multTargetId : LocalId family := .multiplicity .setFeature ⟨.target () ()⟩
def multParentId : LocalId family := .multiplicity .setFeature ⟨.parent ()⟩
def multDerefId : LocalId family := .multiplicity .setFeature ⟨.dereference ()⟩
def inclusionId : LocalId family := .inclusion .setFeature ⟨.head⟩
def inverseId : LocalId family := .inverse .setFeature rfl
def commutationId : LocalId family := .commutation .setFeature rfl rfl
def keyId : LocalId family := .literalKey .setFeature rfl rfl

def AllSixClassified : Prop :=
  BendCompileLocal.Origin family setValuedId (row .setFeature) rfl ∧
  BendCompileLocal.Origin family multTargetId (row .setFeature) rfl ∧
  BendCompileLocal.Origin family inclusionId (row .setFeature) rfl ∧
  BendCompileLocal.Origin family inverseId (row .setFeature) rfl ∧
  BendCompileLocal.Origin family commutationId (row .setFeature) rfl ∧
  BendCompileLocal.Origin family keyId (row .setFeature) rfl

-- [proof->req~clafer-compile-formulas~1]
theorem all_six_classified : AllSixClassified :=
  ⟨classify family setValuedId _ rfl,
   classify family multTargetId _ rfl,
   classify family inclusionId _ rfl,
   classify family inverseId _ rfl,
   classify family commutationId _ rfl,
   classify family keyId _ rfl⟩

-- [proof->req~clafer-compile-formulas~1]
theorem effective_vs_unit_bounds :
    rangeLower ((bank family).code.formula multHeadId).symbol = 2 ∧
    rangeUpper ((bank family).code.formula multTargetId).symbol = 3 ∧
    rangeUpper ((bank family).code.formula multParentId).symbol = 1 ∧
    rangeLower ((bank family).code.formula multDerefId).symbol = 1 :=
  ⟨rfl, rfl, rfl, rfl⟩

-- [proof->req~clafer-compile-formulas~1]
theorem bag_target_not_ordinary :
    ¬ (BendMCSFamilies.mode (f := family) (.ordinary .bagFeature ⟨.target () ()⟩) = .ordinary) := by
  decide

-- [proof->req~clafer-compile-formulas~1]
theorem bag_no_key : ¬ ((family.recipe .bagFeature).kind = .referenceSet) := by
  decide

-- [proof->req~clafer-compile-formulas~1]
theorem root_no_local : ¬ ∃ i : LocalId family, i.owner = .root := by
  rintro ⟨i, hi⟩
  exact LocalId.empty_owner_no_local .root rfl rfl rfl i hi

-- [proof->req~clafer-compile-formulas~1]
theorem parallel_maps_same_endpoints :
    (canonical family).source setParentMap = (canonical family).source setDerefMap ∧
    (canonical family).target setParentMap = (canonical family).target setDerefMap :=
  ⟨rfl, rfl⟩

-- [proof->req~clafer-compile-formulas~1]
theorem parallel_maps_distinct : setParentMap ≠ setDerefMap := by
  intro h
  cases h

def fanVertex : Option (BendPredicateSignature.Index 2) → Owner
  | none => .setFeature
  | some .zero => .root
  | some (.next .zero) => .root

def permutedEdge : BendPredicateSignature.Index 2 → MapId family
  | .zero => setDerefMap
  | .next .zero => setParentMap

def permutedKeyFormula : FormulaCode Predicates.Symbol BendPredicateSignature.arity (canonical family).graph :=
  ⟨.key 2, ⟨fanVertex, permutedEdge⟩⟩

-- [proof->req~clafer-compile-formulas~1]
theorem permutedKeyFormula_valid : permutedKeyFormula.Valid := by
  constructor <;> intro e
  all_goals
    cases e with
    | zero => rfl
    | next e =>
      cases e with
      | zero => rfl
      | next e => cases e

def firstKeyLeg :
    FormulaCode Predicates.Symbol BendPredicateSignature.arity (canonical family).graph → Option (MapId family)
  | ⟨.key 2, b⟩ => some (b.edge .zero)
  | _ => none

-- [proof->req~clafer-compile-formulas~1]
theorem permuted_ordered_rejected :
    ¬ FormulaCode.Same ((bank family).code.formula keyId) permutedKeyFormula := by
  intro h
  have eq := congrArg firstKeyLeg ((FormulaCode.same_exact _ _).mp h)
  exact parallel_maps_distinct (Option.some.inj eq)

def swapArg : BendAmbientGraph.Box (BendPredicateSignature.Index 2) →
    BendAmbientGraph.Box (BendPredicateSignature.Index 2)
  | ⟨.zero⟩ => ⟨.next .zero⟩
  | ⟨.next .zero⟩ => ⟨.zero⟩

theorem swapArg_involutive (a : BendAmbientGraph.Box (BendPredicateSignature.Index 2)) :
    swapArg (swapArg a) = a := by
  rcases a with ⟨i⟩
  cases i with
  | zero => rfl
  | next i =>
    cases i with
    | zero => rfl
    | next i => cases i

-- [proof->req~clafer-compile-formulas~1]
theorem permuted_same_bag :
    Nonempty (Raw.SameBag ((bank family).code.formula keyId) permutedKeyFormula) := by
  refine ⟨Bijection.ofEquiv ⟨swapArg, swapArg, swapArg_involutive, swapArg_involutive⟩ ?_⟩
  intro a
  rcases a with ⟨i⟩
  cases i with
  | zero => rfl
  | next i =>
    cases i with
    | zero => rfl
    | next i => cases i

namespace Candidate

def leg1Map (keep : Bool) : MapId family :=
  if keep then setDerefMap else setParentMap

def keyEdge (keep : Bool) : BendPredicateSignature.Index 2 → MapId family
  | .zero => setParentMap
  | .next .zero => leg1Map keep

def keyFormula (keep : Bool) :
    FormulaCode Predicates.Symbol BendPredicateSignature.arity (canonical family).graph :=
  ⟨.key 2, ⟨fanVertex, keyEdge keep⟩⟩

-- [proof->req~clafer-compile-formulas~1]
theorem keyFormula_valid (keep : Bool) : (keyFormula keep).Valid := by
  cases keep <;> (
    constructor <;> intro e
    all_goals
      cases e with
      | zero => rfl
      | next e =>
        cases e with
        | zero => rfl
        | next e => cases e)

-- [proof->req~clafer-compile-formulas~1]
theorem original_exact :
    FormulaCode.Same (keyFormula true) ((bank family).code.formula keyId) := by
  refine ⟨rfl, ?_, ?_⟩
  · intro v
    cases v with
    | none => rfl
    | some i =>
      cases i with
      | zero => rfl
      | next i =>
        cases i with
        | zero => rfl
        | next i => cases i
  · intro e
    cases e with
    | zero => rfl
    | next e =>
      cases e with
      | zero => rfl
      | next e => cases e

-- [proof->req~clafer-compile-formulas~1]
theorem changed_bag_rejected :
    ¬ Nonempty (Raw.SameBag (keyFormula false) ((bank family).code.formula keyId)) := by
  rintro ⟨b⟩
  have h := (b.action (b.equiv.symm ⟨.next .zero⟩)).symm
  rw [Equiv.apply_symm_apply] at h
  have hderef : Raw.evaluation ((bank family).code.formula keyId) ⟨.next .zero⟩ = setDerefMap := rfl
  rw [hderef] at h
  rcases ha : b.equiv.symm ⟨.next .zero⟩ with ⟨i⟩
  rw [ha] at h
  cases i with
  | zero => exact parallel_maps_distinct h
  | next i =>
    cases i with
    | zero => exact parallel_maps_distinct h
    | next i => cases i

-- [proof->req~clafer-compile-formulas~1]
theorem changed_formula_rejected :
    ¬ FormulaCode.Same (keyFormula false) ((bank family).code.formula keyId) := by
  intro same
  exact changed_bag_rejected ⟨(Raw.of_formula_same _ _ same).2⟩

end Candidate

def accepted {P : Prop} (_ : P) : Nat := 1
def rejected {P : Prop} (_ : ¬P) : Nat := 0

-- [itest->req~clafer-mcs-formulas~1]
-- [itest->req~clafer-individual-shapes~1]
def observations (keep : Bool) : List Nat :=
  [accepted admitted,
   accepted wellFormed,
   accepted all_six_classified,
   rangeLower ((bank family).code.formula multHeadId).symbol,
   rangeUpper ((bank family).code.formula multTargetId).symbol,
   rangeUpper ((bank family).code.formula multParentId).symbol,
   rangeLower ((bank family).code.formula multDerefId).symbol,
   rejected bag_target_not_ordinary,
   rejected bag_no_key,
   rejected root_no_local,
   rejected parallel_maps_distinct,
   rejected permuted_ordered_rejected,
   accepted permuted_same_bag,
   rejected Candidate.changed_bag_rejected,
   mapRoleIndex (Candidate.leg1Map keep)]

def observationValues (keep : Bool) : List Nat :=
  [1, 1, 1, 2, 3, 1, 1, 0, 0, 0, 0, 0, 1, 0, if keep then 3 else 1]

-- [proof->req~clafer-compile-formulas~1]
theorem observations_eq (keep : Bool) : observations keep = observationValues keep := by
  cases keep <;> rfl

-- [proof->req~clafer-compile-formulas~1]
theorem original_observations :
    observations true = [1, 1, 1, 2, 3, 1, 1, 0, 0, 0, 0, 0, 1, 0, 3] := rfl

-- [proof->req~clafer-compile-formulas~1]
theorem mutated_observations :
    observations false = [1, 1, 1, 2, 3, 1, 1, 0, 0, 0, 0, 0, 1, 0, 1] := rfl

end Clafer.BendCompileLocalExamples
