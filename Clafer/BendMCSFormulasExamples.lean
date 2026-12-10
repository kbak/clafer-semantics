module
public import Clafer.BendMCSLabelsExamples

/-! Independent ordinary full-binding and literal-bag boundaries. Both repeated
and permuted occurrences retain their original identities; isolated assignments
remain part of formula identity even when the argument bags coincide. -/
@[expose] public section
namespace Clafer.BendMCSFormulasExamples
open CategoryTheory DPGraph FormalCD
open BendMCSLabelsExamples
open BendMCSLabelsExamples.Owner

inductive Node where | source | target | isolated deriving DecidableEq
def arity : Quiv := @Quiv.of Node ⟨fun a b => {_e : Bool // a = .source ∧ b = .target}⟩
def signature : Signature := ⟨Unit,fun _ => arity⟩
def first : family.MapId := .ordinary basicOwner ⟨.head,by decide⟩
def second : family.MapId := setTarget
-- [proof->req~clafer-mcs-formulas~1]
theorem distinct : first ≠ second := by intro h;cases congrArg MCS.Family.MapId.owner h

def selected (flag : Bool) : family.MapId := if flag then second else first
def selectedArrow (flag : Bool) : (roles.Arrow root basicOwner) := by
  cases flag
  · exact ⟨first,rfl,rfl⟩
  · exact ⟨second,rfl,rfl⟩
def binding (left right : Bool) (isolated : Owner) : arity ⥤q roles.graph where
  obj n := match n with | .source => root | .target => basicOwner | .isolated => isolated
  map e := by
    rcases e with ⟨flag,hs,ht⟩
    cases hs;cases ht
    exact selectedArrow (if flag then right else left)
def formula (left right : Bool) (isolated : Owner) : Formula signature roles.graph := ⟨(),binding left right isolated⟩
abbrev bank (moved : Bool) : MCS.Formulas roles signature where
  Id := Bool
  owner _ := basicOwner
  formula id := formula (id && !moved) (id && !moved) (if id then setOwner else basicOwner)

def occurrence (flag : Bool) : Metamodel.ArrowData arity := ⟨.source,.target,flag,rfl,rfl⟩
def occurrences : Bool ≃ Metamodel.ArrowData arity where
  toFun := occurrence
  invFun x := x.2.2.val
  left_inv _ := rfl
  right_inv x := by rcases x with ⟨a,b,flag,hs,ht⟩;cases hs;cases ht;rfl
-- [proof->req~clafer-mcs-formulas~1]
theorem argument_role (moved id flag : Bool) :
    ((bank moved).argument id (occurrence flag)).2.2.val = selected (id && !moved) := by
  cases moved <;> cases id <;> cases flag <;> rfl
-- [proof->req~clafer-mcs-formulas~1]
theorem every_argument (moved id : Bool) (a : (bank moved).Arg id) :
    ((bank moved).argument id a).2.2.val = selected (id && !moved) := by
  obtain ⟨a,rfl⟩ := occurrences.surjective a
  exact argument_role moved id a
-- [proof->req~clafer-mcs-formulas~1]
theorem repeated_occurrences (id : Bool) : occurrence false ≠ occurrence true ∧
    (bank false).argument id (occurrence false) = (bank false).argument id (occurrence true) := by
  refine ⟨fun h => Bool.false_ne_true (occurrences.injective h),?_⟩
  exact MCS.Roles.arrowData_ext roles _ _ ((argument_role false id false).trans (argument_role false id true).symm)
-- [proof->req~clafer-mcs-formulas~1]
theorem total_args (moved : Bool) : ∀ i,Nonempty ((bank moved).Arg i) := fun _ => ⟨occurrence false⟩
-- [proof->req~clafer-mcs-formulas~1]
theorem original_valid : (bank false).WellFormed where
  total_args := total_args false
  literal_key i j _ bag := by
    obtain ⟨e,h⟩ := (MCS.Formulas.sameBag_iff_map_roles _ i j).mp bag
    have q := h (occurrence false)
    have q := (every_argument false j (e (occurrence false))).symm.trans (q.trans (every_argument false i (occurrence false)))
    cases i <;> cases j
    · rfl
    · exact False.elim (distinct q.symm)
    · exact False.elim (distinct q)
    · rfl
-- [proof->req~clafer-mcs-formulas~1]
theorem moved_bag : (bank true).SameBag false true := by
  apply (MCS.Formulas.sameBag_iff_map_roles _ _ _).mpr
  exact ⟨Equiv.refl _,fun a => (every_argument true true a).trans (every_argument true false a).symm⟩
-- [proof->req~clafer-mcs-formulas~1]
theorem moved_rejected : ¬ (bank true).WellFormed := by
  intro h
  exact Bool.false_ne_true (h.literal_key false true rfl moved_bag)

-- Full formula identity retains the isolated vertex under either argument action.
theorem formula_binding {a b : arity ⥤q roles.graph}
    (same : Formula.mk (σ := signature) () a = Formula.mk () b) : a = b := by cases same;rfl
-- [proof->req~clafer-mcs-formulas~1]
theorem full_formulas_distinct (moved : Bool) : (bank moved).formula false ≠ (bank moved).formula true := by
  intro h
  have b := formula_binding h
  have isolated := congrArg (fun f => f.obj Node.isolated) b
  cases isolated
-- [proof->req~clafer-mcs-formulas~1]
theorem moved_full_injective : Function.Injective (bank true).formula := by
  intro i j h
  cases i <;> cases j
  · rfl
  · exact False.elim (full_formulas_distinct true h)
  · exact False.elim (full_formulas_distinct true h.symm)
  · rfl

abbrev swapped : MCS.Formulas roles signature where
  Id := Bool
  owner _ := basicOwner
  formula id := if id then formula true false setOwner else formula false true basicOwner

def flip : Bool ≃ Bool := ⟨Bool.not,Bool.not,(by intro x;cases x <;> rfl),(by intro x;cases x <;> rfl)⟩
def swapOccurrences : (swapped.Arg false) ≃ (swapped.Arg true) := occurrences.symm.trans (flip.trans occurrences)
-- [proof->req~clafer-mcs-formulas~1]
theorem permutation_action : swapOccurrences (occurrence false) = occurrence true := rfl
-- [proof->req~clafer-mcs-formulas~1]
theorem permutation_bag : swapped.SameBag false true := by
  apply (MCS.Formulas.sameBag_iff_map_roles _ _ _).mpr
  refine ⟨swapOccurrences,?_⟩
  intro a
  obtain ⟨a,rfl⟩ := occurrences.surjective a
  cases a <;> rfl
-- [proof->req~clafer-mcs-formulas~1]
theorem permutation_rejected : ¬ swapped.WellFormed := by
  intro h;exact Bool.false_ne_true (h.literal_key false true rfl permutation_bag)
-- [proof->req~clafer-mcs-formulas~1]
theorem permutation_not_indexed : swapped.argument false (occurrence false) ≠ swapped.argument true (occurrence false) := by
  intro h
  have q := congrArg (fun a : Metamodel.ArrowData roles.graph => a.2.2.val) h
  exact distinct q

-- No positive-arity condition is imposed by the typed formula interface.
def zeroArity : Quiv := @Quiv.of Unit ⟨fun _ _ => Empty⟩
def zeroSignature : Signature := ⟨Unit,fun _ => zeroArity⟩
def zeroBinding : zeroArity ⥤q roles.graph where
  obj _ := basicOwner
  map e := e.elim
def zeroBank : MCS.Formulas roles zeroSignature := ⟨Unit,fun _ => basicOwner,fun _ => ⟨(),zeroBinding⟩⟩
instance zeroArguments : IsEmpty (zeroBank.Arg ()) := ⟨fun a => a.2.2.elim⟩
-- [proof->req~clafer-mcs-formulas~1]
theorem zero_rejected : ¬ zeroBank.WellFormed := fun h => zeroBank.no_zero_arrow h ()
-- [proof->req~clafer-mcs-formulas~1]
theorem zero_typed : (zeroBank.formula ()).binding.obj () = basicOwner := rfl
-- [proof->req~clafer-mcs-formulas~1]
theorem zero_key : ∀ i j,(zeroBank.formula i).symbol = (zeroBank.formula j).symbol → zeroBank.SameBag i j → i = j := by
  intro i j _ _;cases i;cases j;rfl
-- [proof->req~clafer-mcs-formulas~1]
theorem chosen_bank_contains (moved id : Bool) : (bank moved).formula id ∈ (bank moved).diagram.declarations := ⟨id,rfl⟩
-- [proof->req~clafer-mcs-formulas~1]
theorem complete_occurrences (x : (bank false).Arg false) : x ∈ [occurrence false,occurrence true] := by
  obtain ⟨x,rfl⟩ := occurrences.surjective x
  cases x
  · exact List.mem_cons_self
  · exact List.mem_cons_of_mem _ List.mem_cons_self

-- [proof->req~clafer-mcs-formulas~1]
theorem wrong_isolated_not_declared : formula false false setOwner ∉ (bank false).diagram.declarations := by
  rintro ⟨id,same⟩
  have equal := formula_binding same
  cases id
  · have h := congrArg (fun b : arity ⥤q roles.graph => b.obj Node.isolated) equal
    cases h
  · have h := congrArg (fun b : arity ⥤q roles.graph => (b.map ((occurrence false).2.2)).val) equal
    exact distinct h.symm
-- [proof->req~clafer-mcs-formulas~1]
theorem permutation_total : ∀ i,Nonempty (swapped.Arg i) := fun i => by cases i <;> exact ⟨occurrence false⟩

def rank : Owner → Nat
  | .root => 0 | .derivedOwner => 2 | _ => 1
-- [proof->req~clafer-mcs-disciplines~1]
theorem family_valid : family.WellFormed where
  root_origin c := by cases c <;> simp [family,origin]
  root_shape := ⟨rfl,rfl,rfl,rfl⟩
  primitive_shape c d h := by
    cases c <;> cases d <;> simp_all [family,origin,parent,reference,super]
  unique_primitive c c' d h h' := by
    cases c <;> cases c' <;> cases d <;> simp_all [family,origin]
  parentless_abstract c h hn := by cases c <;> simp_all [family,parent]
  nested_abstract c p _ h := by cases h
  inheritance_kind c t h := by
    cases c <;> cases t <;> simp_all [family,super,reference,MCS.ReferenceTo.kind,Kind.CanExtend]
  inheritance_parent c t h hn := by
    cases c <;> cases t <;> simp_all [family,super,parent]
  parent_rank := ⟨rank,by intro c p h;cases c <;> cases p <;> simp_all [family,parent,rank]⟩
  super_rank := ⟨rank,by intro c p h;cases c <;> cases p <;> simp_all [family,super,rank]⟩
  valid_bounds _ := Nat.le_refl 1
-- [proof->req~clafer-mcs-disciplines~1]
theorem all_valid : MCS.Valid (labels false) (bank false) :=
  ⟨family_valid,family.canonical_cojoining,naming,original_valid⟩
-- [impl->req~clafer-mcs-metamodel~1]
def model : MCS.Model Owner Owner signature := ⟨family,roles,labels false,bank false,all_valid⟩
-- [proof->req~clafer-mcs-metamodel~1]
theorem actual_model : model.formulas = bank false ∧ model.labels = labels false ∧ model.roles = roles := ⟨rfl,rfl,rfl⟩
-- [proof->req~clafer-mcs-disciplines~1]
theorem moved_model_rejected : ¬ MCS.Valid (labels false) (bank true) := fun h => moved_rejected h.formulas

/-- The local image retains its complete existing binding independently of the
custom chosen bank's symbol type. -/
def localKey : Formula Predicates.signature (family.shape setOwner).carrier :=
  ⟨.key 2,Shape.keyBinding (family.shape setOwner) rfl (by decide)⟩
def localInverse : Formula Predicates.signature (family.shape basicOwner).carrier :=
  ⟨.inverse,Shape.inverseBinding (family.shape basicOwner) rfl⟩
-- [proof->req~clafer-mcs-formulas~1]
theorem local_key_declared : localKey.translate (roles.binding setOwner) ∈ (roles.localDiagram setOwner).declarations :=
  roles.local_declared setOwner localKey (Shape.key_declared _ rfl rfl)
-- [proof->req~clafer-mcs-formulas~1]
theorem local_inverse_declared : localInverse.translate (roles.binding basicOwner) ∈ (roles.localDiagram basicOwner).declarations :=
  roles.local_declared basicOwner localInverse (Shape.inverse_declared _ rfl)

def localHeadMap : Clafer.Roles.Map (family.shape basicOwner).kind (family.shape basicOwner).hasParent := ⟨.head,by decide⟩
def localHeadMultiplicity : Formula Predicates.signature (family.shape basicOwner).carrier :=
  ⟨.targetMultiplicity (family.shape basicOwner).multiplicity,arrowBinding (Clafer.Roles.arrow localHeadMap)⟩
-- [proof->req~clafer-mcs-formulas~1]
theorem local_head_declared : localHeadMultiplicity.translate (roles.binding basicOwner) ∈ (roles.localDiagram basicOwner).declarations := by
  apply roles.local_declared
  exact Or.inr (Or.inl ⟨localHeadMap,Or.inl rfl,rfl⟩)

def isSet (c : Owner) : Bool := c == setOwner

-- [itest->req~clafer-mcs-formulas~1]
def observations (moved : Bool := false) : List Nat :=
  [verified original_valid,([occurrence false,occurrence true] : List ((bank false).Arg false)).length,
   verified (repeated_occurrences false).2,
   bit (swapOccurrences (occurrence false)).2.2.val,
   verified permutation_bag,
   1 - verified permutation_rejected,
   1 - verified zero_rejected,
   verified zero_typed,
   bit (isSet (((bank moved).formula false).binding.obj Node.isolated)),
   bit (isSet (((bank moved).formula true).binding.obj Node.isolated)),
   bit (((bank moved).argument true (occurrence false)).2.2.val.owner == setOwner)]
-- [proof->req~clafer-mcs-formulas~1]
theorem observations_exact : observations = [1,2,1,1,1,0,0,1,0,1,1] := by decide
-- [proof->req~clafer-mcs-formulas~1]
theorem mutation_exact : observations true = [1,2,1,1,1,0,0,1,0,1,0] := by decide
end Clafer.BendMCSFormulasExamples
