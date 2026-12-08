import DPGraph.BendRestriction
import DPGraph.ModelTransport
import Lean

namespace BendTransport
open DPGraph DPGraph.BendMorphism DPGraph.BendMorphism.Fixture CategoryTheory

abbrev large : DPGraph signature := ⟨source.carrier, Set.univ⟩
abbrev small : DPGraph signature := ⟨target.carrier, Set.univ⟩

def includeMap (b : Bool) : Map target source :=
  ⟨⟨fun n => n, fun _ => b⟩, fun _ => rfl, fun _ => rfl⟩

def projection : Hom large small := ⟨collapse.toPrefunctor, fun _ => trivial⟩
def inclusion : Hom small large := ⟨(includeMap false).toPrefunctor, fun _ => trivial⟩

def meaning : Interpretation signature source.carrier := ⟨fun _ => Set.univ⟩
def smallModel (b : Bool) : meaning.Model small :=
  ⟨(includeMap b).toPrefunctor, fun _ _ => trivial⟩
def identityModel : meaning.Model large := ⟨Prefunctor.id source.carrier, fun _ _ => trivial⟩
def constantModel (b : Bool) : meaning.Model large := meaning.reduct projection (smallModel b)

theorem split : inclusion.comp projection = Hom.id small := by
  apply Hom.ext_of_obj_map (fun _ => rfl)
  intro x y a
  apply Subtype.ext
  change (() : Unit) = a.val
  exact Subsingleton.elim _ _

-- [itest->req~model-reduct-injective~1]
example : Function.Injective (meaning.reduct projection) :=
  meaning.reduct_injective_of_comp_eq_id split

-- [itest->req~model-reduct-surjective~1]
example : Function.Surjective (meaning.reduct inclusion) :=
  meaning.reduct_surjective_of_comp_eq_id split

-- The same explicit witness as Bend's constructive preimage theorem.
def preimage := meaning.reduct projection (smallModel true)

-- [proof->req~model-reduct-surjective~1]
theorem preimage_restricts : meaning.reduct inclusion preimage = smallModel true := by
  rw [preimage, ← meaning.reduct_comp, split, meaning.reduct_id]

def arrow (m : meaning.Model large) (b : Bool) : Bool :=
  (m.val.map (X := (0 : Nat)) (Y := (1 : Nat)) ⟨b, rfl, rfl⟩).val

-- [itest->req~model-reduct-injective~1]
example : ¬ Function.Injective (meaning.reduct inclusion) := by
  intro h
  have same : meaning.reduct inclusion identityModel =
      meaning.reduct inclusion (constantModel false) := by
    apply Subtype.ext
    rfl
  have bad := congrArg (fun m => arrow m true) (h same)
  change true = false at bad
  cases bad

-- [itest->req~model-reduct-surjective~1]
example (m : meaning.Model small) : meaning.reduct projection m ≠ identityModel := by
  intro h
  have h0 := congrArg (fun n => arrow n false) h
  have h1 := congrArg (fun n => arrow n true) h
  have bad : false = true := h0.symm.trans h1
  cases bad

example : projection.comp inclusion ≠ Hom.id large := by
  intro h
  have bad := congrArg (fun f : Hom large large =>
    (f.toPrefunctor.map (X := (0 : Nat)) (Y := (1 : Nat)) ⟨true, rfl, rfl⟩).val) h
  change false = true at bad
  cases bad

example : (sourceFormula : Formula signature source.carrier) ∈ large.declarations := trivial
example (n : Nat) : preimage.val.obj n = n := rfl

def tag (b : Bool) : Nat := if b then 1 else 0

def observations : List Nat :=
  let infinite : Nat := preimage.val.obj (5 : Nat)
  [tag (arrow preimage false), tag (arrow preimage true), tag (arrow identityModel true),
   tag (arrow (constantModel false) true), tag (arrow (meaning.reduct projection (smallModel false)) true), infinite]
end BendTransport

-- [itest->req~model-reduct-injective~1]
-- [itest->req~model-reduct-surjective~1]
def main : IO Unit := IO.println (Lean.toJson BendTransport.observations).compress
