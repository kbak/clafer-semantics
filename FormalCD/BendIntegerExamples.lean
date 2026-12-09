module

public import FormalCD.Integer

/-! Independent ordinary integer extraction on the unbounded ambient carrier
`Sum Int Nat`. SoSyM §6.1/Figure 21 and the selected Appendix 4 integer bridge.
The executable observations concern explicitly described collections. Their
agreement with the actual partial extraction is proved; they do not decide
singleton equality for arbitrary sets. -/

@[expose] public section
namespace FormalCD.BendIntegerExamples

abbrev Object := Sum Int Nat

-- [impl->req~formalcd-integer-realization~1]
def realization : IntegerRealization Object where
  encode := ⟨Sum.inl,Sum.inl_injective⟩
  decode := fun x => match x with | .inl n => n | .inr _ => 0
  decode_encode _ := rfl

-- [proof->req~formalcd-integer-realization~1]
theorem positive : realization.extract {Sum.inl 7} = some 7 := realization.extract_encoded 7

-- [proof->req~formalcd-integer-realization~1]
theorem zero : realization.extract {Sum.inl 0} = some 0 := realization.extract_encoded 0

-- [proof->req~formalcd-integer-realization~1]
theorem negative : realization.extract {Sum.inl (-5)} = some (-5) := realization.extract_encoded (-5)

-- [proof->req~formalcd-integer-realization~1]
theorem off_domain (k : Nat) : Sum.inr k ∉ realization.domain := by
  rintro ⟨n,h⟩
  cases h

-- [proof->req~formalcd-integer-realization~1]
theorem off_rejected (k : Nat) : realization.extract {Sum.inr k} = none :=
  realization.extract_wrong_domain (off_domain k)

-- [proof->req~formalcd-integer-realization~1]
theorem all_rejected : realization.extract Set.univ = none :=
  realization.extract_multiple (x := Sum.inr 0) (y := Sum.inl 0)
    (Set.mem_univ _) (Set.mem_univ _) (by intro h; cases h)

-- [proof->req~formalcd-integer-realization~1]
theorem empty_rejected : realization.extract ∅ = none := realization.extract_empty

-- [proof->req~formalcd-integer-realization~1]
theorem all_integers (n : Int) : realization.objectEquiv ⟨Sum.inl n,⟨n,rfl⟩⟩ = n := rfl

inductive Collection where
  | encoded : Int → Collection
  | empty
  | all
  | other : Nat → Collection

def values : Collection → Set Object
  | .encoded n => {realization.encode n}
  | .empty => ∅
  | .all => Set.univ
  | .other k => {Sum.inr k}

def observed : Collection → Option Int
  | .encoded n => some (realization.decode (realization.encode n))
  | .empty | .all | .other _ => none

-- This is an exact observation of each represented collection's partial result.
-- [proof->req~formalcd-integer-realization~1]
theorem observed_exact (c : Collection) : observed c = realization.extract (values c) := by
  cases c with
  | encoded n => exact (realization.extract_encoded n).symm
  | empty => exact empty_rejected.symm
  | all => exact all_rejected.symm
  | other k => exact (off_rejected k).symm

-- [impl->req~formalcd-integer-realization~1]
def recovered (value : Int) : Int := value

def candidate : Option Int := some (recovered (realization.decode (realization.encode (-5))))

-- [proof->req~formalcd-integer-realization~1]
theorem candidate_exact : candidate = realization.extract (values (.encoded (-5))) := negative.symm

-- [proof->req~formalcd-integer-realization~1]
theorem wrong_result_rejected : realization.extract (values (.encoded (-5))) ≠ some 0 := by
  rw [show values (.encoded (-5)) = {realization.encode (-5)} from rfl, realization.extract_encoded]
  decide

def sign : Option Int → Nat
  | some (.negSucc _) => 1
  | _ => 0

def magnitude : Option Int → Nat
  | some n => n.natAbs
  | none => 0

def present : Option Int → Nat
  | some _ => 1
  | none => 0

def observations : List Nat :=
  [sign candidate,magnitude candidate,magnitude (observed (.encoded 7)),
   magnitude (observed (.encoded 0)),present (observed .empty),
   present (observed .all),present (observed (.other 3))]

-- [proof->req~formalcd-integer-realization~1]
theorem observations_exact : observations =
  [sign (realization.extract (values (.encoded (-5)))),
   magnitude (realization.extract (values (.encoded (-5)))),
   magnitude (realization.extract (values (.encoded 7))),
   magnitude (realization.extract (values (.encoded 0))),
   present (realization.extract (values .empty)),
   present (realization.extract (values .all)),
   present (realization.extract (values (.other 3)))] := by
  simp only [observations,candidate_exact,observed_exact]

-- [proof->req~formalcd-integer-realization~1]
theorem observations_eq : observations = [1,5,7,0,0,0,0] := rfl

end FormalCD.BendIntegerExamples
