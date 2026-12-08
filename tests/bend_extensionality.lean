import DPGraph.Morphism

/-! Comparison for Bend's live/dead extensionality boundary. These are Lean
proofs of the corresponding propositions, not a cross-language equivalence. -/

namespace BendExtensionality

inductive Domain where
  | ordinary
  | ghost (impossible : Empty)

def left (_ : Domain) : Bool := true

def right : Domain → Bool
  | .ordinary => true
  | .ghost _ => false

-- [itest->req~lean-validation~1]
theorem inhabited : Nonempty Domain := ⟨.ordinary⟩

theorem pointwise (x : Domain) : left x = right x := by
  cases x with
  | ordinary => rfl
  | ghost impossible => exact nomatch impossible

theorem functions_equal : left = right := funext pointwise

structure Certificate (P : Prop) where
  value : Unit
  proof : P

theorem certificate_ext {P : Prop} (a b : Certificate P)
    (h : a.value = b.value) : a = b := by
  cases a
  cases b
  cases h
  rfl

theorem no_false_certificate (c : Certificate False) : False := c.proof

-- The relevant Lean morphism laws remain the required porting targets.
example {σ : DPGraph.Signature} {G H : DPGraph σ} (f g : DPGraph.Hom G H)
    (h : f.toPrefunctor = g.toPrefunctor) : f = g := DPGraph.Hom.ext h

end BendExtensionality
