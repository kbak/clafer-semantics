module

public import DPGraph.Span.Basic

/-!
# Live span-isomorphism evidence

SoSyM B.1 Definitions 1–5 and B.2.2. The native Bend presentation retains
reusable function descriptions with live images, inverse equations and endpoint
certificates. This mathematical correspondence is over arbitrary carriers; it is
not a verified translation of Bend source. Lean's independent universes and
proof irrelevance are not claims about Bend's type theory.
-/

@[expose] public section

universe u v w w'

namespace DPGraph.BendSpan

variable {A : Type u} {B : Type v}

/-- The data returned by one direction of a native head isomorphism. -/
structure Image (q : Span.{u,v,w} A B) (r : Span.{u,v,w'} A B)
    (f : q.Link → r.Link) (g : r.Link → q.Link) (x : q.Link) where
  value : r.Link
  evaluates : value = f x
  roundtrip : g value = x
  source_eq : r.source value = q.source x
  target_eq : r.target value = q.target x

-- [impl->req~span-representation~1]
/-- Each direction returns an actual image together with its complete evidence. -/
structure RealizedIso (q : Span.{u,v,w} A B) (r : Span.{u,v,w'} A B) where
  forward : q.Link → r.Link
  backward : r.Link → q.Link
  forth : ∀ x, Image q r forward backward x
  back : ∀ y, Image r q backward forward y

-- [proof->req~span-representation~1]
def RealizedIso.toIso {q : Span.{u,v,w} A B} {r : Span.{u,v,w'} A B}
    (e : RealizedIso q r) : Span.Iso q r where
  equiv :=
    { toFun := e.forward
      invFun := e.backward
      left_inv x := (congrArg e.backward (e.forth x).evaluates).symm.trans (e.forth x).roundtrip
      right_inv y := (congrArg e.forward (e.back y).evaluates).symm.trans (e.back y).roundtrip }
  source_eq x := (congrArg r.source (e.forth x).evaluates).symm.trans (e.forth x).source_eq
  target_eq x := (congrArg r.target (e.forth x).evaluates).symm.trans (e.forth x).target_eq

-- [proof->req~span-representation~1]
def ofIso {q : Span.{u,v,w} A B} {r : Span.{u,v,w'} A B}
    (e : Span.Iso q r) : RealizedIso q r where
  forward := e.equiv
  backward := e.equiv.symm
  forth x := ⟨e.equiv x, rfl, e.equiv.left_inv x, e.source_eq x, e.target_eq x⟩
  back y := ⟨e.equiv.symm y, rfl, e.equiv.right_inv y, e.symm.source_eq y, e.symm.target_eq y⟩

-- [proof->req~span-representation~1]
theorem realizedIso_iff (q : Span.{u,v,w} A B) (r : Span.{u,v,w'} A B) :
    Nonempty (RealizedIso q r) ↔ Nonempty (Span.Iso q r) :=
  ⟨fun ⟨e⟩ => ⟨e.toIso⟩, fun ⟨e⟩ => ⟨ofIso e⟩⟩

/-- Decoding preserves both complete head actions, not just endpoint pairs. -/
theorem actions_exact {q : Span.{u,v,w} A B} {r : Span.{u,v,w'} A B}
    (e : RealizedIso q r) :
    (∀ x, e.toIso.equiv x = e.forward x) ∧
      (∀ y, e.toIso.equiv.symm y = e.backward y) :=
  ⟨fun _ => rfl, fun _ => rfl⟩

-- [proof->req~span-representation~1]
theorem reduction_exact {q : Span.{u,v,w} A B} {r : Span.{u,v,w'} A B}
    (e : RealizedIso q r) : q.red = r.red := e.toIso.red_eq

namespace Fixture

abbrev parallel (L : Type w) : Span Bool Bool where
  Link := L
  source _ := false
  target _ := true

def swap : Span.Iso (parallel Bool) (parallel Bool) where
  equiv := ⟨Bool.not, Bool.not, Bool.not_not, Bool.not_not⟩
  source_eq _ := rfl
  target_eq _ := rfl

def twice := swap.trans swap

-- [proof->req~span-examples~1]
theorem no_singleton (e : Span.Iso (parallel Bool) (parallel Unit)) : False := by
  have h := e.equiv.injective (Subsingleton.elim (e.equiv false) (e.equiv true))
  cases h

-- [proof->req~span-examples~1]
theorem both_links : (parallel Bool).red false true ∧ false ≠ true :=
  ⟨⟨false, rfl, rfl⟩, Bool.false_ne_true⟩

theorem empty : ¬ (parallel Empty).red false true := by
  rintro ⟨x, _, _⟩
  cases x

theorem infinite_head (n : Nat) : (Span.Iso.refl (parallel Nat)).equiv n = n := rfl

-- [proof->req~span-inversion~1]
theorem inverse_endpoints : (parallel Bool).inverse.red true false :=
  ((parallel Bool).red_inverse true false).mpr ⟨false, rfl, rfl⟩

example : (parallel Bool).inverse.inverse = parallel Bool := Span.inverse_inverse _
example : Nonempty (RealizedIso (parallel Bool) (parallel Bool)) := ⟨ofIso swap⟩

def tag (b : Bool) : Nat := if b then 1 else 0

def observations : List Nat :=
  [tag (!false), tag (!true), tag (swap.equiv false), tag (twice.equiv true),
   (Span.Iso.refl (parallel Nat)).equiv 5]

end Fixture
end DPGraph.BendSpan
