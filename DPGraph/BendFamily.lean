module

public import DPGraph.BendSpan
public import DPGraph.Span.IndexedFamily

/-!
# Total-index presentations of indexed families

SoSyM B.1 Definitions 1–5 and Theorem 1. The native presentation stores all
index identities in one carrier with total ownership and evaluation maps.
Source fibers compare their original indices, ignoring ownership certificates.
Every ordinary dependent family is represented by its dependent sum. These
mathematical correspondences are not a verified translation of Bend source.
-/

@[expose] public section

universe u v w w'

namespace DPGraph.BendFamily

variable {A : Type u} {B : Type v}

/-- The live result of a native source-fiber bijection. -/
structure Image (q : Span.{u,v,w} A B) (r : Span.{u,v,w'} A B)
    (f : A → q.Link → r.Link) (g : A → r.Link → q.Link) (a : A) (x : q.Link) where
  value : r.Link
  evaluates : value = f a x
  roundtrip : g a value = x
  member : r.source value = a
  eval_eq : r.target value = q.target x

-- [impl->req~span-family-correspondence~1]
structure RealizedFibers (q : Span.{u,v,w} A B) (r : Span.{u,v,w'} A B) where
  forward : A → q.Link → r.Link
  backward : A → r.Link → q.Link
  forth : ∀ a x, q.source x = a → Image q r forward backward a x
  back : ∀ a y, r.source y = a → Image r q backward forward a y

-- [proof->req~span-family-correspondence~1]
def RealizedFibers.assemble {q : Span.{u,v,w} A B} {r : Span.{u,v,w'} A B}
    (e : RealizedFibers q r) : BendSpan.RealizedIso q r where
  forward x := e.forward (q.source x) x
  backward y := e.backward (r.source y) y
  forth x :=
    let p := e.forth (q.source x) x rfl
    ⟨p.value, p.evaluates,
      (congrArg (fun a => e.backward a p.value) p.member).trans p.roundtrip,
      p.member, p.eval_eq⟩
  back y :=
    let p := e.back (r.source y) y rfl
    ⟨p.value, p.evaluates,
      (congrArg (fun a => e.forward a p.value) p.member).trans p.roundtrip,
      p.member, p.eval_eq⟩

-- [proof->req~span-family-correspondence~1]
def ofGlobal {q : Span.{u,v,w} A B} {r : Span.{u,v,w'} A B}
    (e : BendSpan.RealizedIso q r) : RealizedFibers q r where
  forward _ := e.forward
  backward _ := e.backward
  forth _ x hx :=
    let p := e.forth x
    ⟨p.value, p.evaluates, p.roundtrip, p.source_eq.trans hx, p.target_eq⟩
  back _ y hy :=
    let p := e.back y
    ⟨p.value, p.evaluates, p.roundtrip, p.source_eq.trans hy, p.target_eq⟩

/-- The global actions use the actual source of each index. -/
theorem assembled_actions {q : Span.{u,v,w} A B} {r : Span.{u,v,w'} A B}
    (e : RealizedFibers q r) :
    (∀ x, e.assemble.forward x = e.forward (q.source x) x) ∧
      (∀ y, e.assemble.backward y = e.backward (r.source y) y) :=
  ⟨fun _ => rfl, fun _ => rfl⟩

-- [proof->req~span-family-correspondence~1]
def toFiberwise {q : Span.{u,v,w} A B} {r : Span.{u,v,w'} A B}
    (e : RealizedFibers q r) : IndexedFamily.Equivalence q.toFamily r.toFamily where
  equiv := e.assemble.toIso.fiberEquiv
  eval_eq := e.assemble.toIso.fiberEquiv_target

/-- Fiberwise equivalences induce a bijection on their dependent-sum indices. -/
def sumIso {f : IndexedFamily.{u,v,w} A B} {g : IndexedFamily.{u,v,w'} A B}
    (e : IndexedFamily.Equivalence f g) : Span.Iso f.toSpan g.toSpan where
  equiv :=
    { toFun p := ⟨p.1, e.equiv p.1 p.2⟩
      invFun p := ⟨p.1, (e.equiv p.1).symm p.2⟩
      left_inv := by
        rintro ⟨a, i⟩
        exact congrArg (fun j : f.Index a => (⟨a, j⟩ : f.toSpan.Link)) ((e.equiv a).symm_apply_apply i)
      right_inv := by
        rintro ⟨a, i⟩
        exact congrArg (fun j : g.Index a => (⟨a, j⟩ : g.toSpan.Link)) ((e.equiv a).apply_symm_apply i) }
  source_eq _ := rfl
  target_eq p := e.eval_eq p.1 p.2

-- [proof->req~span-family-correspondence~1]
def ofFiberwise {q : Span.{u,v,w} A B} {r : Span.{u,v,w'} A B}
    (e : IndexedFamily.Equivalence q.toFamily r.toFamily) : RealizedFibers q r :=
  ofGlobal (BendSpan.ofIso (q.familySpanIso.symm.trans ((sumIso e).trans r.familySpanIso)))

-- [proof->req~span-family-correspondence~1]
theorem realizedFibers_iff (q : Span.{u,v,w} A B) (r : Span.{u,v,w'} A B) :
    Nonempty (RealizedFibers q r) ↔ Nonempty (IndexedFamily.Equivalence q.toFamily r.toFamily) :=
  ⟨fun ⟨e⟩ => ⟨toFiberwise e⟩, fun ⟨e⟩ => ⟨ofFiberwise e⟩⟩

-- [proof->req~span-family-correspondence~1]
theorem fiber_same_iff (q : Span.{u,v,w} A B) (a : A) (i j : q.toFamily.Index a) :
    i.val = j.val ↔ i = j := ⟨Subtype.ext, congrArg Subtype.val⟩

-- [proof->req~span-family-correspondence~1]
def span_roundtrip (q : Span.{u,v,w} A B) : Span.Iso q.toFamily.toSpan q := q.familySpanIso

-- [proof->req~span-family-correspondence~1]
def family_roundtrip (f : IndexedFamily.{u,v,w} A B) :
    IndexedFamily.Equivalence f.toSpan.toFamily f := f.spanFamilyEquivalence

-- [proof->req~span-family-correspondence~1]
theorem reduction_exact (q : Span.{u,v,w} A B) : q.toFamily.red = q.red := q.red_toFamily

namespace Fixture
open BendSpan.Fixture

def fiberSwap := ofGlobal (BendSpan.ofIso swap)
def assembled := fiberSwap.assemble.toIso

abbrev owned : Span Bool Bool where
  Link := Bool
  source := id
  target _ := false

def routing : RealizedFibers owned owned where
  forward a _ := a
  backward a _ := a
  forth a _ h := ⟨a, rfl, h.symm, rfl, rfl⟩
  back a _ h := ⟨a, rfl, h.symm, rfl, rfl⟩

def routed := routing.assemble.toIso

-- [proof->req~span-examples~1]
theorem parallel_distinct :
    (⟨false, rfl⟩ : (parallel Bool).toFamily.Index false) ≠ ⟨true, rfl⟩ := by
  intro h
  have bad := congrArg Subtype.val h
  cases bad

abbrev Index : Bool → Type
  | false => Unit
  | true => Nat

abbrev dependent : IndexedFamily Bool Nat where
  Index := Index
  eval a i := match a with
    | false => 0
    | true => i

-- [proof->req~span-examples~1]
example : Nonempty (IndexedFamily.Equivalence dependent.toSpan.toFamily dependent) :=
  ⟨family_roundtrip dependent⟩

def oneSource : Span Bool Nat where
  Link := Nat
  source _ := true
  target := id

-- [proof->req~span-examples~1]
theorem empty_fiber (i : oneSource.toFamily.Index false) : False := Bool.noConfusion i.property

theorem infinite_indices (n : Nat) : dependent.eval true n = n := rfl

def observations : List Nat :=
  [tag (routed.equiv false), tag (routed.equiv true),
   dependent.eval false (), dependent.eval true 5, tag (assembled.equiv false)]

end Fixture
end DPGraph.BendFamily
