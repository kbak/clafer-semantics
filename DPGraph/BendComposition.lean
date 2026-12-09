module

public import DPGraph.BendSpan
public import DPGraph.Span.Relation

/-!
# Admitted heads and pullback composition

SoSyM B.2.1 and the adopted Q1 correction. A raw index and admission evidence
present an ordinary subtype head; equality compares the index. The mathematical
model of Bend's witnessed relations is equivalent to ordinary span isomorphism.
This is a representation theorem, not a translation of native Bend source.
-/

@[expose] public section

universe u v z t w w' w''
namespace DPGraph.BendComposition

variable {A : Type u} {B : Type v} {C : Type z}

-- [impl->req~span-representation~1]
def admitted (q : Span.{u,v,w} A B) (P : q.Link → Prop) : Span A B where
  Link := {x // P x}
  source x := q.source x.val
  target x := q.target x.val

-- [proof->req~span-representation~1]
def fullyAdmitted (q : Span.{u,v,w} A B) : Span.Iso (admitted q (fun _ => True)) q where
  equiv := ⟨Subtype.val, fun x => ⟨x, trivial⟩, fun _ => rfl, fun _ => rfl⟩
  source_eq _ := rfl
  target_eq _ := rfl

/-- Live totality, uniqueness of raw indices, and preservation of endpoints.
The relation may be empty outside the admitted carriers. -/
structure RelationalIso (q : Span.{u,v,w} A B) (r : Span.{u,v,w'} A B)
    (P : q.Link → Prop) (Q : r.Link → Prop) where
  relation : q.Link → r.Link → Prop
  forth : ∀ x, P x → {y // Q y ∧ relation x y}
  back : ∀ y, Q y → {x // P x ∧ relation x y}
  unique_out : ∀ x y z, relation x y → relation x z → y = z
  unique_in : ∀ x y z, relation x z → relation y z → x = y
  source_eq : ∀ x y, relation x y → q.source x = r.source y
  target_eq : ∀ x y, relation x y → q.target x = r.target y

-- [proof->req~span-representation~1]
def RelationalIso.toIso {q : Span.{u,v,w} A B} {r : Span.{u,v,w'} A B}
    {P : q.Link → Prop} {Q : r.Link → Prop} (e : RelationalIso q r P Q) :
    Span.Iso (admitted q P) (admitted r Q) where
  equiv :=
    { toFun x := ⟨(e.forth x.val x.property).val, (e.forth x.val x.property).property.1⟩
      invFun y := ⟨(e.back y.val y.property).val, (e.back y.val y.property).property.1⟩
      left_inv x := Subtype.ext (e.unique_in _ _ _
        (e.back _ (e.forth x.val x.property).property.1).property.2
        (e.forth x.val x.property).property.2)
      right_inv y := Subtype.ext (e.unique_out _ _ _
        (e.forth _ (e.back y.val y.property).property.1).property.2
        (e.back y.val y.property).property.2) }
  source_eq x := (e.source_eq _ _ (e.forth x.val x.property).property.2).symm
  target_eq x := (e.target_eq _ _ (e.forth x.val x.property).property.2).symm

-- [proof->req~span-representation~1]
def ofIso {q : Span.{u,v,w} A B} {r : Span.{u,v,w'} A B}
    {P : q.Link → Prop} {Q : r.Link → Prop}
    (e : Span.Iso (admitted q P) (admitted r Q)) : RelationalIso q r P Q where
  relation x y := ∃ hx : P x, (e.equiv ⟨x,hx⟩).val = y
  forth x hx := ⟨(e.equiv ⟨x,hx⟩).val, (e.equiv ⟨x,hx⟩).property, hx, rfl⟩
  back y hy := ⟨(e.equiv.symm ⟨y,hy⟩).val, (e.equiv.symm ⟨y,hy⟩).property,
    (e.equiv.symm ⟨y,hy⟩).property, congrArg Subtype.val (e.equiv.apply_symm_apply ⟨y,hy⟩)⟩
  unique_out := by
    rintro x y z ⟨hx, h⟩ ⟨_, h'⟩
    exact h.symm.trans h'
  unique_in := by
    rintro x y z ⟨hx, h⟩ ⟨hy, h'⟩
    exact congrArg Subtype.val (e.equiv.injective (Subtype.ext (h.trans h'.symm)))
  source_eq := by
    rintro x y ⟨hx, rfl⟩
    exact (e.source_eq ⟨x,hx⟩).symm
  target_eq := by
    rintro x y ⟨hx, rfl⟩
    exact (e.target_eq ⟨x,hx⟩).symm

-- [proof->req~span-representation~1]
theorem relationalIso_iff (q : Span.{u,v,w} A B) (r : Span.{u,v,w'} A B)
    (P : q.Link → Prop) (Q : r.Link → Prop) :
    Nonempty (RelationalIso q r P Q) ↔ Nonempty (Span.Iso (admitted q P) (admitted r Q)) :=
  ⟨fun ⟨e⟩ => ⟨e.toIso⟩, fun ⟨e⟩ => ⟨ofIso e⟩⟩

theorem index_identity (q : Span.{u,v,w} A B) (P : q.Link → Prop)
    (x y : (admitted q P).Link) : x.val = y.val ↔ x = y :=
  ⟨Subtype.ext, congrArg Subtype.val⟩

def rawPairs (q : Span.{u,v,w} A B) (r : Span.{v,z,w'} B C) : Span A C where
  Link := q.Link × r.Link
  source p := q.source p.1
  target p := r.target p.2

-- [impl->req~span-composition~1]
def pairAdmission (q : Span.{u,v,w} A B) (r : Span.{v,z,w'} B C)
    (P : q.Link → Prop) (Q : r.Link → Prop) (p : (rawPairs q r).Link) : Prop :=
  P p.1 ∧ Q p.2 ∧ q.target p.1 = r.source p.2

-- [proof->req~span-composition~1]
def compositionIso (q : Span.{u,v,w} A B) (r : Span.{v,z,w'} B C)
    (P : q.Link → Prop) (Q : r.Link → Prop) :
    Span.Iso (admitted (rawPairs q r) (pairAdmission q r P Q))
      ((admitted q P).comp (admitted r Q)) where
  equiv :=
    { toFun p := ⟨(⟨p.val.1,p.property.1⟩,⟨p.val.2,p.property.2.1⟩),p.property.2.2⟩
      invFun p := ⟨(p.val.1.val,p.val.2.val),p.val.1.property,p.val.2.property,p.property⟩
      left_inv _ := rfl
      right_inv _ := rfl }
  source_eq _ := rfl
  target_eq _ := rfl

-- [proof->req~span-relation-composition~1]
theorem reduction_exact (q : Span.{u,v,w} A B) (r : Span.{v,z,w'} B C)
    (P : q.Link → Prop) (Q : r.Link → Prop) :
    (admitted (rawPairs q r) (pairAdmission q r P Q)).red =
      relationComp (admitted q P).red (admitted r Q).red :=
  (compositionIso q r P Q).red_eq.trans (Span.red_comp _ _)

-- [proof->req~span-composition~1]
def leftUnit (q : Span.{u,v,w} A B) (P : q.Link → Prop) :
    Span.Iso (admitted (rawPairs (Span.identity A) q)
      (pairAdmission (Span.identity A) q (fun _ => True) P)) (admitted q P) where
  equiv :=
    { toFun p := ⟨p.val.2,p.property.2.1⟩
      invFun l := ⟨(q.source l.val,l.val),trivial,l.property,rfl⟩
      left_inv p := Subtype.ext (Prod.ext p.property.2.2.symm rfl)
      right_inv _ := rfl }
  source_eq p := p.property.2.2.symm
  target_eq _ := rfl

-- [proof->req~span-composition~1]
def rightUnit (q : Span.{u,v,w} A B) (P : q.Link → Prop) :
    Span.Iso (admitted (rawPairs q (Span.identity B))
      (pairAdmission q (Span.identity B) P (fun _ => True))) (admitted q P) where
  equiv :=
    { toFun p := ⟨p.val.1,p.property.1⟩
      invFun l := ⟨(l.val,q.target l.val),l.property,trivial,rfl⟩
      left_inv p := Subtype.ext (Prod.ext rfl p.property.2.2)
      right_inv _ := rfl }
  source_eq _ := rfl
  target_eq p := p.property.2.2

-- [proof->req~span-composition~1]
def associator {D : Type t} (q : Span.{u,v,w} A B) (r : Span.{v,z,w'} B C)
    (s : Span.{z,t,w''} C D) (P : q.Link → Prop) (Q : r.Link → Prop) (T : s.Link → Prop) :
    Span.Iso
      (admitted (rawPairs (rawPairs q r) s) (pairAdmission (rawPairs q r) s (pairAdmission q r P Q) T))
      (admitted (rawPairs q (rawPairs r s)) (pairAdmission q (rawPairs r s) P (pairAdmission r s Q T))) where
  equiv :=
    { toFun p := ⟨(p.val.1.1,(p.val.1.2,p.val.2)),
        p.property.1.1,⟨p.property.1.2.1,p.property.2.1,p.property.2.2⟩,p.property.1.2.2⟩
      invFun p := ⟨((p.val.1,p.val.2.1),p.val.2.2),
        ⟨p.property.1,p.property.2.1.1,p.property.2.2⟩,p.property.2.1.2.1,p.property.2.1.2.2⟩
      left_inv _ := rfl
      right_inv _ := rfl }
  source_eq _ := rfl
  target_eq _ := rfl

/-- Source-fiber composition is the usual dependent index composition. -/
-- [proof->req~span-family-correspondence~1]
def familyComposition (q : Span.{u,v,w} A B) (r : Span.{v,z,w'} B C)
    (P : q.Link → Prop) (Q : r.Link → Prop) :
    IndexedFamily.Equivalence
      (admitted (rawPairs q r) (pairAdmission q r P Q)).toFamily
      ((admitted q P).toFamily.comp (admitted r Q).toFamily) where
  equiv a := ((compositionIso q r P Q).fiberEquiv a).trans
    ((Span.compFamilyEquivalence (admitted q P) (admitted r Q)).equiv a)
  eval_eq a i := ((Span.compFamilyEquivalence (admitted q P) (admitted r Q)).eval_eq a _).trans
    ((compositionIso q r P Q).fiberEquiv_target a i)

namespace Fixture

abbrev parallel : Span Unit Unit where
  Link := Bool
  source _ := ()
  target _ := ()

abbrev incoming : Span Unit Bool where
  Link := Bool
  source _ := ()
  target := id

abbrev outgoing : Span Bool Unit where
  Link := Bool
  source := id
  target _ := ()

def path (b : Bool) : (incoming.comp outgoing).Link := ⟨(b,b),rfl⟩
def candidate (b : Bool) : (parallel.comp (Span.identity Unit)).Link := ⟨(b,()),rfl⟩

-- [proof->req~span-examples~1]
theorem distinct_paths : path false ≠ path true := by
  intro h
  exact Bool.false_ne_true (congrArg (fun p => p.val.1) h)

theorem common_reduction (b : Bool) : (incoming.comp outgoing).red () () :=
  ⟨path b,rfl,rfl⟩

theorem parallel_distinct : candidate false ≠ candidate true := by
  intro h
  exact Bool.false_ne_true (congrArg (fun p => p.val.1) h)

theorem not_relation_iso : ¬ Nonempty (Span.Iso (incoming.comp outgoing)
    (Span.ofRelation (relationComp incoming.red outgoing.red))) := by
  intro h
  have inj := (Span.comp_iso_relation_iff incoming outgoing).mp h
  exact distinct_paths (inj (show ((incoming.comp outgoing).source (path false),
    (incoming.comp outgoing).target (path false)) =
    ((incoming.comp outgoing).source (path true), (incoming.comp outgoing).target (path true)) from rfl))

abbrev emptyFirst : Span Unit Bool where
  Link := Unit
  source := id
  target _ := false

abbrev emptySecond : Span Bool Unit where
  Link := Unit
  source _ := true
  target := id

-- [proof->req~span-examples~1]
theorem empty_composite (p : (emptyFirst.comp emptySecond).Link) : False :=
  Bool.false_ne_true p.property

def infinite (n : Nat) : ((Span.identity Nat).comp (Span.identity Nat)).Link :=
  ⟨(n,n),rfl⟩

theorem infinite_indices (n : Nat) : (infinite n).val.2 = n := rfl

def observations : List Nat :=
  [BendSpan.Fixture.tag (candidate false).val.1, BendSpan.Fixture.tag (candidate true).val.1,
   BendSpan.Fixture.tag (incoming.target (path false).val.1),
   BendSpan.Fixture.tag (incoming.target (path true).val.1), (infinite 5).val.2,
   BendSpan.Fixture.tag ((Span.leftUnit parallel).equiv ⟨((),true),rfl⟩),
   BendSpan.Fixture.tag ((Span.rightUnit parallel).equiv (candidate true))]

end Fixture

end DPGraph.BendComposition
