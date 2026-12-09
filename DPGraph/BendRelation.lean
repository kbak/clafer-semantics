module

public import DPGraph.BendComposition

/-!
# Canonical reduction and witness-independent extraction

SoSyM B.1 Theorem 2 and the adopted Q1 correction. Bend retains live reduction
witnesses but compares their endpoint pairs. Extraction is a semantic map exactly
when it is independent of the selected witness. This mathematical correspondence
proves equivalence with ordinary existence of a span isomorphism; it is not a
translation of native source or a native choice axiom.
-/

@[expose] public section

universe u v w
namespace DPGraph.BendRelation

variable {A : Type u} {B : Type v}

-- [impl->req~span-set-valuedness~1]
structure Witness (q : Span.{u,v,w} A B) (P : q.Link → Prop) where
  endpoints : A × B
  original : q.Link
  member : P original
  source_eq : q.source original = endpoints.1
  target_eq : q.target original = endpoints.2

def extract {q : Span.{u,v,w} A B} {P : q.Link → Prop} (w : Witness q P) :
    (BendComposition.admitted q P).Link := ⟨w.original,w.member⟩

def forward {q : Span.{u,v,w} A B} {P : q.Link → Prop}
    (x : (BendComposition.admitted q P).Link) : Witness q P :=
  ⟨(q.source x.val,q.target x.val),x.val,x.property,rfl,rfl⟩

-- [proof->req~span-set-valuedness~1]
theorem inverse_forward {q : Span.{u,v,w} A B} {P : q.Link → Prop}
    (x : (BendComposition.admitted q P).Link) : extract (forward x) = x := rfl

-- [proof->req~span-set-valuedness~1]
theorem forward_inverse {q : Span.{u,v,w} A B} {P : q.Link → Prop} (w : Witness q P) :
    (forward (extract w)).endpoints = w.endpoints := Prod.ext w.source_eq w.target_eq

def ExtractionRespects (q : Span.{u,v,w} A B) (P : q.Link → Prop) : Prop :=
  ∀ x y : Witness q P, x.endpoints = y.endpoints → extract x = extract y

-- [proof->req~span-set-valuedness~1]
theorem injective_respects {q : Span.{u,v,w} A B} {P : q.Link → Prop}
    (h : (BendComposition.admitted q P).JointlyInjective) : ExtractionRespects q P := by
  intro x y he
  apply h
  exact (forward_inverse x).trans (he.trans (forward_inverse y).symm)

-- [proof->req~span-set-valuedness~1]
theorem respects_injective {q : Span.{u,v,w} A B} {P : q.Link → Prop}
    (h : ExtractionRespects q P) : (BendComposition.admitted q P).JointlyInjective := by
  intro x y he
  exact h (forward x) (forward y) he

/-- Native endpoint realizers provide totality; mathematical spans already have it.
The maps and both roundtrips are fixed above, so this is the remaining obligation. -/
structure CanonicalIso (q : Span.{u,v,w} A B) (P : q.Link → Prop) where
  inverse_respects : ExtractionRespects q P

-- [proof->req~span-set-valuedness~1]
noncomputable def CanonicalIso.toIso {q : Span.{u,v,w} A B} {P : q.Link → Prop}
    (e : CanonicalIso q P) : Span.Iso (BendComposition.admitted q P)
      (Span.ofRelation (BendComposition.admitted q P).red) :=
  Span.relationIso _ (respects_injective e.inverse_respects)

-- [proof->req~span-set-valuedness~1]
theorem canonicalIso_iff (q : Span.{u,v,w} A B) (P : q.Link → Prop) :
    Nonempty (CanonicalIso q P) ↔ Nonempty (Span.Iso (BendComposition.admitted q P)
      (Span.ofRelation (BendComposition.admitted q P).red)) := by
  constructor
  · rintro ⟨e⟩
    exact ⟨e.toIso⟩
  · intro h
    exact ⟨⟨injective_respects ((Span.jointlyInjective_iff_iso_relation _).mpr h)⟩⟩

/-- The quotient's actual action, rather than just existence of some equivalence. -/
theorem forward_exact {q : Span.{u,v,w} A B} {P : q.Link → Prop}
    (e : CanonicalIso q P) (x : (BendComposition.admitted q P).Link) :
    (e.toIso.equiv x).val = (forward x).endpoints := rfl

/-- Any live witness yields the same inverse as the ordinary relation isomorphism. -/
theorem backward_exact {q : Span.{u,v,w} A B} {P : q.Link → Prop}
    (e : CanonicalIso q P) (w : Witness q P) :
    e.toIso.equiv.symm ⟨w.endpoints,extract w,w.source_eq,w.target_eq⟩ = extract w := by
  apply e.toIso.equiv.injective
  exact (e.toIso.equiv.apply_symm_apply _).trans (Subtype.ext (forward_inverse w).symm)

-- [proof->req~span-set-valuedness~1]
theorem surjective {q : Span.{u,v,w} A B} {P : q.Link → Prop} (w : Witness q P) :
    ∃ x : (BendComposition.admitted q P).Link, (forward x).endpoints = w.endpoints :=
  ⟨extract w,forward_inverse w⟩

-- [proof->req~span-family-correspondence~1]
theorem fiberwise_iff (q : Span.{u,v,w} A B) (P : q.Link → Prop) :
    ExtractionRespects q P ↔
      ∀ a, Function.Injective ((BendComposition.admitted q P).toFamily.eval a) :=
  ⟨fun h => (Span.jointlyInjective_iff_fiberwise _).mp (respects_injective h),
   fun h => injective_respects ((Span.jointlyInjective_iff_fiberwise _).mpr h)⟩

def rawRelation (A : Type u) (B : Type v) : Span A B where
  Link := A × B
  source := Prod.fst
  target := Prod.snd

-- [proof->req~span-set-valuedness~1]
def relationExact (R : A → B → Prop) :
    Span.Iso (BendComposition.admitted (rawRelation A B) (fun p => R p.1 p.2)) (Span.ofRelation R) :=
  Span.Iso.refl _

namespace Fixture

abbrev parallel := BendComposition.Fixture.parallel
abbrev All (_x : Bool) : Prop := True

def parallelWitness (b : Bool) : Witness parallel All := forward ⟨b,trivial⟩
def candidate (w : Witness parallel All) : Bool := (extract w).val

-- [proof->req~span-examples~1]
theorem no_parallel (e : CanonicalIso parallel All) : False := by
  exact Bool.false_ne_true (congrArg Subtype.val
    (e.inverse_respects (parallelWitness false) (parallelWitness true) rfl))

abbrev pathsRaw := BendComposition.rawPairs BendComposition.Fixture.incoming BendComposition.Fixture.outgoing
abbrev pathsP := BendComposition.pairAdmission BendComposition.Fixture.incoming BendComposition.Fixture.outgoing
  (fun _ => True) (fun _ => True)

def pathWitness (b : Bool) : Witness pathsRaw pathsP := forward ⟨(b,b),trivial,trivial,rfl⟩

-- [proof->req~span-examples~1]
theorem no_two_paths (e : CanonicalIso pathsRaw pathsP) : False := by
  exact Bool.false_ne_true (congrArg (fun x => x.val.1)
    (e.inverse_respects (pathWitness false) (pathWitness true) rfl))

-- [proof->req~span-examples~1]
theorem subsetIso : CanonicalIso parallel (fun b => b = false) := ⟨injective_respects (by
  intro x y _
  exact Subtype.ext (x.property.trans y.property.symm))⟩

-- [proof->req~span-examples~1]
theorem infiniteIso : CanonicalIso (Span.identity Nat) (fun _ => True) := ⟨injective_respects (by
  intro x y he
  exact Subtype.ext (congrArg Prod.fst he))⟩

theorem empty_relation : ¬ (Span.ofRelation (fun (_ : Unit) (_ : Unit) => False)).red () () := by
  rw [Span.red_ofRelation]
  exact id

def observations : List Nat :=
  [BendSpan.Fixture.tag (candidate (parallelWitness false)),
   BendSpan.Fixture.tag (candidate (parallelWitness true)),
   (extract (forward (q := Span.identity Nat) (P := fun _ => True) ⟨(5 : Nat),trivial⟩)).val,
   BendSpan.Fixture.tag (extract (forward (q := parallel) (P := fun b => b = false) ⟨false,rfl⟩)).val]

end Fixture

end DPGraph.BendRelation
