module

public import DPGraph.BendComposition

/-!
# Support carriers and semantic link identity

SoSyM B.1–B.2.1 and the adopted Q1 correction. A support is evidence that a
link exists; its key is the link identity. The mathematical head is the image of
the key map, so duplicate supports and matching certificates add no links.
Endpoint descent requires precisely that equal keys have equal endpoints.

Every ordinary span, arbitrary admitted subset and arbitrary relation has this
presentation. The correspondence does not claim a native conversion of arbitrary
affine Bend proof objects into copyable data, or a verified source translation.
-/

@[expose] public section

universe u v z w w' w'' i j
namespace DPGraph.BendSupport

variable {A : Type u} {B : Type v} {C : Type z}

-- [impl->req~span-representation~1]
structure Presentation (q : Span.{u,v,w} A B) (I : Type i) where
  key : q.Link → I
  source_respects : ∀ x y, key x = key y → q.source x = q.source y
  target_respects : ∀ x y, key x = key y → q.target x = q.target y

namespace Presentation

variable {q : Span.{u,v,w} A B} {I : Type i}

noncomputable def representative (p : Presentation q I) (x : { i // ∃ h, p.key h = i }) : q.Link :=
  Classical.choose x.property

theorem key_representative (p : Presentation q I) (x : { i // ∃ h, p.key h = i }) :
    p.key (p.representative x) = x.val := Classical.choose_spec x.property

-- [impl->req~span-representation~1]
noncomputable def toSpan (p : Presentation q I) : Span.{u,v,i} A B where
  Link := { i // ∃ h, p.key h = i }
  source x := q.source (p.representative x)
  target x := q.target (p.representative x)

def present (p : Presentation q I) (x : q.Link) : p.toSpan.Link :=
  ⟨p.key x,x,rfl⟩

-- [proof->req~span-representation~1]
theorem present_eq_iff (p : Presentation q I) (x y : q.Link) :
    p.present x = p.present y ↔ p.key x = p.key y :=
  ⟨congrArg Subtype.val,fun h => Subtype.ext h⟩

theorem source_present (p : Presentation q I) (x : q.Link) :
    p.toSpan.source (p.present x) = q.source x :=
  p.source_respects _ _ (p.key_representative (p.present x))

theorem target_present (p : Presentation q I) (x : q.Link) :
    p.toSpan.target (p.present x) = q.target x :=
  p.target_respects _ _ (p.key_representative (p.present x))

theorem present_surjective (p : Presentation q I) : Function.Surjective p.present := by
  intro x
  exact ⟨p.representative x,Subtype.ext (p.key_representative x)⟩

-- [proof->req~span-representation~1]
theorem red_eq (p : Presentation q I) : p.toSpan.red = q.red := by
  funext a b
  apply propext
  constructor
  · rintro ⟨x,hs,ht⟩
    exact ⟨p.representative x,hs,ht⟩
  · rintro ⟨x,hs,ht⟩
    exact ⟨p.present x,(p.source_present x).trans hs,(p.target_present x).trans ht⟩

/-- The native predicate compares semantic keys, not native support records. -/
def Injective (p : Presentation q I) : Prop :=
  ∀ x y, q.source x = q.source y → q.target x = q.target y → p.key x = p.key y

-- [proof->req~span-set-valuedness~1]
theorem injective_exact (p : Presentation q I) : p.Injective ↔ p.toSpan.JointlyInjective := by
  constructor
  · intro h x y he
    apply Subtype.ext
    exact (p.key_representative x).symm.trans
      ((h _ _ (congrArg Prod.fst he) (congrArg Prod.snd he)).trans (p.key_representative y))
  · intro h x y hs ht
    apply (p.present_eq_iff x y).mp
    apply h
    exact Prod.ext ((p.source_present x).trans (hs.trans (p.source_present y).symm))
      ((p.target_present x).trans (ht.trans (p.target_present y).symm))

/-- An injective key presentation also identifies its support carrier directly. -/
noncomputable def isoOfKeyInjective (p : Presentation q I) (h : Function.Injective p.key) :
    Span.Iso p.toSpan q where
  equiv :=
    { toFun := p.representative
      invFun := p.present
      left_inv x := Subtype.ext (p.key_representative x)
      right_inv x := h (p.key_representative (p.present x)) }
  source_eq _ := rfl
  target_eq _ := rfl

end Presentation

/-- Fully admitted spans retain their original link identity. -/
def raw (q : Span.{u,v,w} A B) : Presentation q q.Link where
  key := id
  source_respects _ _ h := congrArg q.source h
  target_respects _ _ h := congrArg q.target h

-- [proof->req~span-representation~1]
noncomputable def rawIso (q : Span.{u,v,w} A B) : Span.Iso (raw q).toSpan q :=
  (raw q).isoOfKeyInjective (fun _ _ h => h)

/-- Every mathematical admitted head has supports, including arbitrary subsets. -/
-- [proof->req~span-representation~1]
def admitted (q : Span.{u,v,w} A B) (P : q.Link → Prop) :
    Presentation (BendComposition.admitted q P) q.Link where
  key := Subtype.val
  source_respects _ _ h := congrArg q.source h
  target_respects _ _ h := congrArg q.target h

-- [proof->req~span-representation~1]
noncomputable def admittedIso (q : Span.{u,v,w} A B) (P : q.Link → Prop) :
    Span.Iso (admitted q P).toSpan (BendComposition.admitted q P) :=
  (admitted q P).isoOfKeyInjective Subtype.val_injective

/-- No finite support inventory or decision procedure for R is needed. -/
-- [impl->req~span-set-valuedness~1]
def relation (R : A → B → Prop) : Presentation (Span.ofRelation R) (A × B) where
  key := Subtype.val
  source_respects _ _ h := congrArg Prod.fst h
  target_respects _ _ h := congrArg Prod.snd h

-- [proof->req~span-set-valuedness~1]
noncomputable def relationIso (R : A → B → Prop) :
    Span.Iso (relation R).toSpan (Span.ofRelation R) :=
  (relation R).isoOfKeyInjective Subtype.val_injective

theorem relation_red (R : A → B → Prop) : (relation R).toSpan.red = R :=
  (relation R).red_eq.trans (Span.red_ofRelation R)

/-- A relation presented by arbitrary supports identifies exactly equal endpoint pairs. -/
-- [impl->req~span-set-valuedness~1]
def relational (q : Span.{u,v,w} A B) : Presentation q (A × B) where
  key x := (q.source x,q.target x)
  source_respects _ _ h := congrArg Prod.fst h
  target_respects _ _ h := congrArg Prod.snd h

-- [proof->req~span-set-valuedness~1]
theorem relational_injective (q : Span.{u,v,w} A B) : (relational q).Injective :=
  fun _ _ hs ht => Prod.ext hs ht

-- [proof->req~span-set-valuedness~1]
noncomputable def relationalIso (q : Span.{u,v,w} A B) :
    Span.Iso (relational q).toSpan (Span.ofRelation q.red) := by
  have e := (relational q).toSpan.relationIso
    ((relational q).injective_exact.mp (relational_injective q))
  simpa only [(relational q).red_eq] using e

/-- Native unique-path evidence is exactly ordinary unique-intermediate membership. -/
def UniquePaths (q : Span.{u,v,w} A B) (r : Span.{v,z,w'} B C) : Prop :=
  ∀ h h' k k', q.target h = r.source k → q.target h' = r.source k' →
    q.source h = q.source h' → r.target k = r.target k' → q.target h = q.target h'

-- [proof->req~span-relation-composition~1]
theorem uniquePaths_exact (q : Span.{u,v,w} A B) (r : Span.{v,z,w'} B C) :
    UniquePaths q r ↔ UniqueIntermediate q.red r.red := by
  constructor
  · intro h a c b b' hab hbc hab' hb'c
    rcases hab with ⟨l,hs,ht⟩
    rcases hbc with ⟨m,hs2,ht2⟩
    rcases hab' with ⟨l',hs',ht'⟩
    rcases hb'c with ⟨m',hs2',ht2'⟩
    exact ht.symm.trans ((h l l' m m' (ht.trans hs2.symm) (ht'.trans hs2'.symm)
      (hs.trans hs'.symm) (ht2.trans ht2'.symm)).trans ht')
  · intro h l l' m m' hm hm' hs ht
    exact h ⟨l,rfl,rfl⟩ ⟨m,hm.symm,rfl⟩ ⟨l',hs.symm,rfl⟩ ⟨m',hm'.symm,ht.symm⟩

namespace Presentation

variable {q : Span.{u,v,w} A B} {r : Span.{v,z,w'} B C} {I : Type i} {J : Type j}

-- [impl->req~span-composition~1]
def comp (p : Presentation q I) (s : Presentation r J) : Presentation (q.comp r) (I × J) where
  key x := (p.key x.val.1,s.key x.val.2)
  source_respects _ _ he := p.source_respects _ _ (congrArg Prod.fst he)
  target_respects _ _ he := s.target_respects _ _ (congrArg Prod.snd he)

-- [proof->req~span-composition~1]
theorem comp_identity_exact (p : Presentation q I) (s : Presentation r J) (x y : (q.comp r).Link) :
    (p.comp s).present x = (p.comp s).present y ↔
      p.present x.val.1 = p.present y.val.1 ∧ s.present x.val.2 = s.present y.val.2 := by
  constructor
  · intro h
    have he := ((p.comp s).present_eq_iff x y).mp h
    exact ⟨(p.present_eq_iff _ _).mpr (congrArg Prod.fst he),
      (s.present_eq_iff _ _).mpr (congrArg Prod.snd he)⟩
  · rintro ⟨hp,hs⟩
    apply ((p.comp s).present_eq_iff x y).mpr
    exact Prod.ext ((p.present_eq_iff _ _).mp hp) ((s.present_eq_iff _ _).mp hs)

def mapPath (p : Presentation q I) (s : Presentation r J) (x : (q.comp r).Link) :
    (p.toSpan.comp s.toSpan).Link :=
  ⟨(p.present x.val.1,s.present x.val.2),
    (p.target_present _).trans (x.property.trans (s.source_present _).symm)⟩

theorem mapPath_eq_iff (p : Presentation q I) (s : Presentation r J) (x y : (q.comp r).Link) :
    p.mapPath s x = p.mapPath s y ↔ (p.comp s).key x = (p.comp s).key y := by
  constructor
  · intro h
    exact congrArg (fun z => (z.val.1.val,z.val.2.val)) h
  · intro h
    apply Subtype.ext
    exact Prod.ext (Subtype.ext (congrArg Prod.fst h)) (Subtype.ext (congrArg Prod.snd h))

theorem mapPath_surjective (p : Presentation q I) (s : Presentation r J) :
    Function.Surjective (p.mapPath s) := by
  intro z
  let x : (q.comp r).Link := ⟨(p.representative z.val.1,s.representative z.val.2),z.property⟩
  refine ⟨x,Subtype.ext ?_⟩
  exact Prod.ext (Subtype.ext (p.key_representative z.val.1)) (Subtype.ext (s.key_representative z.val.2))

/-- Pullback support keys give exactly ordinary pullback links after descent. -/
-- [proof->req~span-composition~1]
noncomputable def compositionIso (p : Presentation q I) (s : Presentation r J) :
    Span.Iso (p.comp s).toSpan (p.toSpan.comp s.toSpan) where
  equiv := Equiv.ofBijective (fun x => p.mapPath s ((p.comp s).representative x)) (by
    constructor
    · intro x y he
      apply Subtype.ext
      exact ((p.comp s).key_representative x).symm.trans
        (((p.mapPath_eq_iff s _ _).mp he).trans ((p.comp s).key_representative y))
    · intro y
      obtain ⟨x,hx⟩ := p.mapPath_surjective s y
      refine ⟨(p.comp s).present x,?_⟩
      exact ((p.mapPath_eq_iff s _ _).mpr ((p.comp s).key_representative ((p.comp s).present x))).trans hx)
  source_eq x := p.source_present _
  target_eq x := s.target_present _

-- [proof->req~span-relation-composition~1]
theorem comp_red (p : Presentation q I) (s : Presentation r J) :
    (p.comp s).toSpan.red = relationComp p.toSpan.red s.toSpan.red :=
  (p.compositionIso s).red_eq.trans (Span.red_comp _ _)

theorem unique_exact (p : Presentation q I) (s : Presentation r J) :
    UniquePaths q r ↔ UniqueIntermediate p.toSpan.red s.toSpan.red := by
  rw [p.red_eq,s.red_eq]
  exact uniquePaths_exact q r

-- [proof->req~span-relation-composition~1]
theorem comp_injective_iff (p : Presentation q I) (s : Presentation r J)
    (hp : p.Injective) (hs : s.Injective) :
    (p.comp s).Injective ↔ UniquePaths q r := by
  constructor
  · intro h
    have hc := Span.jointlyInjective_of_iso (p.compositionIso s).symm ((p.comp s).injective_exact.mp h)
    exact (p.unique_exact s).mpr ((Span.comp_jointlyInjective_iff_uniqueIntermediate
      p.toSpan s.toSpan (p.injective_exact.mp hp) (s.injective_exact.mp hs)).mp hc)
  · intro h
    apply (p.comp s).injective_exact.mpr
    apply Span.jointlyInjective_of_iso (p.compositionIso s)
    exact (Span.comp_jointlyInjective_iff_uniqueIntermediate
      p.toSpan s.toSpan (p.injective_exact.mp hp) (s.injective_exact.mp hs)).mpr ((p.unique_exact s).mp h)

end Presentation
end DPGraph.BendSupport
