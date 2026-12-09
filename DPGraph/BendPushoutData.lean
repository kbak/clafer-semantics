module

public import DPGraph.BendRestriction
public import DPGraph.Pushout.Basic

/-!
# Declaration banks and carrier cocones

Derived from SoSyM B.4 Definitions 9–10 and the abstract B.5 reduct.
An arbitrary indexed bank presents exactly a set of complete declarations.
Indices can repeat a declaration; membership keeps its symbol and every
vertex/edge action. Native validity consumers receive independent live evidence
about fixed maps. The correspondence below proves that this packaging adds no
semantic assumption. No finiteness, injectivity, decidability or inference
closure is required. A carrier cocone is data, not a universal property.

This models the native representation mathematically over independent universes;
it is not a verified source translation or a new Clafer gluing policy.
-/

@[expose] public section

universe s av ae v e w f z h j k

namespace DPGraph.BendPushoutData

open CategoryTheory BendMorphism

variable {S : Type s} {A : S → Graph.{av,ae}}
  {G : Graph.{v,e}} {H : Graph.{w,f}} {K : Graph.{z,h}}
  {J : S → Type j} {L : S → Type k}

-- [impl->req~dpgraph-pushout-data~1]
structure Bank (A : S → Graph.{av,ae}) (G : Graph.{v,e}) (J : S → Type j) where
  code : (p : S) → J p → Code (A p) G
  valid : ∀ p i, (code p i).Valid

namespace Bank

def map (b : Bank A G J) (p : S) (i : J p) : Map (A p) G := ⟨b.code p i,b.valid p i⟩

-- [impl->req~dpgraph-pushout-data~1]
def Member (b : Bank A G J) (p : S) (c : Code (A p) G) : Prop :=
  ∃ i, (b.code p i).Same c

-- [proof->req~dpgraph-pushout-data~1]
theorem member_exact (b : Bank A G J) (p : S) (c : Code (A p) G) :
    b.Member p c ↔ ∃ i, b.code p i = c := by
  simp only [Member,Code.same_iff_eq]

-- [proof->req~dpgraph-pushout-data~1]
theorem member_valid (b : Bank A G J) {p : S} {c : Code (A p) G} (h : b.Member p c) : c.Valid := by
  obtain ⟨i,he⟩ := (b.member_exact p c).mp h
  exact he ▸ b.valid p i

-- [proof->req~dpgraph-pushout-data~1]
theorem member_respects (b : Bank A G J) {p : S} {c d : Code (A p) G} (h : c.Same d) :
    b.Member p c ↔ b.Member p d := by rw [(Code.same_iff_eq _ _).mp h]

def meaning (b : Bank A G J) (p : S) : Set (Map (A p) G) := {m | b.Member p m.code}

abbrev obj (b : Bank A G J) : DPGraph (signatureOf A) := BendRestriction.diagramOf b.meaning

def formula (b : Bank A G J) (p : S) (i : J p) : Formula (signatureOf A) G.carrier :=
  ⟨p,(b.map p i).toPrefunctor⟩

-- [proof->req~dpgraph-pushout-data~1]
theorem declarations_exact (b : Bank A G J) (φ : Formula (signatureOf A) G.carrier) :
    φ ∈ b.obj.declarations ↔ ∃ i, (b.map φ.symbol i).toPrefunctor = φ.binding := by
  constructor
  · rintro ⟨m,hm,member⟩
    obtain ⟨i,hi⟩ := (b.member_exact φ.symbol m.code).mp member
    have he : b.map φ.symbol i = m := (Map.same_iff_eq _ _).mp ((Code.same_iff_eq _ _).mpr hi)
    exact ⟨i,he ▸ hm⟩
  · rintro ⟨i,hi⟩
    exact ⟨b.map φ.symbol i,hi,i,(Code.same_iff_eq _ _).mpr rfl⟩

-- [proof->req~dpgraph-pushout-data~1]
theorem formula_declared (b : Bank A G J) (p : S) (i : J p) : b.formula p i ∈ b.obj.declarations :=
  (b.declarations_exact _).mpr ⟨i,rfl⟩

/-- Native independent live queries express precisely the bank's validity. -/
def Live (code : (p : S) → J p → Code (A p) G) := ∀ p i, Code.Realization (code p i)

-- [proof->req~dpgraph-pushout-data~1]
theorem live_exact (code : (p : S) → J p → Code (A p) G) :
    Nonempty (Live code) ↔ ∀ p i, (code p i).Valid := by
  constructor
  · rintro ⟨live⟩ p i
    exact (Code.realization_iff_valid _).mp ⟨live p i⟩
  · intro valid
    exact ⟨fun p i => ⟨fun x => ⟨(code p i).vertex x,rfl⟩,
      fun x => ⟨(code p i).edge x,rfl,(valid p i).1 x,(valid p i).2 x⟩⟩⟩

/-- No enumeration is needed: a declaration itself can be its bank index. -/
def indexOf (P : Set (Formula (signatureOf A) G.carrier)) (p : S) :=
  {m : Map (A p) G // (⟨p,m.toPrefunctor⟩ : Formula (signatureOf A) G.carrier) ∈ P}

-- [impl->req~dpgraph-pushout-data~1]
def ofSet (P : Set (Formula (signatureOf A) G.carrier)) : Bank A G (indexOf P) where
  code _ i := i.val.code
  valid _ i := i.val.valid

-- [proof->req~dpgraph-pushout-data~1]
theorem ofSet_exact (P : Set (Formula (signatureOf A) G.carrier)) : (ofSet P).obj.declarations = P := by
  ext φ
  rw [declarations_exact]
  constructor
  · rintro ⟨i,hi⟩
    have he : (⟨φ.symbol,i.val.toPrefunctor⟩ : Formula (signatureOf A) G.carrier) = φ := by
      cases φ
      exact congrArg (Formula.mk _) hi
    exact he ▸ i.property
  · intro hφ
    refine ⟨⟨Map.fromPrefunctor φ.binding,?_⟩,Map.to_from _⟩
    change (⟨φ.symbol,(Map.fromPrefunctor (G := A φ.symbol) (H := G) φ.binding).toPrefunctor⟩ : Formula (signatureOf A) G.carrier) ∈ P
    have he : (⟨φ.symbol,(Map.fromPrefunctor (G := A φ.symbol) (H := G) φ.binding).toPrefunctor⟩ : Formula (signatureOf A) G.carrier) = φ :=
      congrArg (Formula.mk φ.symbol) (Map.to_from (G := A φ.symbol) (H := G) φ.binding)
    exact he.symm ▸ hφ

-- [impl->req~formula-translation~1]
def translate (b : Bank A G J) (m : Map G H) : Bank A H J where
  code p i := (b.code p i).comp m.code
  valid p i := ((b.map p i).comp m).valid

-- [proof->req~formula-translation~1]
theorem translate_map (b : Bank A G J) (m : Map G H) (p : S) (i : J p) :
    (b.translate m).map p i = (b.map p i).comp m := rfl

-- [proof->req~formula-translation~1]
theorem translate_formula (b : Bank A G J) (m : Map G H) (p : S) (i : J p) :
    (b.translate m).formula p i = (b.formula p i).translate m.toPrefunctor := rfl

-- [proof->req~dpgraph-pushout-data~1]
theorem translate_declarations (b : Bank A G J) (m : Map G H) :
    (b.translate m).obj.declarations = (fun φ => φ.translate m.toPrefunctor) '' b.obj.declarations := by
  ext φ
  rw [declarations_exact]
  constructor
  · rintro ⟨i,hi⟩
    refine ⟨b.formula φ.symbol i,b.formula_declared _ _,?_⟩
    cases φ
    exact congrArg (Formula.mk _) hi
  · rintro ⟨ψ,hψ,rfl⟩
    obtain ⟨i,hi⟩ := (b.declarations_exact ψ).mp hψ
    exact ⟨i,congrArg (fun d => d.comp m.toPrefunctor) hi⟩

-- [impl->req~dpgraph-pushout-data~1]
def union (left : Bank A G J) (right : Bank A G L) : Bank A G (fun p => J p ⊕ L p) where
  code p := Sum.elim (left.code p) (right.code p)
  valid p i := by cases i with
    | inl i => exact left.valid p i
    | inr i => exact right.valid p i

-- [proof->req~dpgraph-pushout-data~1]
theorem union_member (left : Bank A G J) (right : Bank A G L) (p : S) (c : Code (A p) G) :
    (left.union right).Member p c ↔ left.Member p c ∨ right.Member p c := by
  constructor
  · rintro ⟨i,hi⟩
    cases i with
    | inl i => exact Or.inl ⟨i,hi⟩
    | inr i => exact Or.inr ⟨i,hi⟩
  · rintro (⟨i,hi⟩ | ⟨i,hi⟩)
    · exact ⟨Sum.inl i,hi⟩
    · exact ⟨Sum.inr i,hi⟩

-- [proof->req~dpgraph-pushout-data~1]
theorem union_declarations (left : Bank A G J) (right : Bank A G L) :
    (left.union right).obj.declarations = left.obj.declarations ∪ right.obj.declarations := by
  ext φ
  rw [Set.mem_union,declarations_exact,declarations_exact,declarations_exact]
  constructor
  · rintro ⟨i,hi⟩
    cases i with
    | inl i => exact Or.inl ⟨i,hi⟩
    | inr i => exact Or.inr ⟨i,hi⟩
  · rintro (⟨i,hi⟩ | ⟨i,hi⟩)
    · exact ⟨Sum.inl i,hi⟩
    · exact ⟨Sum.inr i,hi⟩

end Bank

section Cocones

variable {X Y Z W : Graph.{v,e}}
  {M : S → Type z} (left : Bank A Y J) (right : Bank A Z L)

-- [impl->req~dpgraph-pushout-data~1]
abbrev unionObj (l : Map Y W) (r : Map Z W) : DPGraph (signatureOf A) :=
  ((left.translate l).union (right.translate r)).obj

-- [proof->req~dpgraph-pushout-data~1]
theorem unionObj_declarations (l : Map Y W) (r : Map Z W) :
    (unionObj left right l r).declarations =
      (fun φ => φ.translate l.toPrefunctor) '' left.obj.declarations ∪
      (fun φ => φ.translate r.toPrefunctor) '' right.obj.declarations := by
  rw [Bank.union_declarations,Bank.translate_declarations,Bank.translate_declarations]

-- [impl->req~dpgraph-pushout-data~1]
def inl (l : Map Y W) (r : Map Z W) : Hom left.obj (unionObj left right l r) where
  toPrefunctor := l.toPrefunctor
  preserves := by
    intro φ hφ
    rw [unionObj_declarations]
    exact Or.inl ⟨φ,hφ,rfl⟩

-- [impl->req~dpgraph-pushout-data~1]
def inr (l : Map Y W) (r : Map Z W) : Hom right.obj (unionObj left right l r) where
  toPrefunctor := r.toPrefunctor
  preserves := by
    intro φ hφ
    rw [unionObj_declarations]
    exact Or.inr ⟨φ,hφ,rfl⟩

variable {left right} (common : Bank A X M)
  (F : Hom common.obj left.obj) (D : Hom common.obj right.obj)

/-- Native cocone data includes exactly a point, certified legs and a full square. -/
-- [impl->req~dpgraph-pushout-data~1]
structure CarrierCocone where
  point : Graph.{v,e}
  leftMap : Map Y point
  rightMap : Map Z point
  commutes : ((Map.fromPrefunctor F.toPrefunctor).comp leftMap).Same
    ((Map.fromPrefunctor D.toPrefunctor).comp rightMap)

namespace CarrierCocone

variable {common F D}

-- [proof->req~dpgraph-pushout-data~1]
theorem square (c : CarrierCocone common F D) :
    F.toPrefunctor.comp c.leftMap.toPrefunctor = D.toPrefunctor.comp c.rightMap.toPrefunctor := by
  have he := (Map.same_iff_prefunctor _ _).mp c.commutes
  simpa only [Map.to_comp,Map.to_from] using he

-- [impl->req~dpgraph-pushout-data~1]
def toCarrierCocone (c : CarrierCocone common F D) : Pushout.CarrierCocone F D :=
  CategoryTheory.Limits.PushoutCocone.mk c.leftMap.toPrefunctor c.rightMap.toPrefunctor c.square

-- [proof->req~dpgraph-pushout-data~1]
theorem obj_exact (c : CarrierCocone common F D) :
    unionObj left right c.leftMap c.rightMap = Pushout.obj F D c.toCarrierCocone :=
  congrArg (fun declarations => (⟨c.point.carrier,declarations⟩ : DPGraph (signatureOf A)))
    (unionObj_declarations left right c.leftMap c.rightMap)

-- [proof->req~dpgraph-pushout-data~1]
theorem injections_commute (c : CarrierCocone common F D) :
    F.comp (inl left right c.leftMap c.rightMap) = D.comp (inr left right c.leftMap c.rightMap) := by
  apply Hom.ext
  exact c.square

-- [impl->req~dpgraph-pushout-data~1]
def cocone (c : CarrierCocone common F D) :
    CategoryTheory.Limits.PushoutCocone (C := DPGraph (signatureOf A)) F D :=
  CategoryTheory.Limits.PushoutCocone.mk
    (inl left right c.leftMap c.rightMap) (inr left right c.leftMap c.rightMap) c.injections_commute

end CarrierCocone

end Cocones

/-- Separate consumers receive certificates of the same leg, not different maps. -/
structure LegEvidence (c : Code G H) where
  retained : Code.Realization c
  translated : Code.Realization c

-- [proof->req~dpgraph-pushout-data~1]
theorem legEvidence_exact (c : Code G H) : Nonempty (LegEvidence c) ↔ c.Valid := by
  constructor
  · rintro ⟨h⟩
    exact (Code.realization_iff_valid c).mp ⟨h.retained⟩
  · intro hc
    obtain ⟨h⟩ := (Code.realization_iff_valid c).mpr hc
    exact ⟨h,h⟩

/-- Realization without incidence is the extra input to native composition congruence. -/
structure LiveCode (c : Code G H) where
  vertex : ∀ x, {y // y = c.vertex x}
  edge : ∀ x, {y // y = c.edge x}

-- [proof->req~dpgraph-pushout-data~1]
def liveCode (c : Code G H) : LiveCode c :=
  ⟨fun x => ⟨c.vertex x,rfl⟩,fun x => ⟨c.edge x,rfl⟩⟩

/-- Every mathematical signature supplies the existing native arity descriptor evidence. -/
def SignatureEvidence (A : S → Graph.{av,ae}) := ∀ p, {g : Graph.{av,ae} // g = A p}

-- [proof->req~dpgraph-pushout-data~1]
def signatureEvidence (A : S → Graph.{av,ae}) : SignatureEvidence A := fun p => ⟨A p,rfl⟩

-- [proof->req~dpgraph-pushout-data~1]
theorem signatureEvidence_pair (A : S → Graph.{av,ae}) :
    Nonempty (SignatureEvidence A × SignatureEvidence A) := ⟨signatureEvidence A,signatureEvidence A⟩

section Models

variable {X Y Z : Graph.{v,e}} {Ω : Graph.{w,f}} {M : S → Type z}
  (common : Bank A X M) (left : Bank A Y J) (right : Bank A Z L)
  (F : Hom common.obj left.obj) (D : Hom common.obj right.obj)
  (I : Interpretation (signatureOf A) Ω.carrier)

/-- The native compatibility test compares every action of the restricted maps. -/
-- [impl->req~dpgraph-pushout-data~1]
def Compatible (l : BendRestriction.Model I left.meaning) (r : BendRestriction.Model I right.meaning) : Prop :=
  ((Map.fromPrefunctor F.toPrefunctor).comp l.val).Same
    ((Map.fromPrefunctor D.toPrefunctor).comp r.val)

-- [proof->req~dpgraph-pushout-data~1]
theorem compatible_exact (l : BendRestriction.Model I left.meaning) (r : BendRestriction.Model I right.meaning) :
    Compatible common left right F D I l r ↔
      I.reduct F (BendRestriction.toModel l) = I.reduct D (BendRestriction.toModel r) := by
  change ((Map.fromPrefunctor F.toPrefunctor).comp l.val).Same
    ((Map.fromPrefunctor D.toPrefunctor).comp r.val) ↔ _
  rw [Map.same_iff_prefunctor,Map.to_comp,Map.to_comp,Map.to_from,Map.to_from]
  exact ⟨fun h => Subtype.ext h,fun h => congrArg Subtype.val h⟩

-- [impl->req~dpgraph-pushout-data~1]
def CompatibleModels :=
  {p : BendRestriction.Model I left.meaning × BendRestriction.Model I right.meaning //
    Compatible common left right F D I p.1 p.2}

def toCompatible (p : CompatibleModels common left right F D I) : Pushout.CompatibleModels I F D :=
  ⟨(BendRestriction.toModel p.val.1,BendRestriction.toModel p.val.2),
    (compatible_exact common left right F D I p.val.1 p.val.2).mp p.property⟩

def fromCompatible (p : Pushout.CompatibleModels I F D) : CompatibleModels common left right F D I :=
  ⟨(BendRestriction.fromModel p.val.1,BendRestriction.fromModel p.val.2),
    (compatible_exact common left right F D I _ _).mpr (by
      have hl : BendRestriction.toModel (BendRestriction.fromModel p.val.1) = p.val.1 :=
        BendRestriction.modelEquivalence.right_inv p.val.1
      have hr : BendRestriction.toModel (BendRestriction.fromModel p.val.2) = p.val.2 :=
        BendRestriction.modelEquivalence.right_inv p.val.2
      exact (congrArg (I.reduct F) hl).trans (p.property.trans (congrArg (I.reduct D) hr).symm))⟩

-- [proof->req~dpgraph-pushout-data~1]
def compatibleEquivalence : CompatibleModels common left right F D I ≃ Pushout.CompatibleModels I F D where
  toFun := toCompatible common left right F D I
  invFun := fromCompatible common left right F D I
  left_inv p := by
    apply Subtype.ext
    exact Prod.ext (BendRestriction.modelEquivalence.left_inv p.val.1)
      (BendRestriction.modelEquivalence.left_inv p.val.2)
  right_inv p := by
    apply Subtype.ext
    exact Prod.ext (BendRestriction.modelEquivalence.right_inv p.val.1)
      (BendRestriction.modelEquivalence.right_inv p.val.2)

/-- Native Models.restrict returns these actual whole models, retaining their full equality. -/
-- [proof->req~dpgraph-pushout-data~1]
def restrictCompatible (p : CompatibleModels common left right F D I) :
    {pair : I.Model common.obj × I.Model common.obj // pair.1 = pair.2} :=
  ⟨(I.reduct F (BendRestriction.toModel p.val.1),I.reduct D (BendRestriction.toModel p.val.2)),
    (compatible_exact common left right F D I _ _).mp p.property⟩

-- [proof->req~dpgraph-model-reduct~1]
theorem restricted_left_action (p : CompatibleModels common left right F D I) :
    (restrictCompatible common left right F D I p).val.1.val =
      F.toPrefunctor.comp p.val.1.val.toPrefunctor := rfl

-- [proof->req~dpgraph-model-reduct~1]
theorem restricted_right_action (p : CompatibleModels common left right F D I) :
    (restrictCompatible common left right F D I p).val.2.val =
      D.toPrefunctor.comp p.val.2.val.toPrefunctor := rfl

end Models

end DPGraph.BendPushoutData
