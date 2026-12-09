module

public import FormalCD.Signature
public import DPGraph.BendPredicateSignature
public import DPGraph.BendPushoutData

/-!
# Compatible vocabulary presentations

SoSyM Appendix 2 Definitions 7–8 and the adopted compatible-vocabulary contract.
A vocabulary fixes its symbol inclusion and both complete arity maps. Native
certificates supply actual included symbols, endpoints and map actions for the
same descriptions. Equality lifting records the particular included-symbol
path, so dependent formula transport uses no native proof-irrelevance axiom.
For ordinary set-based signatures this certificate is exactly injectivity; every
ordinary `FormalCD.Vocabulary` supplies it using Lean's existing proof equality.

All mathematical symbol, arity, carrier and semantic universes remain independent.
Native Bend retains its established single-universe interface. This correspondence
models the representation and is not a verified translation of Bend source.
-/

@[expose] public section

universe s av ae v e w f ov oe x
namespace FormalCD.BendVocabulary
open CategoryTheory DPGraph DPGraph.BendMorphism

variable {S : Type s} {A : S → Graph.{av,ae}} {G : Graph.{v,e}} {H : Graph.{w,f}}

/-- The particular target equality is retained, not replaced by an unrelated proof. -/
structure Reflected {X : Type*} {Y : Type*} (f : X → Y) (a b : X) (h : f a = f b) where
  path : a = b
  coherent : congrArg f path = h

def Reflect {X : Type*} {Y : Type*} (f : X → Y) := ∀ a b h, Reflected f a b h

-- [proof->req~formalcd-signature-extension~1]
theorem reflect_exact {X : Type*} {Y : Type*} (f : X → Y) :
    Nonempty (Reflect f) ↔ Function.Injective f := by
  constructor
  · rintro ⟨r⟩ a b h
    exact (r a b h).path
  · intro h
    exact ⟨fun a b eq => ⟨h eq,Subsingleton.elim _ _⟩⟩

-- [impl->req~formalcd-signature-extension~1]
structure Description (S : Type s) (A : S → Graph.{av,ae}) where
  includeSymbol : Predicates.Symbol → S
  project : ∀ p, Code (A (includeSymbol p)) (DPGraph.BendPredicateSignature.arity p)
  lift : ∀ p, Code (DPGraph.BendPredicateSignature.arity p) (A (includeSymbol p))

namespace Description
variable (d : Description S A)

structure Valid : Prop where
  injective : Function.Injective d.includeSymbol
  project_valid : ∀ p, (d.project p).Valid
  lift_valid : ∀ p, (d.lift p).Valid
  lift_project : ∀ p, ((d.lift p).comp (d.project p)).Same (Code.id (DPGraph.BendPredicateSignature.arity p))
  project_lift : ∀ p, ((d.project p).comp (d.lift p)).Same (Code.id (A (d.includeSymbol p)))

structure At (p : Predicates.Symbol) where
  arity : {g : Graph.{av,ae} // g = A (d.includeSymbol p)}
  project : Code.Realization (d.project p)
  lift : Code.Realization (d.lift p)
  lift_project : ((d.lift p).comp (d.project p)).Same (Code.id (DPGraph.BendPredicateSignature.arity p))
  project_lift : ((d.project p).comp (d.lift p)).Same (Code.id (A (d.includeSymbol p)))

structure Live where
  symbols : ∀ p, {q // q = d.includeSymbol p}
  injective : Reflect d.includeSymbol
  arities : ∀ p, At d p

-- [proof->req~formalcd-signature-extension~1]
theorem live_exact : Nonempty (Live d) ↔ Valid d := by
  constructor
  · rintro ⟨r⟩
    exact ⟨(reflect_exact _).mp ⟨r.injective⟩,
      fun p => (Code.realization_iff_valid _).mp ⟨(r.arities p).project⟩,
      fun p => (Code.realization_iff_valid _).mp ⟨(r.arities p).lift⟩,
      fun p => (r.arities p).lift_project,fun p => (r.arities p).project_lift⟩
  · intro h
    classical
    exact ⟨⟨fun p => ⟨d.includeSymbol p,rfl⟩,
      Classical.choice ((reflect_exact _).mpr h.injective),fun p =>
        ⟨⟨A (d.includeSymbol p),rfl⟩,
          Classical.choice ((Code.realization_iff_valid _).mpr (h.project_valid p)),
          Classical.choice ((Code.realization_iff_valid _).mpr (h.lift_valid p)),
          h.lift_project p,h.project_lift p⟩⟩⟩

variable (valid : Valid d)

def projectMap (p : Predicates.Symbol) : Map (A (d.includeSymbol p)) (DPGraph.BendPredicateSignature.arity p) :=
  ⟨d.project p,valid.project_valid p⟩
def liftMap (p : Predicates.Symbol) : Map (DPGraph.BendPredicateSignature.arity p) (A (d.includeSymbol p)) :=
  ⟨d.lift p,valid.lift_valid p⟩

-- [proof->req~formalcd-signature-extension~1]
theorem lift_project (p : Predicates.Symbol) :
    (d.liftMap valid p).comp (d.projectMap valid p) = Map.id (DPGraph.BendPredicateSignature.arity p) :=
  (Map.same_iff_eq _ _).mp (valid.lift_project p)

-- [proof->req~formalcd-signature-extension~1]
theorem project_lift (p : Predicates.Symbol) :
    (d.projectMap valid p).comp (d.liftMap valid p) = Map.id (A (d.includeSymbol p)) :=
  (Map.same_iff_eq _ _).mp (valid.project_lift p)

/-- Exact ordinary vocabulary, changing only the already-proved built-in arity presentation. -/
-- [impl->req~formalcd-signature-extension~1]
noncomputable def toVocabulary : FormalCD.Vocabulary where
  signature := ⟨S,fun p => (A p).carrier⟩
  builtin := ⟨d.includeSymbol,valid.injective⟩
  project p := (d.projectMap valid p).toPrefunctor.comp (DPGraph.BendPredicateSignature.toOriginal p)
  lift p := (DPGraph.BendPredicateSignature.fromOriginal p).comp (d.liftMap valid p).toPrefunctor
  lift_project p := by
    change Predicates.Symbol at p
    rw [Prefunctor.comp_assoc,← Prefunctor.comp_assoc (d.liftMap valid p).toPrefunctor,
      ← Map.to_comp,d.lift_project valid p,Map.to_id,Prefunctor.id_comp]
    exact DPGraph.BendPredicateSignature.original_roundtrip p
  project_lift p := by
    rw [Prefunctor.comp_assoc,← Prefunctor.comp_assoc (DPGraph.BendPredicateSignature.toOriginal p),
      DPGraph.BendPredicateSignature.native_roundtrip,Prefunctor.id_comp,← Map.to_comp,d.project_lift valid p,Map.to_id]
    rfl

-- [proof->req~formalcd-signature-extension~1]
theorem toVocabulary_symbol (p : Predicates.Symbol) : (d.toVocabulary valid).builtin p = d.includeSymbol p := rfl

end Description

-- [impl->req~formalcd-signature-extension~1]
structure FormulaCode (S : Type s) (A : S → Graph.{av,ae}) (G : Graph.{v,e}) where
  symbol : S
  binding : Code (A symbol) G

namespace FormulaCode

def castBinding {p q : S} (same : p = q) (b : Code (A p) G) : Code (A q) G := same ▸ b

def Same (f g : FormulaCode S A G) : Prop :=
  ∃ h : f.symbol = g.symbol, (castBinding h f.binding).Same g.binding

-- [proof->req~formalcd-signature-extension~1]
theorem same_exact (f g : FormulaCode S A G) : Same f g ↔ f = g := by
  constructor
  · rcases f with ⟨p,b⟩
    rcases g with ⟨q,c⟩
    rintro ⟨h,hb⟩
    cases h
    have he : b = c := (Code.same_iff_eq _ _).mp hb
    cases he
    rfl
  · rintro rfl
    exact ⟨rfl,(Code.same_iff_eq _ _).mpr rfl⟩

def Valid (f : FormulaCode S A G) : Prop := f.binding.Valid

abbrev Certified (S : Type s) (A : S → Graph.{av,ae}) (G : Graph.{v,e}) :=
  {f : FormulaCode S A G // f.Valid}

def toFormula (f : Certified S A G) : DPGraph.Formula (signatureOf A) G.carrier :=
  ⟨f.val.symbol,(⟨f.val.binding,f.property⟩ : Map (A f.val.symbol) G).toPrefunctor⟩

def fromFormula (f : DPGraph.Formula (signatureOf A) G.carrier) : Certified S A G :=
  ⟨⟨f.symbol,(Map.fromPrefunctor f.binding).code⟩,(Map.fromPrefunctor f.binding).valid⟩

-- [proof->req~formalcd-signature-extension~1]
theorem from_to (f : Certified S A G) : fromFormula (toFormula f) = f := by
  rcases f with ⟨⟨p,b⟩,h⟩
  rfl

-- [proof->req~formalcd-signature-extension~1]
theorem to_from (f : DPGraph.Formula (signatureOf A) G.carrier) : toFormula (fromFormula f) = f := by
  cases f with
  | mk p b => exact congrArg (DPGraph.Formula.mk p) (Map.to_from b)

def equivalence : Certified S A G ≃ DPGraph.Formula (signatureOf A) G.carrier :=
  ⟨toFormula,fromFormula,from_to,to_from⟩

-- [proof->req~formalcd-signature-extension~1]
theorem full_formula_exact (f g : Certified S A G) : Same f.val g.val ↔ toFormula f = toFormula g := by
  rw [same_exact]
  constructor
  · intro h
    exact congrArg toFormula (Subtype.ext h)
  · intro h
    exact congrArg Subtype.val (equivalence.injective h)

def translate (f : FormulaCode S A G) (map : Code G H) : FormulaCode S A H :=
  ⟨f.symbol,f.binding.comp map⟩

-- [proof->req~formula-translation~1]
theorem translate_valid (f : Certified S A G) (map : Map G H) : (translate f.val map.code).Valid :=
  ((⟨f.val.binding,f.property⟩ : Map (A f.val.symbol) G).comp map).valid

end FormulaCode

namespace Description
variable (d : Description S A) (valid : Valid d)

-- [impl->req~formalcd-signature-extension~1]
def embed (f : FormulaCode Predicates.Symbol DPGraph.BendPredicateSignature.arity G) : FormulaCode S A G :=
  ⟨d.includeSymbol f.symbol,(d.project f.symbol).comp f.binding⟩

include valid in
-- [proof->req~formalcd-signature-extension~1]
theorem embed_valid (f : FormulaCode.Certified Predicates.Symbol DPGraph.BendPredicateSignature.arity G) : (d.embed f.val).Valid :=
  ((d.projectMap valid f.val.symbol).comp (⟨f.val.binding,f.property⟩ : Map (DPGraph.BendPredicateSignature.arity f.val.symbol) G)).valid

def embedCertified (f : FormulaCode.Certified Predicates.Symbol DPGraph.BendPredicateSignature.arity G) : FormulaCode.Certified S A G :=
  ⟨d.embed f.val,d.embed_valid valid f⟩

noncomputable def builtinFormula (f : FormulaCode.Certified Predicates.Symbol DPGraph.BendPredicateSignature.arity G) :
    DPGraph.Formula Predicates.signature G.carrier :=
  DPGraph.BendPredicateSignature.formulaEquiv G ⟨f.val.symbol,⟨f.val.binding,f.property⟩⟩

-- [proof->req~formalcd-signature-extension~1]
theorem embed_correspondence (f : FormulaCode.Certified Predicates.Symbol DPGraph.BendPredicateSignature.arity G) :
    FormulaCode.toFormula (d.embedCertified valid f) = (d.toVocabulary valid).embed (builtinFormula f) := by
  rcases f with ⟨⟨p,b⟩,bv⟩
  change (DPGraph.Formula.mk (d.includeSymbol p) _ : DPGraph.Formula (signatureOf A) G.carrier) =
    DPGraph.Formula.mk (d.includeSymbol p) _
  apply congrArg (fun x : (A (d.includeSymbol p)).carrier ⥤q G.carrier =>
    (⟨d.includeSymbol p,x⟩ : DPGraph.Formula (signatureOf A) G.carrier))
  change (d.projectMap valid p).toPrefunctor.comp (Map.toPrefunctor ⟨b,bv⟩) =
    ((d.projectMap valid p).toPrefunctor.comp (DPGraph.BendPredicateSignature.toOriginal p)).comp
      ((DPGraph.BendPredicateSignature.fromOriginal p).comp (Map.toPrefunctor ⟨b,bv⟩))
  rw [Prefunctor.comp_assoc,← Prefunctor.comp_assoc (DPGraph.BendPredicateSignature.toOriginal p),DPGraph.BendPredicateSignature.native_roundtrip,Prefunctor.id_comp]

-- [proof->req~formula-translation~1]
theorem embed_translate (f : FormulaCode Predicates.Symbol DPGraph.BendPredicateSignature.arity G) (map : Code G H) :
    (d.embed (f.translate map)).Same ((d.embed f).translate map) := by
  apply (FormulaCode.same_exact _ _).mpr
  rfl

include valid in
-- [proof->req~formalcd-signature-extension~1]
theorem embed_injective : Function.Injective (d.embed (G := G)) := by
  rintro ⟨p,b⟩ ⟨q,c⟩ h
  have hs := valid.injective (congrArg FormulaCode.symbol h)
  cases hs
  have hb : (d.project p).comp b = (d.project p).comp c := by
    simpa only [embed,FormulaCode.mk.injEq,heq_eq_eq,true_and] using h
  have hc := congrArg (fun x => (d.lift p).comp x) hb
  have inv := (Code.same_iff_eq _ _).mp (valid.lift_project p)
  have he : b = c := by
    have vb := congrArg (fun x : Code (DPGraph.BendPredicateSignature.arity p) (DPGraph.BendPredicateSignature.arity p) => x.comp b) inv
    have vc := congrArg (fun x : Code (DPGraph.BendPredicateSignature.arity p) (DPGraph.BendPredicateSignature.arity p) => x.comp c) inv
    exact vb.symm.trans (hc.trans vc)
  exact congrArg (FormulaCode.mk p) he

include valid in
-- [proof->req~formalcd-signature-extension~1]
theorem embed_same_iff (f g : FormulaCode Predicates.Symbol DPGraph.BendPredicateSignature.arity G) :
    (d.embed f).Same (d.embed g) ↔ f.Same g := by
  rw [FormulaCode.same_exact,FormulaCode.same_exact]
  exact (d.embed_injective valid).eq_iff

/-- Actual native output records are compared by full formula equality. -/
structure Embedded (f : FormulaCode.Certified Predicates.Symbol DPGraph.BendPredicateSignature.arity G) where
  actual : FormulaCode.Certified S A G
  agrees : (d.embed f.val).Same actual.val

include valid in
-- [proof->req~formalcd-signature-extension~1]
theorem embedded_nonempty (f : FormulaCode.Certified Predicates.Symbol BendPredicateSignature.arity G) :
    Nonempty (d.Embedded f) :=
  ⟨⟨d.embedCertified valid f,(FormulaCode.same_exact _ _).mpr rfl⟩⟩

-- [proof->req~formalcd-signature-extension~1]
theorem embedded_action (f : FormulaCode.Certified Predicates.Symbol DPGraph.BendPredicateSignature.arity G) (result : d.Embedded f) :
    FormulaCode.toFormula result.actual = (d.toVocabulary valid).embed (builtinFormula f) := by
  have eq := (FormulaCode.same_exact _ _).mp result.agrees
  exact (congrArg FormulaCode.toFormula (Subtype.ext eq)).symm.trans (d.embed_correspondence valid f)

include valid in
-- [proof->req~formalcd-signature-extension~1]
theorem embedded_injective (f g : FormulaCode.Certified Predicates.Symbol DPGraph.BendPredicateSignature.arity G)
    (left : d.Embedded f) (right : d.Embedded g) (h : left.actual.val.Same right.actual.val) : f.val.Same g.val := by
  apply (d.embed_same_iff valid f.val g.val).mp
  apply (FormulaCode.same_exact _ _).mpr
  exact ((FormulaCode.same_exact _ _).mp left.agrees).trans
    (((FormulaCode.same_exact _ _).mp h).trans ((FormulaCode.same_exact _ _).mp right.agrees).symm)

end Description
/-- Flattened arities retain every vertex and endpoint-indexed arrow of the
original supported signature. The larger edge universe is the existing dependent
sum bound, not a resizing or finiteness hypothesis. -/
abbrev ordinaryArities (V : FormalCD.Vocabulary.{s,av,ae}) :=
  fun p : V.signature.Symbol => Graph.ofQuiver (V.signature.arity p)

-- [impl->req~formalcd-signature-extension~1]
noncomputable def ofVocabulary (V : FormalCD.Vocabulary.{s,av,ae}) :
    Description V.signature.Symbol (ordinaryArities V) where
  includeSymbol := V.builtin
  project p := (Map.fromPrefunctor
    ((Graph.toOriginal (V.signature.arity (V.builtin p))).comp
      ((V.project p).comp (BendPredicateSignature.fromOriginal p)))).code
  lift p := (Map.fromPrefunctor
    ((BendPredicateSignature.toOriginal p).comp
      ((V.lift p).comp (Graph.fromOriginal (V.signature.arity (V.builtin p)))))).code

-- [proof->req~formalcd-signature-extension~1]
theorem ofVocabulary_valid (V : FormalCD.Vocabulary.{s,av,ae}) : (ofVocabulary V).Valid := by
  refine ⟨V.builtin.injective,fun p => (Map.fromPrefunctor _).valid,
    fun p => (Map.fromPrefunctor _).valid,?_,?_⟩
  · intro p
    let lp := Map.fromPrefunctor ((BendPredicateSignature.toOriginal p).comp
      ((V.lift p).comp (Graph.fromOriginal (V.signature.arity (V.builtin p)))))
    let pp := Map.fromPrefunctor ((Graph.toOriginal (V.signature.arity (V.builtin p))).comp
      ((V.project p).comp (BendPredicateSignature.fromOriginal p)))
    change (lp.comp pp).Same (Map.id (BendPredicateSignature.arity p))
    apply (Map.same_iff_prefunctor _ _).mpr
    dsimp only [lp,pp]
    rw [Map.to_comp,Map.to_from,Map.to_from,Map.to_id]
    simp only [Prefunctor.comp_assoc]
    rw [← Prefunctor.comp_assoc (Graph.fromOriginal _),Graph.original_roundtrip,Prefunctor.id_comp]
    rw [← Prefunctor.comp_assoc (V.lift p)]
    erw [V.lift_project]
    rw [Prefunctor.id_comp]
    exact BendPredicateSignature.native_roundtrip p
  · intro p
    let lp := Map.fromPrefunctor ((BendPredicateSignature.toOriginal p).comp
      ((V.lift p).comp (Graph.fromOriginal (V.signature.arity (V.builtin p)))))
    let pp := Map.fromPrefunctor ((Graph.toOriginal (V.signature.arity (V.builtin p))).comp
      ((V.project p).comp (BendPredicateSignature.fromOriginal p)))
    change (pp.comp lp).Same (Map.id (ordinaryArities V (V.builtin p)))
    apply (Map.same_iff_prefunctor _ _).mpr
    dsimp only [lp,pp]
    rw [Map.to_comp,Map.to_from,Map.to_from,Map.to_id]
    simp only [Prefunctor.comp_assoc]
    rw [← Prefunctor.comp_assoc (BendPredicateSignature.fromOriginal p),
      BendPredicateSignature.original_roundtrip,Prefunctor.id_comp]
    rw [← Prefunctor.comp_assoc (V.project p),V.project_lift,Prefunctor.id_comp]
    exact Graph.flattened_roundtrip _

/-- Every ordinary compatible vocabulary provides all live certificate resources,
including coherent equality reflection. No native generic choice procedure is claimed. -/
-- [proof->req~formalcd-signature-extension~1]
theorem every_vocabulary (V : FormalCD.Vocabulary.{s,av,ae}) :
    Nonempty ((ofVocabulary V).Live) :=
  ((ofVocabulary V).live_exact).mpr (ofVocabulary_valid V)

/-- Translate a full formula along the exact original/flattened arity bridge. -/
noncomputable def ordinaryFormula {V : FormalCD.Vocabulary.{s,av,ae}}
    (f : FormulaCode.Certified V.signature.Symbol (ordinaryArities V) G) :
    DPGraph.Formula V.signature G.carrier :=
  ⟨f.val.symbol,(Graph.fromOriginal _).comp
    (Map.toPrefunctor (⟨f.val.binding,f.property⟩ : Map _ G))⟩

/-- Every ordinary full formula has a native representative, with an exact
inverse. No edge-list representation or injective-binding premise is used. -/
noncomputable def ordinaryFormulaEquiv (V : FormalCD.Vocabulary.{s,av,ae}) :
    FormulaCode.Certified V.signature.Symbol (ordinaryArities V) G ≃
      DPGraph.Formula V.signature G.carrier where
  toFun := ordinaryFormula
  invFun f := ⟨⟨f.symbol,(Map.fromPrefunctor
    ((Graph.toOriginal _).comp f.binding)).code⟩,(Map.fromPrefunctor _).valid⟩
  left_inv f := by
    rcases f with ⟨⟨p,b⟩,bv⟩
    apply Subtype.ext
    apply congrArg (FormulaCode.mk p)
    change (Map.fromPrefunctor ((Graph.toOriginal _).comp
      ((Graph.fromOriginal _).comp (Map.toPrefunctor (⟨b,bv⟩ : Map _ G))))).code = b
    rw [← Prefunctor.comp_assoc,Graph.flattened_roundtrip,Prefunctor.id_comp,Map.from_to]
  right_inv f := by
    rcases f with ⟨p,b⟩
    apply congrArg (DPGraph.Formula.mk p)
    change (Graph.fromOriginal _).comp
      (Map.fromPrefunctor ((Graph.toOriginal _).comp b)).toPrefunctor = b
    rw [Map.to_from,← Prefunctor.comp_assoc,Graph.original_roundtrip,Prefunctor.id_comp]

-- [proof->req~formalcd-signature-extension~1]
theorem ordinary_formula_equality (V : FormalCD.Vocabulary.{s,av,ae})
    (f g : FormulaCode.Certified V.signature.Symbol (ordinaryArities V) G) :
    f.val.Same g.val ↔ ordinaryFormula f = ordinaryFormula g := by
  rw [FormulaCode.same_exact]
  constructor
  · intro h
    exact congrArg ordinaryFormula (Subtype.ext h)
  · intro h
    exact congrArg Subtype.val ((ordinaryFormulaEquiv V).injective h)

-- [proof->req~formalcd-signature-extension~1]
theorem every_vocabulary_action (V : FormalCD.Vocabulary.{s,av,ae})
    (f : FormulaCode.Certified Predicates.Symbol BendPredicateSignature.arity G) :
    ordinaryFormula ((ofVocabulary V).embedCertified (ofVocabulary_valid V) f) =
      V.embed (Description.builtinFormula f) := by
  rcases f with ⟨⟨p,b⟩,bv⟩
  change (DPGraph.Formula.mk (V.builtin p) _ : DPGraph.Formula V.signature G.carrier) =
    DPGraph.Formula.mk (V.builtin p) _
  apply congrArg (DPGraph.Formula.mk (V.builtin p))
  change (Graph.fromOriginal _).comp
    ((Map.fromPrefunctor ((Graph.toOriginal _).comp
      ((V.project p).comp (BendPredicateSignature.fromOriginal p)))).toPrefunctor.comp
        (Map.toPrefunctor (⟨b,bv⟩ : Map _ G))) = _
  rw [Map.to_from]
  simp only [← Prefunctor.comp_assoc,Graph.original_roundtrip,Prefunctor.id_comp]
  rfl

namespace Description
variable (d : Description S A) (valid : d.Valid) {Ω : Graph.{ov,oe}}

/-- The one-field native proof wrapper changes resource ownership only. -/
structure Restricted (I : DPGraph.Interpretation (signatureOf A) Ω.carrier)
    (p : Predicates.Symbol) (b : Map (BendPredicateSignature.arity p) Ω) where
  proof : ((d.projectMap valid p).comp b).toPrefunctor ∈ I.meaning (d.includeSymbol p)

-- [proof->req~formalcd-signature-extension~1]
-- [proof->req~dpgraph-interpretation~1]
theorem restrict_exact (I : DPGraph.Interpretation (signatureOf A) Ω.carrier)
    (p : Predicates.Symbol) (b : Map (BendPredicateSignature.arity p) Ω) :
    Nonempty (d.Restricted valid I p b) ↔
      BendPredicateSignature.bindingEquiv p Ω b ∈ ((d.toVocabulary valid).restrict I).meaning p := by
  change Nonempty (d.Restricted valid I p b) ↔
    ((d.projectMap valid p).toPrefunctor.comp (BendPredicateSignature.toOriginal p)).comp
      ((BendPredicateSignature.fromOriginal p).comp b.toPrefunctor) ∈ I.meaning (d.includeSymbol p)
  rw [Prefunctor.comp_assoc,← Prefunctor.comp_assoc (BendPredicateSignature.toOriginal p),
    BendPredicateSignature.native_roundtrip,Prefunctor.id_comp]
  exact ⟨fun ⟨h⟩ => h.proof,fun h => ⟨⟨h⟩⟩⟩

-- [proof->req~formalcd-signature-extension~1]
-- [proof->req~dpgraph-interpretation~1]
theorem satisfies_exact (I : DPGraph.Interpretation (signatureOf A) Ω.carrier)
    (f : FormulaCode.Certified Predicates.Symbol BendPredicateSignature.arity G) (m : Map G Ω) :
    I.Satisfies m.toPrefunctor (FormulaCode.toFormula (d.embedCertified valid f)) ↔
      ((d.toVocabulary valid).restrict I).Satisfies m.toPrefunctor (builtinFormula f) := by
  rw [d.embed_correspondence valid]
  exact (d.toVocabulary valid).satisfies_embed I m.toPrefunctor (builtinFormula f)

/-- Actual returned formulas have the same arbitrary interpretation, not merely
an isomorphism-invariant selected interpretation. -/
-- [proof->req~formalcd-signature-extension~1]
theorem embedded_satisfies (I : DPGraph.Interpretation (signatureOf A) Ω.carrier)
    (f : FormulaCode.Certified Predicates.Symbol BendPredicateSignature.arity G)
    (result : d.Embedded f) (m : Map G Ω) :
    I.Satisfies m.toPrefunctor (FormulaCode.toFormula result.actual) ↔
      ((d.toVocabulary valid).restrict I).Satisfies m.toPrefunctor (builtinFormula f) := by
  rw [d.embedded_action valid f result]
  exact (d.toVocabulary valid).satisfies_embed I m.toPrefunctor (builtinFormula f)

end Description
/-- The native disjoint constructor matches the existing small-arity constructor;
extra symbol types and all semantic carrier universes remain arbitrary. General
large-arity vocabularies are covered separately by `every_vocabulary`. -/
abbrev extensionArity (A : S → Graph.{0,0}) : Sum Predicates.Symbol S → Graph.{0,0} :=
  Sum.elim BendPredicateSignature.arity A

-- [impl->req~formalcd-signature-extension~1]
def extension (A : S → Graph.{0,0}) : Description (Sum Predicates.Symbol S) (extensionArity A) where
  includeSymbol := Sum.inl
  project p := Code.id (BendPredicateSignature.arity p)
  lift p := Code.id (BendPredicateSignature.arity p)

-- [proof->req~formalcd-signature-extension~1]
theorem extension_valid (A : S → Graph.{0,0}) : (extension A).Valid :=
  ⟨Sum.inl_injective,fun _ => (Map.id _).valid,fun _ => (Map.id _).valid,
    fun _ => (Code.same_iff_eq _ _).mpr rfl,fun _ => (Code.same_iff_eq _ _).mpr rfl⟩

-- [proof->req~formalcd-signature-extension~1]
theorem extension_live (A : S → Graph.{0,0}) : Nonempty ((extension A).Live) :=
  ((extension A).live_exact).mpr (extension_valid A)

/-- Built-in identity inclusion has all payloads and both full inverse maps. -/
-- [impl->req~formalcd-signature-extension~1]
def builtins : Description Predicates.Symbol BendPredicateSignature.arity where
  includeSymbol := id
  project p := Code.id (BendPredicateSignature.arity p)
  lift p := Code.id (BendPredicateSignature.arity p)

-- [proof->req~formalcd-signature-extension~1]
theorem builtins_valid : builtins.Valid :=
  ⟨Function.injective_id,fun _ => (Map.id _).valid,fun _ => (Map.id _).valid,
    fun _ => (Code.same_iff_eq _ _).mpr rfl,fun _ => (Code.same_iff_eq _ _).mpr rfl⟩

-- [proof->req~formalcd-signature-extension~1]
theorem builtins_action (f : FormulaCode Predicates.Symbol BendPredicateSignature.arity G) :
    builtins.embed f = f := by cases f; rfl

section ExtensionMeaning
variable (A : S → Graph.{0,0}) {Ω : Quiv.{ov,oe}}

/-- This arity conversion preserves the entire binding, including isolated vertices. -/
noncomputable def extensionBinding : ∀ p : Sum Predicates.Symbol S,
    ((extensionArity A p).carrier ⥤q Ω) →
      ((FormalCD.Vocabulary.extend (signatureOf A)).signature.arity p ⥤q Ω)
  | .inl p,b => (BendPredicateSignature.fromOriginal p).comp b
  | .inr _,b => b

noncomputable def extensionFormula
    (f : FormulaCode.Certified (Sum Predicates.Symbol S) (extensionArity A) G) :
    DPGraph.Formula (FormalCD.Vocabulary.extend (signatureOf A)).signature G.carrier :=
  ⟨f.val.symbol,extensionBinding A f.val.symbol
    (Map.toPrefunctor (⟨f.val.binding,f.property⟩ : Map _ G))⟩

-- [proof->req~formalcd-signature-extension~1]
theorem extension_action
    (f : FormulaCode.Certified Predicates.Symbol BendPredicateSignature.arity G) :
    extensionFormula A ((extension A).embedCertified (extension_valid A) f) =
      (FormalCD.Vocabulary.extend (signatureOf A)).embed (Description.builtinFormula f) := by
  rcases f with ⟨⟨p,b⟩,valid⟩
  rfl

-- [impl->req~formalcd-signature-extension~1]
noncomputable def extensionMeaning
    (I : DPGraph.Interpretation Predicates.signature Ω)
    (J : DPGraph.Interpretation (signatureOf A) Ω) :
    DPGraph.Interpretation (signatureOf (extensionArity A)) Ω where
  meaning
    | .inl p => {b | (BendPredicateSignature.fromOriginal p).comp b ∈ I.meaning p}
    | .inr p => J.meaning p

-- [proof->req~formalcd-signature-extension~1]
theorem extension_meaning_exact
    (I : DPGraph.Interpretation Predicates.signature Ω)
    (J : DPGraph.Interpretation (signatureOf A) Ω)
    (p : Sum Predicates.Symbol S) (b : (extensionArity A p).carrier ⥤q Ω) :
    b ∈ (extensionMeaning A I J).meaning p ↔
      extensionBinding A p b ∈ (FormalCD.Vocabulary.extendInterpretation I J).meaning p := by
  cases p <;> rfl

-- [proof->req~formalcd-signature-extension~1]
theorem extension_restrict
    (I : DPGraph.Interpretation Predicates.signature Ω)
    (J : DPGraph.Interpretation (signatureOf A) Ω) :
    ((extension A).toVocabulary (extension_valid A)).restrict (extensionMeaning A I J) = I := by
  cases I with
  | mk meaning =>
    change DPGraph.Interpretation.mk _ = DPGraph.Interpretation.mk meaning
    apply congrArg DPGraph.Interpretation.mk
    funext p
    change Predicates.Symbol at p
    apply Set.ext
    intro b
    change (BendPredicateSignature.fromOriginal p).comp
      ((BendPredicateSignature.toOriginal p).comp b) ∈ meaning p ↔ b ∈ meaning p
    rw [← Prefunctor.comp_assoc,BendPredicateSignature.original_roundtrip,Prefunctor.id_comp]

/-- Both directions quantify arbitrary meanings; no semantic invariance is added. -/
-- [proof->req~formalcd-signature-extension~1]
theorem extension_recovery
    (I : DPGraph.Interpretation Predicates.signature Ω)
    (J : DPGraph.Interpretation (signatureOf A) Ω)
    (p : Predicates.Symbol) (b : Predicates.signature.arity p ⥤q Ω) :
    b ∈ (((extension A).toVocabulary (extension_valid A)).restrict (extensionMeaning A I J)).meaning p ↔
      b ∈ I.meaning p := by rw [extension_restrict]

end ExtensionMeaning
section RawMeaning
variable {Ω : Graph.{ov,oe}}

/-- Native meanings select full code descriptions. Restricting to certified
bindings gives the ordinary arbitrary set of diagrams. -/
-- [impl->req~dpgraph-interpretation~1]
def rawInterpretation (meaning : ∀ p : S, Code (A p) Ω → Prop) :
    DPGraph.Interpretation (signatureOf A) Ω.carrier where
  meaning p := {b | meaning p (Map.fromPrefunctor b).code}

-- [proof->req~dpgraph-interpretation~1]
theorem raw_meaning_exact (meaning : ∀ p : S, Code (A p) Ω → Prop)
    (p : S) (b : Map (A p) Ω) :
    b.toPrefunctor ∈ (rawInterpretation meaning).meaning p ↔ meaning p b.code := Iff.rfl

/-- Full pointwise equality only; no isomorphism closure of meanings is assumed. -/
-- [proof->req~dpgraph-interpretation~1]
theorem raw_meaning_respects (meaning : ∀ p : S, Code (A p) Ω → Prop)
    (p : S) (b c : Code (A p) Ω) (same : b.Same c) : meaning p b ↔ meaning p c := by
  rw [(Code.same_iff_eq _ _).mp same]

/-- Every ordinary meaning is represented. Invalid descriptions do not create
new admitted bindings: the witness includes incidence validity. -/
def meaningCode (I : DPGraph.Interpretation (signatureOf A) Ω.carrier)
    (p : S) (b : Code (A p) Ω) : Prop :=
  ∃ valid : b.Valid, (Map.toPrefunctor (⟨b,valid⟩ : Map _ Ω)) ∈ I.meaning p

-- [proof->req~dpgraph-interpretation~1]
theorem every_meaning (I : DPGraph.Interpretation (signatureOf A) Ω.carrier)
    (p : S) (b : Map (A p) Ω) : meaningCode I p b.code ↔ b.toPrefunctor ∈ I.meaning p :=
  ⟨fun ⟨_,h⟩ => h,fun h => ⟨b.valid,h⟩⟩

end RawMeaning
end FormalCD.BendVocabulary
