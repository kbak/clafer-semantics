module

public import FormalCD.BendName
public import FormalCD.BendVocabulary
public import DPGraph.BendMorphism
public import FormalCD.Basic

/-!
SoSyM §6.1.1–3/Figure 21 and B.4 Definitions 6–9. Native name admission
represents ordinary strings; the six naming/default obligations are unchanged.
The underlying object and effective declarations retain their existing full-map
meaning. No model or interpretation is supplied by syntactic well-formedness.
-/

@[expose] public section
universe s va ua p v u v' u'
namespace FormalCD.BendStructure
open CategoryTheory DPGraph
open BendName

-- [impl->req~formalcd-structure~1]
structure Registry (Id : Type p) where
  name : Id → Name
  kind : Id → PredefinedKind

def Registry.decode {Id : Type p} (r : Registry Id) : FormalCD.Registry where
  Id := Id
  name i := BendName.decode (r.name i)
  kind := r.kind

def Registry.encode (r : FormalCD.Registry.{p}) : Registry r.Id where
  name i := BendName.encode (r.name i)
  kind := r.kind

-- [proof->req~formalcd-structure~1]
theorem Registry.decode_encode (r : FormalCD.Registry.{p}) : (Registry.encode r).decode = r := by
  cases r
  simp only [Registry.encode, Registry.decode, BendName.decode_encode]

def Registry.Reserved {Id : Type p} (r : Registry Id) (name : Name) : Prop :=
  ∃ i, BendName.Same (r.name i) name

/-- Live registry observations certify exactly these fixed names and kinds. -/
structure Registry.Live {Id : Type p} (r : Registry Id) where
  name : (i : Id) → {n : Name // n = r.name i}
  kind : (i : Id) → {k : PredefinedKind // k = r.kind i}

-- [proof->req~formalcd-structure~1]
theorem Registry.live_exact {Id : Type p} (r : Registry Id) : Nonempty (r.Live) :=
  ⟨⟨fun i => ⟨r.name i,rfl⟩,fun i => ⟨r.kind i,rfl⟩⟩⟩

-- [proof->req~formalcd-naming~1]
theorem Registry.reserved_exact {Id : Type p} (r : Registry Id) (name : Name) :
    r.Reserved name ↔ r.decode.Reserved (BendName.decode name) := by
  simp [Registry.Reserved, FormalCD.Registry.Reserved, Registry.decode, BendName.same_exact]

-- [impl->req~formalcd-structure~1]
structure Raw (Vocab : Vocabulary.{s,va,ua}) (Id : Type p) where
  object : DPGraph.{s,va,ua,v,u} Vocab.signature
  className : object.carrier → Name
  mapName : ∀ {a b : object.carrier}, (a ⟶ b) → Name
  predefined : object.carrier → Option Id
  mode : ∀ {a b : object.carrier}, (a ⟶ b) → MapMode

namespace Raw
variable {Id : Type p} {Vocab : Vocabulary.{s,va,ua}}

def decode (r : Registry Id) (D : Raw.{s,va,ua,p,v,u} Vocab Id) : RawOver Vocab r.decode where
  toDPGraph := D.object
  className v := BendName.decode (D.className v)
  mapName e := BendName.decode (D.mapName e)
  predefined := D.predefined
  mode := D.mode

def encode (r : Registry Id) (D : RawOver.{s,va,ua,p,v,u} Vocab r.decode) : Raw Vocab Id where
  object := D.toDPGraph
  className v := BendName.encode (D.className v)
  mapName e := BendName.encode (D.mapName e)
  predefined := D.predefined
  mode := D.mode

-- [proof->req~formalcd-structure~1]
@[simp] theorem decode_encode (r : Registry Id) (D : RawOver.{s,va,ua,p,v,u} Vocab r.decode) :
    decode r (encode r D) = D := by
  cases D
  simp only [encode, decode, BendName.decode_encode]

-- [proof->req~formalcd-structure~1]
@[simp] theorem encode_decode (r : Registry Id) (D : Raw.{s,va,ua,p,v,u} Vocab Id) :
    encode r (decode r D) = D := by
  cases D
  simp only [encode, decode, BendName.encode_decode]

-- [proof->req~formalcd-structure~1]
def ordinaryEquiv (r : Registry Id) : Raw.{s,va,ua,p,v,u} Vocab Id ≃ RawOver Vocab r.decode where
  toFun := decode r
  invFun := encode r
  left_inv := encode_decode r
  right_inv := decode_encode r

-- [impl->req~formalcd-naming~1]
structure Naming (r : Registry Id) (D : Raw.{s,va,ua,p,v,u} Vocab Id) : Prop where
  predefined_name : ∀ c i, D.predefined c = some i → BendName.Same (D.className c) (r.name i)
  user_name : ∀ c, D.predefined c = none → ¬ r.Reserved (D.className c)
  unique_predefined : ∀ c d i, D.predefined c = some i → D.predefined d = some i → c = d
  inclusion_name : ∀ {a b} (e : a ⟶ b), D.mode e = .inclusion →
    BendName.Same (D.mapName e) (BendName.encode "isA")

-- [impl->req~formalcd-declarations~1]
structure Defaults (D : Raw.{s,va,ua,p,v,u} Vocab Id) : Prop where
  inclusion_decl : ∀ {a b} (e : a ⟶ b), D.mode e = .inclusion →
    Vocab.embed (inclusionFormula e) ∈ D.object.declarations
  ordinary_decl : ∀ {a b} (e : a ⟶ b), D.mode e = .ordinary →
    Vocab.embed (setValuedFormula e) ∈ D.object.declarations

-- [impl->req~formalcd-structure~1]
def WellFormed (r : Registry Id) (D : Raw.{s,va,ua,p,v,u} Vocab Id) : Prop :=
  Naming r D ∧ Defaults D

-- [proof->req~formalcd-structure~1]
-- [proof->req~formalcd-naming~1]
-- [proof->req~formalcd-declarations~1]
theorem wellFormed_exact (r : Registry Id) (D : Raw.{s,va,ua,p,v,u} Vocab Id) :
    D.WellFormed r ↔ (D.decode r).WellFormed := by
  constructor
  · rintro ⟨n,d⟩
    exact ⟨fun c i h => (BendName.same_exact _ _).mp (n.predefined_name c i h),
      fun c h k => n.user_name c h ((r.reserved_exact _).mpr k),
      n.unique_predefined,
      fun e h => by simpa [decode] using (BendName.same_exact _ _).mp (n.inclusion_name e h),
      d.inclusion_decl,d.ordinary_decl⟩
  · intro h
    exact ⟨⟨fun c i k => (BendName.same_exact _ _).mpr (h.predefined_name c i k),
      fun c k q => h.user_name c k ((r.reserved_exact _).mp q),h.unique_predefined,
      fun e k => (BendName.same_exact _ _).mpr (by simpa [decode] using h.inclusion_name e k)⟩,
      ⟨h.inclusion_decl,h.ordinary_decl⟩⟩

/-- Live declarations include the full binding certificate. On typed formulas,
that certificate is tautological; it adds no membership or default closure. -/
structure Inputs (r : Registry Id) (D : Raw.{s,va,ua,p,v,u} Vocab Id) where
  naming : Naming r D
  defaults : Defaults D

-- [proof->req~formalcd-structure~1]
theorem inputs_exact (r : Registry Id) (D : Raw.{s,va,ua,p,v,u} Vocab Id) :
    Nonempty (Inputs r D) ↔ (D.decode r).WellFormed := by
  rw [← wellFormed_exact]
  exact ⟨fun ⟨h⟩ => ⟨h.naming,h.defaults⟩,fun ⟨n,d⟩ => ⟨⟨n,d⟩⟩⟩
end Raw

-- [impl->req~formalcd-structure~1]
structure CD {Id : Type p} (Vocab : Vocabulary.{s,va,ua}) (r : Registry Id) where
  raw : Raw.{s,va,ua,p,v,u} Vocab Id
  wellFormed : raw.WellFormed r

namespace CD
variable {Id : Type p} {Vocab : Vocabulary.{s,va,ua}} {r : Registry Id}

def decode (D : CD.{s,va,ua,p,v,u} Vocab r) : CDOver Vocab r.decode :=
  ⟨D.raw.decode r,(Raw.wellFormed_exact r D.raw).mp D.wellFormed⟩

def encode (D : CDOver.{s,va,ua,p,v,u} Vocab r.decode) : CD Vocab r :=
  ⟨Raw.encode r D.toRawOver,(Raw.wellFormed_exact r _).mpr (by simpa using D.wellFormed)⟩

-- [proof->req~formalcd-structure~1]
def ordinaryEquiv : CD.{s,va,ua,p,v,u} Vocab r ≃ CDOver Vocab r.decode where
  toFun := decode
  invFun := encode
  left_inv D := by cases D; simp [decode, encode]
  right_inv D := by cases D; simp [decode, encode]

end CD

-- [proof->req~formalcd-structure~1]
def builtin_raw_exact {Id : Type p} (r : Registry Id) :
    Raw.{0,0,0,p,v,u} Vocabulary.builtins Id ≃ FormalCD.Raw r.decode :=
  (Raw.ordinaryEquiv r).trans
    { toFun := fun d => ⟨d⟩, invFun := FormalCD.Raw.toRawOver,
      left_inv := fun _ => rfl, right_inv := by intro d; cases d; rfl }

-- [proof->req~formalcd-structure~1]
def builtin_cd_exact {Id : Type p} (r : Registry Id) :
    CD.{0,0,0,p,v,u} Vocabulary.builtins r ≃ FormalCD.CD r.decode :=
  CD.ordinaryEquiv.trans
    { toFun := fun d => ⟨⟨d.toRawOver⟩,d.wellFormed⟩, invFun := FormalCD.CD.generalize,
      left_inv := by intro d; cases d; rfl, right_inv := by intro d; cases d; rfl }

namespace Total
open DPGraph.BendMorphism

/-- The native metadata descriptor is over all total edges, not just a selected
endpoint pair. Its typed interpretation retains each original edge identity. -/
structure Metadata (G : Graph.{v,u}) (Id : Type p) where
  className : G.Vertex → Name
  mapName : G.Edge → Name
  predefined : G.Vertex → Option Id
  mode : G.Edge → MapMode

structure Metadata.Live {G : Graph.{v,u}} {Id : Type p} (m : Metadata G Id) where
  className : (v : G.Vertex) → {n : Name // n = m.className v}
  mapName : (e : G.Edge) → {n : Name // n = m.mapName e}
  predefined : (v : G.Vertex) → {i : Option Id // i = m.predefined v}
  mode : (e : G.Edge) → {k : MapMode // k = m.mode e}

-- [proof->req~formalcd-structure~1]
theorem Metadata.live_exact {G : Graph.{v,u}} {Id : Type p} (m : Metadata G Id) : Nonempty m.Live :=
  ⟨⟨fun v => ⟨m.className v,rfl⟩,fun e => ⟨m.mapName e,rfl⟩,
    fun v => ⟨m.predefined v,rfl⟩,fun e => ⟨m.mode e,rfl⟩⟩⟩

def raw {Id : Type p} (Vocab : Vocabulary.{s,va,ua}) (G : Graph.{v,u})
    (declarations : Set (Formula Vocab.signature G.carrier)) (metadata : Metadata G Id) :
    Raw Vocab Id where
  object := ⟨G.carrier,declarations⟩
  className := metadata.className
  mapName e := metadata.mapName e.val
  predefined := metadata.predefined
  mode e := metadata.mode e.val

-- [impl->req~formalcd-declarations~1]
def arrow (G : Graph.{v,u}) (e : G.Edge) : (G.source e : G.carrier) ⟶ G.target e :=
  ⟨e,rfl,rfl⟩

/-- The explicit native unary actions agree with the whole ordinary binding. -/
def unary (G : Graph.{v,u}) (e : G.Edge) : DPGraph.Predicates.Arity.unary ⥤q G.carrier :=
  FormalCD.arrowBinding (arrow G e)

-- [proof->req~formula-translation~1]
theorem unary_translate {G : Graph.{v,u}} {H : Graph.{v',u'}}
    (e : G.Edge) (m : Map G H) :
    (unary G e).comp m.toPrefunctor = FormalCD.arrowBinding (m.toPrefunctor.map (arrow G e)) :=
  FormalCD.arrowBinding_comp _ _

-- [proof->req~formula-translation~1]
theorem embedded_translate {G : Graph.{v,u}} {H : Graph.{v',u'}}
    (Vocab : Vocabulary.{s,va,ua}) (e : G.Edge) (m : Map G H) :
    (Vocab.embed (inclusionFormula (arrow G e))).translate m.toPrefunctor =
      Vocab.embed (inclusionFormula (m.toPrefunctor.map (arrow G e))) := by
  rw [← Vocab.embed_translate]
  exact congrArg Vocab.embed (FormalCD.inclusionFormula_translate (arrow G e) m.toPrefunctor)

-- [proof->req~formalcd-declarations~1]
theorem defaults_exact {Id : Type p} (Vocab : Vocabulary.{s,va,ua}) (G : Graph.{v,u})
    (declarations : Set (Formula Vocab.signature G.carrier)) (metadata : Metadata G Id) :
    (raw Vocab G declarations metadata).Defaults ↔
      (∀ e, metadata.mode e = .inclusion → Vocab.embed (inclusionFormula (arrow G e)) ∈ declarations) ∧
      (∀ e, metadata.mode e = .ordinary → Vocab.embed (setValuedFormula (arrow G e)) ∈ declarations) := by
  constructor
  · intro h
    exact ⟨fun e => h.inclusion_decl (arrow G e),fun e => h.ordinary_decl (arrow G e)⟩
  · rintro ⟨hi,ho⟩
    constructor
    · intro a b ⟨e,hs,ht⟩ h
      cases hs; cases ht
      exact hi e h
    · intro a b ⟨e,hs,ht⟩ h
      cases hs; cases ht
      exact ho e h

/-- Every original graph can be flattened without losing its isolated vertices,
original arrows, authored formulas or metadata. -/
def flatten {Id : Type p} {Vocab : Vocabulary.{s,va,ua}} (D : Raw.{s,va,ua,p,v,u} Vocab Id) :
    Raw.{s,va,ua,p,max v u,u} Vocab Id :=
  raw Vocab (Graph.ofQuiver D.object.carrier)
    ((fun φ => φ.translate (Graph.fromOriginal D.object.carrier)) '' D.object.declarations)
    ⟨D.className,fun e => D.mapName e.2.2,D.predefined,fun e => D.mode e.2.2⟩

-- [proof->req~formalcd-structure~1]
theorem flatten_vertices {Id : Type p} {Vocab : Vocabulary.{s,va,ua}}
    (D : Raw.{s,va,ua,p,v,u} Vocab Id) (c : D.object.carrier) :
    (flatten D).className c = D.className c ∧ (flatten D).predefined c = D.predefined c := ⟨rfl,rfl⟩

-- [proof->req~formalcd-structure~1]
theorem flatten_edges {Id : Type p} {Vocab : Vocabulary.{s,va,ua}}
    (D : Raw.{s,va,ua,p,v,u} Vocab Id) {a b : D.object.carrier} (e : a ⟶ b) :
    (flatten D).mapName ((Graph.fromOriginal D.object.carrier).map e) = D.mapName e ∧
    (flatten D).mode ((Graph.fromOriginal D.object.carrier).map e) = D.mode e := ⟨rfl,rfl⟩

-- [proof->req~formalcd-structure~1]
theorem flatten_bindings {Id : Type p} {Vocab : Vocabulary.{s,va,ua}}
    (D : Raw.{s,va,ua,p,v,u} Vocab Id) (φ : Formula Vocab.signature D.object.carrier) :
    (φ.translate (Graph.fromOriginal D.object.carrier)).translate (Graph.toOriginal D.object.carrier) = φ := by
  rw [Formula.translate_comp,Graph.original_roundtrip,Formula.translate_id]

-- [proof->req~formalcd-declarations~1]
theorem flatten_declarations {Id : Type p} {Vocab : Vocabulary.{s,va,ua}}
    (D : Raw.{s,va,ua,p,v,u} Vocab Id) (φ : Formula Vocab.signature D.object.carrier) :
    φ.translate (Graph.fromOriginal D.object.carrier) ∈ (flatten D).object.declarations ↔ φ ∈ D.object.declarations := by
  constructor
  · rintro ⟨ψ,hψ,h⟩
    have eq := congrArg (fun φ => φ.translate (Graph.toOriginal D.object.carrier)) h
    simp only [flatten_bindings] at eq
    exact eq ▸ hψ
  · exact fun h => ⟨φ,h,rfl⟩

-- [proof->req~formalcd-structure~1]
-- [proof->req~formalcd-declarations~1]
theorem flatten_wellFormed {Id : Type p} {Vocab : Vocabulary.{s,va,ua}}
    (r : Registry Id) (D : Raw.{s,va,ua,p,v,u} Vocab Id) :
    (flatten D).WellFormed r ↔ D.WellFormed r := by
  have inc (a b : D.object.carrier) (e : a ⟶ b) :
      Vocab.embed (inclusionFormula ((Graph.fromOriginal D.object.carrier).map e)) ∈ (flatten D).object.declarations ↔
      Vocab.embed (inclusionFormula e) ∈ D.object.declarations := by
    rw [← FormalCD.inclusionFormula_translate, Vocab.embed_translate]
    exact flatten_declarations D _
  have ord (a b : D.object.carrier) (e : a ⟶ b) :
      Vocab.embed (setValuedFormula ((Graph.fromOriginal D.object.carrier).map e)) ∈ (flatten D).object.declarations ↔
      Vocab.embed (setValuedFormula e) ∈ D.object.declarations := by
    rw [← FormalCD.setValuedFormula_translate, Vocab.embed_translate]
    exact flatten_declarations D _
  constructor
  · rintro ⟨n,d⟩
    exact ⟨⟨n.predefined_name,n.user_name,n.unique_predefined,
      fun e h => n.inclusion_name ((Graph.fromOriginal D.object.carrier).map e) h⟩,
      ⟨fun e h => (inc _ _ e).mp (d.inclusion_decl _ h),
       fun e h => (ord _ _ e).mp (d.ordinary_decl _ h)⟩⟩
  · rintro ⟨n,d⟩
    refine ⟨⟨n.predefined_name,n.user_name,n.unique_predefined,?_⟩,⟨?_,?_⟩⟩
    · intro a b e h
      exact n.inclusion_name e.val.2.2 h
    · intro a b ⟨⟨c,d',e⟩,hs,ht⟩ h
      cases hs; cases ht
      exact (inc _ _ e).mpr (d.inclusion_decl e h)
    · intro a b ⟨⟨c,d',e⟩,hs,ht⟩ h
      cases hs; cases ht
      exact (ord _ _ e).mpr (d.ordinary_decl e h)

end Total

namespace Supported
open DPGraph.BendMorphism
open FormalCD.BendVocabulary

variable {S : Type s} {A : S → Graph.{va,ua}} {Id : Type p}

/-- The public native wrapper retains compatibility for the same fixed
vocabulary description as the actual diagram. Raw algebraic data remains separate. -/
-- [impl->req~formalcd-structure~1]
-- [impl->req~formalcd-signature-extension~1]
structure CD (d : Description S A) (r : Registry Id) where
  vocabulary : d.Live
  diagram : BendStructure.CD.{s,ua,va,p,v,u}
    (d.toVocabulary ((d.live_exact).mp ⟨vocabulary⟩)) r

namespace CD
variable {d : Description S A} {r : Registry Id}

-- [proof->req~formalcd-signature-extension~1]
theorem valid (packet : CD.{s,va,ua,p,v,u} d r) : d.Valid :=
  (d.live_exact).mp ⟨packet.vocabulary⟩

noncomputable def decode (packet : CD.{s,va,ua,p,v,u} d r) :
    CDOver (d.toVocabulary packet.valid) r.decode := packet.diagram.decode

/-- Compatibility is explicit; no unsupported description is interpreted as
an ordinary compatible vocabulary merely because its local defaults hold. -/
-- [proof->req~formalcd-structure~1]
-- [proof->req~formalcd-signature-extension~1]
theorem exact (d : Description S A) (r : Registry Id) :
    Nonempty (CD.{s,va,ua,p,v,u} d r) ↔
      ∃ valid : d.Valid, Nonempty (CDOver.{s,ua,va,p,v,u} (d.toVocabulary valid) r.decode) := by
  constructor
  · rintro ⟨packet⟩
    exact ⟨packet.valid,⟨packet.decode⟩⟩
  · rintro ⟨valid,⟨diagram⟩⟩
    obtain ⟨live⟩ := (d.live_exact).mpr valid
    exact ⟨⟨live,BendStructure.CD.encode diagram⟩⟩

-- [proof->req~formalcd-structure~1]
theorem decode_object (packet : CD.{s,va,ua,p,v,u} d r) :
    packet.decode.toRawOver.toDPGraph = packet.diagram.raw.object := rfl

end CD

/-- Explicit native unary binding: source, target and original total edge. -/
-- [impl->req~formalcd-declarations~1]
def unaryMap (G : Graph.{v,u}) (edge : G.Edge) : Map BendPredicateSignature.unary G where
  code.vertex
    | .source => G.source edge
    | .target => G.target edge
  code.edge _ := edge
  valid := ⟨fun _ => rfl,fun _ => rfl⟩

-- [proof->req~formalcd-declarations~1]
theorem unary_inclusion (G : Graph.{v,u}) (edge : G.Edge) :
    BendPredicateSignature.bindingEquiv .inclusion G (unaryMap G edge) =
      FormalCD.arrowBinding (Total.arrow G edge) := by
  apply Prefunctor.ext (by intro x; cases x <;> rfl)
  intro x y e
  cases e
  rfl

-- [proof->req~formalcd-declarations~1]
theorem unary_setValued (G : Graph.{v,u}) (edge : G.Edge) :
    BendPredicateSignature.bindingEquiv .setValued G (unaryMap G edge) =
      FormalCD.arrowBinding (Total.arrow G edge) := by
  apply Prefunctor.ext (by intro x; cases x <;> rfl)
  intro x y e
  cases e
  rfl

def inclusion (G : Graph.{v,u}) (edge : G.Edge) :
    FormulaCode.Certified Predicates.Symbol BendPredicateSignature.arity G :=
  ⟨⟨.inclusion,(unaryMap G edge).code⟩,(unaryMap G edge).valid⟩

def setValued (G : Graph.{v,u}) (edge : G.Edge) :
    FormulaCode.Certified Predicates.Symbol BendPredicateSignature.arity G :=
  ⟨⟨.setValued,(unaryMap G edge).code⟩,(unaryMap G edge).valid⟩

-- [proof->req~formalcd-declarations~1]
theorem inclusion_action (d : Description S A) (valid : d.Valid) (G : Graph.{v,u}) (edge : G.Edge) :
    FormulaCode.toFormula (d.embedCertified valid (inclusion G edge)) =
      (d.toVocabulary valid).embed (FormalCD.inclusionFormula (Total.arrow G edge)) := by
  rw [d.embed_correspondence valid]
  apply congrArg (d.toVocabulary valid).embed
  exact congrArg (Formula.mk (σ := Predicates.signature) .inclusion) (unary_inclusion G edge)

-- [proof->req~formalcd-declarations~1]
theorem setValued_action (d : Description S A) (valid : d.Valid) (G : Graph.{v,u}) (edge : G.Edge) :
    FormulaCode.toFormula (d.embedCertified valid (setValued G edge)) =
      (d.toVocabulary valid).embed (FormalCD.setValuedFormula (Total.arrow G edge)) := by
  rw [d.embed_correspondence valid]
  apply congrArg (d.toVocabulary valid).embed
  exact congrArg (Formula.mk (σ := Predicates.signature) .setValued) (unary_setValued G edge)

/-- Both defaults use the actual fixed projection, with the whole unary binding.
This is the same effective declaration set as authored formulas. -/
-- [proof->req~formalcd-declarations~1]
theorem defaults_exact (d : Description S A) (valid : d.Valid) (G : Graph.{v,u})
    (declarations : Set (Formula (signatureOf A) G.carrier)) (metadata : Total.Metadata G Id) :
    (Total.raw (d.toVocabulary valid) G declarations metadata).Defaults ↔
      (∀ edge, metadata.mode edge = .inclusion →
        FormulaCode.toFormula (d.embedCertified valid (inclusion G edge)) ∈ declarations) ∧
      (∀ edge, metadata.mode edge = .ordinary →
        FormulaCode.toFormula (d.embedCertified valid (setValued G edge)) ∈ declarations) := by
  exact (Total.defaults_exact (d.toVocabulary valid) G declarations metadata).trans (by
    simp only [inclusion_action,setValued_action]
    rfl)

end Supported
end FormalCD.BendStructure
