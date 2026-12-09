module

public import FormalCD.Semantics
public import FormalCD.BendStructure
public import DPGraph.BendMorphism

/-!
# Live metadata-preserving morphisms

The adopted B.4 Definition 10 specialization uses the original declaration-
preserving morphism. A live metadata query additionally returns its mapped
identity and equalities about that identity. These packets have exactly the
ordinary `HomOver` meaning; no injectivity, target declaration reflection,
finite carrier or decidable-name assumption is introduced.

The source and target are independently well-formed at the same registry and
vocabulary. Native name equality compares admitted Unicode text, not admission
certificates; the structure correspondence identifies this with ordinary String.
Total edges below retain both endpoints and the original arrow. Mathematical
universes remain independent; native Data uses its existing single universe.
-/

@[expose] public section

universe s va ua p v₁ u₁ v₂ u₂ v₃ u₃ v₄ u₄ vm um

namespace FormalCD.BendMorphism
open CategoryTheory

variable {Vocab : Vocabulary.{s,va,ua}} {R : Registry.{p}}
variable {S : CDOver.{s,va,ua,p,v₁,u₁} Vocab R}
variable {T : CDOver.{s,va,ua,p,v₂,u₂} Vocab R}
variable {U : CDOver.{s,va,ua,p,v₃,u₃} Vocab R}
variable {W : CDOver.{s,va,ua,p,v₄,u₄} Vocab R}

abbrev Edge (S : CDOver Vocab R) := Σ a : S.carrier, Σ b : S.carrier, a ⟶ b

def edgeMap (f : DPGraph.Hom S.toDPGraph T.toDPGraph) (e : Edge S) : Edge T :=
  ⟨f.toPrefunctor.obj e.1,f.toPrefunctor.obj e.2.1,f.toPrefunctor.map e.2.2⟩

def edgeName (S : CDOver Vocab R) (e : Edge S) : String := S.mapName e.2.2

def edgeMode (S : CDOver Vocab R) (e : Edge S) : MapMode := S.mode e.2.2

-- [impl->req~formalcd-morphisms~1]
structure VertexAt (f : DPGraph.Hom S.toDPGraph T.toDPGraph) (x : S.carrier) where
  value : T.carrier
  mapped : value = f.toPrefunctor.obj x
  names : T.className value = S.className x
  annotations : T.predefined value = S.predefined x

-- [impl->req~formalcd-morphisms~1]
structure EdgeAt (f : DPGraph.Hom S.toDPGraph T.toDPGraph) (e : Edge S) where
  value : Edge T
  mapped : value = edgeMap f e
  names : edgeName T value = edgeName S e
  modes : edgeMode T value = edgeMode S e

-- [impl->req~formalcd-morphisms~1]
structure Hom (S : CDOver.{s,va,ua,p,v₁,u₁} Vocab R) (T : CDOver.{s,va,ua,p,v₂,u₂} Vocab R) where
  dp : DPGraph.Hom S.toDPGraph T.toDPGraph
  vertices : ∀ x, VertexAt dp x
  edges : ∀ e, EdgeAt dp e

namespace Hom

-- [proof->req~formalcd-morphisms~1]
def toOrdinary (f : Hom S T) : HomOver S T where
  toDPHom := f.dp
  className_eq x := (f.vertices x).mapped ▸ (f.vertices x).names
  predefined_eq x := (f.vertices x).mapped ▸ (f.vertices x).annotations
  mapName_eq e := by
    have h := (f.edges ⟨_,_,e⟩).mapped ▸ (f.edges ⟨_,_,e⟩).names
    exact h
  mode_eq e := by
    have h := (f.edges ⟨_,_,e⟩).mapped ▸ (f.edges ⟨_,_,e⟩).modes
    exact h

-- [proof->req~formalcd-morphisms~1]
def ofOrdinary (f : HomOver S T) : Hom S T where
  dp := f.toDPHom
  vertices x := ⟨f.toDPHom.toPrefunctor.obj x,rfl,f.className_eq x,f.predefined_eq x⟩
  edges e := ⟨edgeMap f.toDPHom e,rfl,f.mapName_eq e.2.2,f.mode_eq e.2.2⟩

-- [proof->req~formalcd-morphisms~1]
theorem to_of (f : HomOver S T) : (ofOrdinary f).toOrdinary = f := HomOver.ext rfl

instance vertexAtSubsingleton (f : DPGraph.Hom S.toDPGraph T.toDPGraph) (x : S.carrier) :
    Subsingleton (VertexAt f x) := by
  constructor
  rintro ⟨a,ha,na,pa⟩ ⟨b,hb,nb,pb⟩
  have hab : a = b := ha.trans hb.symm
  cases hab
  rfl

instance edgeAtSubsingleton (f : DPGraph.Hom S.toDPGraph T.toDPGraph) (x : Edge S) :
    Subsingleton (EdgeAt f x) := by
  constructor
  rintro ⟨a,ha,na,pa⟩ ⟨b,hb,nb,pb⟩
  have hab : a = b := ha.trans hb.symm
  cases hab
  rfl

-- [proof->req~formalcd-morphisms~1]
theorem ext_dp {f g : Hom S T} (h : f.dp = g.dp) : f = g := by
  cases f with | mk f fv fe =>
    cases g with | mk g gv ge =>
      dsimp at h
      cases h
      have hv : fv = gv := funext fun x => Subsingleton.elim _ _
      have he : fe = ge := funext fun x => Subsingleton.elim _ _
      cases hv
      cases he
      rfl

-- [proof->req~formalcd-morphisms~1]
theorem of_to (f : Hom S T) : ofOrdinary f.toOrdinary = f := ext_dp rfl

/-- Every live packet is determined by the actual ordinary morphism. -/
-- [proof->req~formalcd-morphisms~1]
def equiv : Hom S T ≃ HomOver S T where
  toFun := toOrdinary
  invFun := ofOrdinary
  left_inv := of_to
  right_inv := to_of

-- [proof->req~formalcd-morphisms~1]
theorem exact : Nonempty (Hom S T) ↔ Nonempty (HomOver S T) :=
  ⟨fun ⟨f⟩ => ⟨f.toOrdinary⟩,fun ⟨f⟩ => ⟨ofOrdinary f⟩⟩

/-- Native equality compares whole actions, independently of the packets. -/
def Same (f g : Hom S T) : Prop := f.dp.toPrefunctor = g.dp.toPrefunctor

/-- The native full-map relation compares every original vertex and total edge. -/
def Pointwise (f g : Hom S T) : Prop :=
  (∀ x, f.dp.toPrefunctor.obj x = g.dp.toPrefunctor.obj x) ∧
  ∀ e, edgeMap f.dp e = edgeMap g.dp e

theorem prefunctor_ext_total (F G : S.carrier ⥤q T.carrier)
    (hv : ∀ x, F.obj x = G.obj x)
    (he : ∀ x y (e : x ⟶ y),
      (⟨F.obj x,F.obj y,F.map e⟩ : Edge T) = ⟨G.obj x,G.obj y,G.map e⟩) : F = G := by
  cases F with
  | mk f fm =>
    cases G with
    | mk g gm =>
      have hfg : f = g := funext hv
      cases hfg
      apply Prefunctor.ext (F := ⟨f,fm⟩) (G := ⟨f,gm⟩) (fun _ => rfl)
      intro x y e
      exact eq_of_heq (Sigma.mk.inj (eq_of_heq (Sigma.mk.inj (he x y e)).2)).2

-- [proof->req~formalcd-morphisms~1]
theorem pointwise_iff_same (f g : Hom S T) : Pointwise f g ↔ Same f g := by
  constructor
  · rintro ⟨hv,he⟩
    exact prefunctor_ext_total f.dp.toPrefunctor g.dp.toPrefunctor hv (fun x y e => he ⟨x,y,e⟩)
  · intro h
    constructor
    · intro x
      exact congrArg (fun F : S.carrier ⥤q T.carrier => F.obj x) h
    · intro e
      exact congrArg (fun F : S.carrier ⥤q T.carrier =>
        (⟨F.obj e.1,F.obj e.2.1,F.map e.2.2⟩ : Edge T)) h

-- [proof->req~formalcd-morphisms~1]
theorem same_exact (f g : Hom S T) : Same f g ↔ f.toOrdinary = g.toOrdinary := by
  constructor
  · intro h
    exact HomOver.ext_of_map h
  · intro h
    exact congrArg (fun h : HomOver S T => h.toDPHom.toPrefunctor) h

-- [impl->req~formalcd-morphisms~1]
def id (S : CDOver.{s,va,ua,p,v₁,u₁} Vocab R) : Hom S S where
  dp := DPGraph.Hom.id S.toDPGraph
  vertices x := ⟨x,rfl,rfl,rfl⟩
  edges e := ⟨e,rfl,rfl,rfl⟩

def vertexComp (f : Hom S T) (g : Hom T U) (x : S.carrier) : VertexAt (f.dp.comp g.dp) x where
  value := (g.vertices (f.vertices x).value).value
  mapped := by rw [(g.vertices (f.vertices x).value).mapped,(f.vertices x).mapped]; rfl
  names := (g.vertices (f.vertices x).value).names.trans (f.vertices x).names
  annotations := (g.vertices (f.vertices x).value).annotations.trans (f.vertices x).annotations

def edgeComp (f : Hom S T) (g : Hom T U) (e : Edge S) : EdgeAt (f.dp.comp g.dp) e where
  value := (g.edges (f.edges e).value).value
  mapped := by rw [(g.edges (f.edges e).value).mapped,(f.edges e).mapped]; rfl
  names := (g.edges (f.edges e).value).names.trans (f.edges e).names
  modes := (g.edges (f.edges e).value).modes.trans (f.edges e).modes

-- [impl->req~formalcd-morphisms~1]
def comp (f : Hom S T) (g : Hom T U) : Hom S U where
  dp := f.dp.comp g.dp
  vertices := vertexComp f g
  edges := edgeComp f g

-- [proof->req~formalcd-morphisms~1]
theorem comp_vertex_action (f : Hom S T) (g : Hom T U) (x : S.carrier) :
    ((f.comp g).vertices x).value = (g.vertices (f.vertices x).value).value := rfl

-- [proof->req~formalcd-morphisms~1]
theorem comp_edge_action (f : Hom S T) (g : Hom T U) (e : Edge S) :
    ((f.comp g).edges e).value = (g.edges (f.edges e).value).value := rfl

-- [proof->req~formalcd-morphisms~1]
theorem to_id : (id S).toOrdinary = HomOver.id S := HomOver.ext rfl

-- [proof->req~formalcd-morphisms~1]
theorem to_comp (f : Hom S T) (g : Hom T U) :
    (f.comp g).toOrdinary = f.toOrdinary.comp g.toOrdinary := HomOver.ext rfl

-- [proof->req~formalcd-morphisms~1]
theorem id_comp (f : Hom S T) : (id S).comp f = f := ext_dp (DPGraph.Hom.id_comp f.dp)

-- [proof->req~formalcd-morphisms~1]
theorem comp_id (f : Hom S T) : f.comp (id T) = f := ext_dp (DPGraph.Hom.comp_id f.dp)

-- [proof->req~formalcd-morphisms~1]
theorem comp_assoc (f : Hom S T) (g : Hom T U) (h : Hom U W) :
    (f.comp g).comp h = f.comp (g.comp h) := ext_dp (DPGraph.Hom.comp_assoc f.dp g.dp h.dp)

variable {Ω : Quiv.{vm,um}} (I : DPGraph.Interpretation Vocab.signature Ω)

/-- Exactly the existing reduct; the model and satisfaction certificate are retained. -/
-- [impl->req~formalcd-morphisms~1]
def reduct (f : Hom S T) (m : I.Model T.toDPGraph) : I.Model S.toDPGraph := I.reduct f.dp m

-- [proof->req~formalcd-morphisms~1]
theorem reduct_exact (f : Hom S T) (m : I.Model T.toDPGraph) :
    f.reduct I m = f.toOrdinary.reduct I m := rfl

-- [proof->req~dpgraph-model-reduct~1]
theorem reduct_action (f : Hom S T) (m : I.Model T.toDPGraph) :
    (f.reduct I m).val = f.dp.toPrefunctor.comp m.val := rfl

-- [proof->req~formalcd-morphisms~1]
theorem reduct_id (m : I.Model S.toDPGraph) : (id S).reduct I m = m := I.reduct_id m

-- [proof->req~formalcd-morphisms~1]
theorem reduct_comp (f : Hom S T) (g : Hom T U) (m : I.Model U.toDPGraph) :
    (f.comp g).reduct I m = f.reduct I (g.reduct I m) := I.reduct_comp f.dp g.dp m

end Hom

/-- The original built-in API is the specialization of the same witness equivalence. -/
-- [proof->req~formalcd-morphisms~1]
def builtinEquiv {R : Registry.{p}} (S : CD.{p,v₁,u₁} R) (T : CD.{p,v₂,u₂} R) :
    Hom S.generalize T.generalize ≃ FormalCD.Hom S T := Hom.equiv

/- The public native boundary uses two supported CDs at exactly the same
fixed vocabulary description, each retaining its own live certificate. -/
namespace Supported
open DPGraph.BendMorphism FormalCD.BendVocabulary
variable {Symbols : Type s} {Arities : Symbols → Graph.{va,ua}} {Id : Type p}
variable {d : Description Symbols Arities} {r : BendStructure.Registry Id}
variable (source : BendStructure.Supported.CD.{s,va,ua,p,v₁,u₁} d r)
variable (target : BendStructure.Supported.CD.{s,va,ua,p,v₂,u₂} d r)

abbrev Between := Hom source.decode target.decode

-- [proof->req~formalcd-morphisms~1]
-- [proof->req~formalcd-signature-extension~1]
noncomputable def equiv : Between source target ≃ HomOver source.decode target.decode := Hom.equiv

-- [proof->req~formalcd-morphisms~1]
theorem exact : Nonempty (Between source target) ↔ Nonempty (HomOver source.decode target.decode) := Hom.exact

-- [proof->req~formalcd-morphisms~1]
theorem class_names (x : source.decode.carrier) (y : target.decode.carrier) :
    BendName.Same (target.diagram.raw.className y) (source.diagram.raw.className x) ↔
      target.decode.className y = source.decode.className x := BendName.same_exact _ _

-- [proof->req~formalcd-morphisms~1]
theorem map_names (e : Edge source.decode) (f : Edge target.decode) :
    BendName.Same (target.diagram.raw.mapName f.2.2) (source.diagram.raw.mapName e.2.2) ↔
      edgeName target.decode f = edgeName source.decode e := BendName.same_exact _ _

end Supported

end FormalCD.BendMorphism
