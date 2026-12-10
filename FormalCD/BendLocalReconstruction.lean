module

public import FormalCD.BendReconstruction
public import FormalCD.BendClosedArity

/-! Local raw reconstruction, SoSyM Appendix 2 Definition 8 and Figure 21c.
The representation retains the actual local descriptor, full encoded map,
name/arity embeddings and explicit modes. No global selector, selector alignment,
support, separation or model law is a decoder input. Admission of a represented
carrier is reflected by the typed carrier in this mathematical model. -/

@[expose] public section
universe s av ae v e p u w f h
namespace FormalCD.BendLocalReconstruction
open CategoryTheory DPGraph DPGraph.Predicates Metamodel BendAmbientGraph BendMorphism

variable {σ : Signature.{s,av,ae}} {G : Quiv.{v,e}} {U : Type u}

-- [impl->req~formalcd-metamodel-realization~1]
structure Representation (Id : Type p) (σ : Signature.{s,av,ae}) (G : Quiv.{v,e}) (U : Type u) where
  encoded : Code BendMetamodelShape.shape (rawGraph.{u,w} U)
  names : BendNameDiscipline.Code U Id
  arities : BendArityDiscipline.Context σ G U
  packet : BendArityDiscipline.Packet.{u,w} U
  descriptor : BendReconstruction.Descriptor (σ := σ) (G := G) packet
  modes : BendReconstruction.ModeData G

namespace Representation
variable {Id : Type p}

-- [impl->req~formalcd-realization-boundaries~1]
def Valid (r : Representation.{s,av,ae,v,e,p,u,w} Id σ G U) : Prop :=
  r.packet.binding.Same (BendMetamodelShape.arityMap.code.comp r.encoded)

/-- Validity makes no assertion about candidate contents or occurrence indexing. -/
-- [proof->req~formalcd-realization-boundaries~1]
theorem replace_valid (r : Representation.{s,av,ae,v,e,p,u,w} Id σ G U)
    (d : BendReconstruction.Descriptor (σ := σ) (G := G) r.packet) :
    ({r with descriptor := d} : Representation Id σ G U).Valid ↔ r.Valid := Iff.rfl

end Representation

-- [impl->req~formalcd-metamodel-realization~1]
noncomputable def decodeRaw {Voc : Vocabulary.{s,av,ae}} {R : Registry.{p}}
    (r : Representation.{s,av,ae,v,e,p,u,w} R.Id Voc.signature G U) : RawOver Voc R where
  carrier := G
  declarations := {formula | Nonempty (BendReconstruction.Member r.descriptor.candidate (BendEffectiveSyntax.raw formula))}
  className v := BendName.decode (r.names.name (r.arities.vertex v))
  mapName edge := BendName.decode (r.names.name (r.arities.arrow ⟨_,_,edge⟩))
  predefined v := r.names.identifier (r.arities.vertex v)
  mode edge := r.modes.mode ⟨_,_,edge⟩

-- [proof->req~formalcd-declarations~1]
theorem decoded_member {Voc : Vocabulary.{s,av,ae}} {R : Registry.{p}}
    (r : Representation.{s,av,ae,v,e,p,u,w} R.Id Voc.signature G U) (formula : Formula Voc.signature G) :
    formula ∈ (decodeRaw r).declarations ↔
      ∃ object, r.descriptor.candidate object = some (BendEffectiveSyntax.raw formula) :=
  BendReconstruction.member_exact _ _

-- [proof->req~formalcd-declarations~1]
theorem declared_exact {Voc : Vocabulary.{s,av,ae}} {R : Registry.{p}}
    (r : Representation.{s,av,ae,v,e,p,u,w} R.Id Voc.signature G U)
    (formula : Formula Voc.signature G) :
    BendReconstruction.Declared r.descriptor.candidate (BendEffectiveSyntax.raw formula) ↔
      formula ∈ (decodeRaw r).declarations :=
  ⟨And.right,fun h => ⟨(BendFormulaIdentity.Original.formulaEquiv.symm formula).property,h⟩⟩

-- [proof->req~formalcd-metamodel-realization~1]
theorem observations {Voc : Vocabulary.{s,av,ae}} {R : Registry.{p}}
    (r : Representation.{s,av,ae,v,e,p,u,w} R.Id Voc.signature G U) :
    (decodeRaw r).carrier = G ∧
    (∀ v, (decodeRaw r).className v = BendName.decode (r.names.name (r.arities.vertex v))) ∧
    (∀ {a b} (edge : a ⟶ b), (decodeRaw r).mapName edge =
      BendName.decode (r.names.name (r.arities.arrow ⟨_,_,edge⟩))) ∧
    (∀ v, (decodeRaw r).predefined v = r.names.identifier (r.arities.vertex v)) ∧
    (∀ {a b} (edge : a ⟶ b), (decodeRaw r).mode edge = r.modes.mode ⟨_,_,edge⟩) :=
  ⟨rfl,fun _ => rfl,fun _ => rfl,fun _ => rfl,fun _ => rfl⟩

-- [proof->req~formalcd-formula-identity~1]
theorem descriptor_independent {Voc : Vocabulary.{s,av,ae}} {R : Registry.{p}}
    (r : Representation.{s,av,ae,v,e,p,u,w} R.Id Voc.signature G U)
    (d : BendReconstruction.Descriptor (σ := Voc.signature) (G := G) r.packet)
    (same : d.candidate = r.descriptor.candidate) :
    decodeRaw {r with descriptor := d} = decodeRaw r := by
  exact congrArg (fun candidate =>
    (RawOver.mk ⟨G,{formula | Nonempty (BendReconstruction.Member candidate (BendEffectiveSyntax.raw formula))}⟩
      (fun v => BendName.decode (r.names.name (r.arities.vertex v)))
      (fun edge => BendName.decode (r.names.name (r.arities.arrow ⟨_,_,edge⟩)))
      (fun v => r.names.identifier (r.arities.vertex v))
      (fun edge => r.modes.mode ⟨_,_,edge⟩) : RawOver Voc R)) same

namespace Agreement
variable {Id : Type p}

/-- Forget only the global selector, retaining the selected full descriptor. -/
def forget (r : BendReconstruction.Representation.{s,av,ae,v,e,p,u,w} Id σ G U) :
    Representation.{s,av,ae,v,e,p,u,w} Id σ G U :=
  ⟨r.encoded,r.context.names,r.context.arities,r.packet,r.descriptor,r.modes⟩

-- [proof->req~formalcd-realization-boundaries~1]
theorem valid (r : BendReconstruction.Representation.{s,av,ae,v,e,p,u,w} Id σ G U) (h : r.Valid) :
    (forget r).Valid := h.2

/-- The unchanged old and local decoders are equal even before validity is
assumed, since neither reads the discarded global function. -/
-- [proof->req~formalcd-metamodel-realization~1]
theorem raw {Voc : Vocabulary.{s,av,ae}} {R : Registry.{p}}
    (r : BendReconstruction.Representation.{s,av,ae,v,e,p,u,w} R.Id Voc.signature G U) :
    decodeRaw (forget r) = BendReconstruction.decodeRaw r := rfl

end Agreement

/-- Arbitrary raw sources, including invalid-as-model sources, reconstruct
from exact full-candidate coverage and their actual metadata observations.
There is no source syntax field in the decoder or selector in the premise. -/
-- [proof->req~formalcd-metamodel-realization~1]
theorem raw_roundtrip {Voc : Vocabulary.{s,av,ae}} {R : Registry.{p}}
    (source : RawOver.{s,av,ae,p,v,e} Voc R)
    (r : Representation.{s,av,ae,v,e,p,u,w} R.Id Voc.signature source.carrier U)
    {X : Type f} (decode : X → BendReconstruction.CandidateCode (σ := Voc.signature) (G := source.carrier))
    (bank : BendEffectiveSyntax.Exact source.declarations X decode)
    (objects : r.packet.formulas.Carrier ≃ X)
    (action : ∀ y, r.descriptor.candidate y = some (decode (objects y)))
    (class_names : ∀ v, BendName.decode (r.names.name (r.arities.vertex v)) = source.className v)
    (map_names : ∀ e, BendName.decode (r.names.name (r.arities.arrow e)) = source.mapName e.2.2)
    (identifiers : ∀ v, r.names.identifier (r.arities.vertex v) = source.predefined v)
    (modes : ∀ e, r.modes.mode e = source.mode e.2.2) :
    decodeRaw r = source := by
  change RawOver.mk ⟨source.carrier,_⟩ _ _ _ _ = source
  apply BendReconstruction.fixed_raw_ext (G := source.carrier) _ source.declarations _ source.className
    (fun e => BendName.decode (r.names.name (r.arities.arrow e)))
    (fun e => source.mapName e.2.2) _ source.predefined r.modes.mode (fun e => source.mode e.2.2)
  · exact BendReconstruction.bank_member_exact source.declarations decode bank r.descriptor.candidate objects action
  · exact class_names
  · exact map_names
  · exact identifiers
  · exact modes

namespace Descriptor
variable (packet : BendDisciplineInterpretation.AdmittedPacket.{u,w} U)

noncomputable def object : packet.val.formulas.Carrier ≃ objects packet.decode .formula :=
  packet.val.formulas.extentEquiv (packet.property.vertices .formula)

theorem embedding_cast (a b : Vertex U) (eq : a = b) (x : a.Carrier) :
    b.embed (Eq.mp (congrArg Vertex.Carrier eq) x) = a.embed x := by cases eq; rfl

/-- Each original raw occurrence is sent to its actual semantic-key occurrence;
only duplicate support certificates are forgotten. -/
noncomputable def fiber (f : packet.val.formulas.Carrier)
    (l : BendReconstruction.rawFiber packet.val f) :
    (packet.decode.map ArityEdge.args).toFamily.Index (object packet f) := by
  refine ⟨(packet.val.args.val.presentation (packet.property.arrows .args)).present l.val,?_⟩
  apply Subtype.ext
  change ((packet.val.args.val.decode (packet.property.arrows .args)).source
    ((packet.val.args.val.presentation (packet.property.arrows .args)).present l.val)).val =
    packet.val.formulas.embed f
  apply Eq.trans (Arrow.source_action packet.val.args.val (packet.property.arrows .args) l.val)
  have owned := congrArg packet.val.formulas.embed l.property
  exact (embedding_cast packet.val.args.val.source packet.val.formulas
    packet.val.args.property.1 (packet.val.args.val.raw.source l.val)).symm.trans owned

/-- Encoding a full candidate preserves its original arity-arrow type. -/
def edges (slot : Option (Candidate σ G)) :
    BendFiberDescriptor.Edges slot ≃
      BendReconstruction.Edges (Option.map BendFormulaIdentity.Original.encode slot) := by
  cases slot with
  | none => exact Equiv.refl _
  | some value => exact Equiv.refl _

/-- Exact full local descriptor adapter. The selected candidate and each
original selected-fiber index are preserved; reconstruction merely does not
inspect the latter. No arbitrary descriptor is manufactured here. -/
-- [impl->req~formalcd-formula-identity~1]
noncomputable def raw (d : BendFiberDescriptor.Code (σ := σ) (G := G) packet.decode) :
    BendReconstruction.Descriptor (σ := σ) (G := G) packet.val where
  candidate f := (d.candidate (object packet f)).map BendFormulaIdentity.Original.encode
  index f l := (d.index (object packet f) (fiber packet f l)).map
    (fun e => ⟨edges (d.candidate (object packet f)) e⟩)

-- [proof->req~formalcd-formula-identity~1]
theorem candidate (d : BendFiberDescriptor.Code (σ := σ) (G := G) packet.decode)
    (f : packet.val.formulas.Carrier) :
    (raw packet d).candidate f =
      (d.candidate (object packet f)).map BendFormulaIdentity.Original.encode := rfl

-- [proof->req~formalcd-formula-identity~1]
theorem index (d : BendFiberDescriptor.Code (σ := σ) (G := G) packet.decode)
    (f : packet.val.formulas.Carrier) (l : BendReconstruction.rawFiber packet.val f) :
    (raw packet d).index f l =
      (d.index (object packet f) (fiber packet f l)).map
        (fun e => ⟨edges (d.candidate (object packet f)) e⟩) := rfl

end Descriptor

namespace Canonical
open BendTaggedExtents BendRealizationArrows
variable {Voc : Vocabulary.{s,av,ae}} {R : Registry.{p}}
  (D : CDOver.{s,av,ae,p,v,e} Voc R) {F : Type f} {H : Type h}
  (bank : F ≃ Metamodel.Realization.Declared D)
  (image : BendReferentImage.Image R.Id BendName.Name H)

noncomputable def descriptor (valid : image.Valid (BendStructure.Registry.encode R).name) :
    BendReconstruction.Descriptor (σ := Voc.signature) (G := D.carrier) (BendCanonicalArities.packet D bank image) :=
  Descriptor.raw (BendCanonicalArities.admittedPacket D bank image valid)
    (BendCanonicalArities.fiberDescriptor D bank image valid)

-- [proof->req~formalcd-formula-identity~1]
theorem candidate_action (valid : image.Valid (BendStructure.Registry.encode R).name) :
    (descriptor D bank image valid).candidate = BendReconstruction.Canonical.candidates D bank image valid := rfl

-- [impl->req~formalcd-metamodel-realization~1]
noncomputable def representation (valid : image.Valid (BendStructure.Registry.encode R).name) :
    Representation.{s,av,ae,v,e,p,_,max av ae} R.Id Voc.signature D.carrier (SourceAmbient (F := F) (H := H) D) where
  encoded := (binding D bank image valid).map.code
  names := BendCanonicalNames.context D
  arities := BendCanonicalArities.context D
  packet := BendCanonicalArities.packet D bank image
  descriptor := descriptor D bank image valid
  modes := ⟨fun e => D.mode e.2.2⟩

-- [proof->req~formalcd-realization-boundaries~1]
theorem representation_valid (valid : image.Valid (BendStructure.Registry.encode R).name) :
    (representation D bank image valid).Valid := BendCanonicalArities.full_map_same D bank image valid

-- [proof->req~formalcd-formula-identity~1]
theorem candidate_roundtrip (valid : image.Valid (BendStructure.Registry.encode R).name) (f : F) :
    (representation D bank image valid).descriptor.candidate
      ((BendReconstruction.Canonical.formulaObjects D bank image valid).symm f) =
    some (BendEffectiveSyntax.raw (bank f).val) :=
  BendReconstruction.Canonical.candidate_roundtrip D bank image valid _ (candidate_action D bank image valid) f

-- [proof->req~formalcd-declarations~1]
theorem declarations_exact (valid : image.Valid (BendStructure.Registry.encode R).name) :
    (decodeRaw (representation D bank image valid)).declarations = D.declarations := by
  apply Set.ext
  intro formula
  change Nonempty (BendReconstruction.Member (descriptor D bank image valid).candidate (BendEffectiveSyntax.raw formula)) ↔ formula ∈ D.declarations
  rw [BendReconstruction.member_exact]
  constructor
  · rintro ⟨object,selected⟩
    change some (BendEffectiveSyntax.raw (bank
      (BendReconstruction.Canonical.formulaObjects D bank image valid object)).val) = _ at selected
    have full := (BendFormulaIdentity.Original.full_binding_identity _ _).mp
      ((BendVocabulary.FormulaCode.same_exact _ _).mpr (Option.some.inj selected))
    exact full ▸ (bank (BendReconstruction.Canonical.formulaObjects D bank image valid object)).property
  · intro member
    obtain ⟨f,equal⟩ := bank.surjective ⟨formula,member⟩
    exact ⟨(BendReconstruction.Canonical.formulaObjects D bank image valid).symm f,
      (candidate_roundtrip D bank image valid f).trans (congrArg (fun x => some (BendEffectiveSyntax.raw x.val)) equal)⟩

/-- The canonical roundtrip has no selector or model-side premise. -/
-- [proof->req~formalcd-metamodel-realization~1]
theorem decode_encode (valid : image.Valid (BendStructure.Registry.encode R).name) :
    decodeRaw (representation D bank image valid) = D.toRawOver := by
  have declarations := declarations_exact D bank image valid
  dsimp only [decodeRaw,representation,BendCanonicalNames.context,BendCanonicalArities.context]
  simp only [BendName.decode_encode]
  change RawOver.mk ⟨D.carrier,(decodeRaw (representation D bank image valid)).declarations⟩
    D.className D.mapName D.predefined D.mode = _
  rw [declarations]

-- [proof->req~formalcd-metamodel-realization~1]
theorem original_decoder_exact (valid : image.Valid (BendStructure.Registry.encode R).name) :
    decodeRaw (representation D bank image valid) =
      Metamodel.Realization.decodeRaw (Metamodel.Realization.encode D)
        (Metamodel.Realization.context D) (Metamodel.Realization.modes D) :=
  (decode_encode D bank image valid).trans (Metamodel.Realization.decode_encode D).symm

end Canonical

namespace Closed
variable {Id : Type p}

/-- The actual raw projection of the supplied full view map. -/
def project (view : Code BendMetamodelShape.shape (BendSemanticViews.graph.{u,w} U)) :
    Code BendMetamodelShape.shape (rawGraph.{u,w} U) :=
  ⟨view.vertex,fun e => (view.edge e).raw⟩

-- [impl->req~formalcd-realization-boundaries~1]
noncomputable def code
    (view : Code BendMetamodelShape.shape (BendSemanticViews.graph.{u,w} U))
    (context : BendClosedArity.Closed.Context.{s,av,ae,v,e,u,w,p} Id σ G U)
    (modes : BendReconstruction.ModeData G) : Representation.{s,av,ae,v,e,p,u,w} Id σ G U where
  encoded := project view
  names := context.names
  arities := context.arities
  packet := context.packet.val
  descriptor := Descriptor.raw context.packet context.descriptor
  modes := modes

/-- Full fixed reference consistency, not semantic span isomorphism or a
query-selected reference, gives exact local packet/restriction validity. -/
-- [proof->req~formalcd-realization-boundaries~1]
theorem valid
    (view : Code BendMetamodelShape.shape (BendSemanticViews.graph.{u,w} U))
    (context : BendClosedArity.Closed.Context.{s,av,ae,v,e,u,w,p} Id σ G U)
    (modes : BendReconstruction.ModeData G)
    (consistent : context.reference.map.code.Same (BendMetamodelShape.arityMap.code.comp view)) :
    (code view context modes).Valid := by
  constructor
  · intro n
    exact (context.projection.1 n).symm.trans (consistent.1 n)
  · intro e
    exact (context.projection.2 e).symm.trans (congrArg BendSemanticViews.Arrow.raw (consistent.2 e))

-- [proof->req~formalcd-formula-identity~1]
theorem descriptor_exact
    (view : Code BendMetamodelShape.shape (BendSemanticViews.graph.{u,w} U))
    (context : BendClosedArity.Closed.Context.{s,av,ae,v,e,u,w,p} Id σ G U)
    (modes : BendReconstruction.ModeData G) :
    (code view context modes).descriptor = Descriptor.raw context.packet context.descriptor := rfl

-- [proof->req~formalcd-formula-identity~1]
theorem candidate_exact
    (view : Code BendMetamodelShape.shape (BendSemanticViews.graph.{u,w} U))
    (context : BendClosedArity.Closed.Context.{s,av,ae,v,e,u,w,p} Id σ G U)
    (modes : BendReconstruction.ModeData G) (f : context.packet.val.formulas.Carrier) :
    (code view context modes).descriptor.candidate f =
      (context.descriptor.candidate (Descriptor.object context.packet f)).map BendFormulaIdentity.Original.encode := rfl

open BendTaggedExtents BendRealizationArrows
variable {Voc : Vocabulary.{s,av,ae}} {R : Registry.{p}}
  (D : CDOver.{s,av,ae,p,v,e} Voc R) {F : Type f} {H : Type h}
  (bank : F ≃ Metamodel.Realization.Declared D)
  (image : BendReferentImage.Image R.Id BendName.Name H)
  (reference : BendClosedArity.Source.Reference D bank image)

/-- The actual fixed closed context supplies the local descriptor without
constructing, querying or aligning a global selector. -/
noncomputable def canonical (image_valid : image.Valid (BendStructure.Registry.encode R).name) :
    Representation R.Id Voc.signature D.carrier (SourceAmbient (F := F) (H := H) D) :=
  code reference.binding.map.code (BendClosedArity.Source.context D bank image reference image_valid)
    ⟨fun e => D.mode e.2.2⟩

-- [proof->req~formalcd-realization-boundaries~1]
theorem canonical_valid (image_valid : image.Valid (BendStructure.Registry.encode R).name) :
    (canonical D bank image reference image_valid).Valid :=
  valid _ _ _ ⟨fun _ => rfl,fun _ => rfl⟩

/-- Changing a certified reference presentation does not select different
source candidates. Both decoders read exactly the same retained local fields. -/
-- [proof->req~formalcd-metamodel-realization~1]
theorem canonical_decode (image_valid : image.Valid (BendStructure.Registry.encode R).name) :
    decodeRaw (canonical D bank image reference image_valid) =
      decodeRaw (Canonical.representation D bank image image_valid) := rfl

-- [proof->req~formalcd-metamodel-realization~1]
theorem roundtrip (image_valid : image.Valid (BendStructure.Registry.encode R).name) :
    decodeRaw (canonical D bank image reference image_valid) = D.toRawOver :=
  (canonical_decode D bank image reference image_valid).trans (Canonical.decode_encode D bank image image_valid)

/-- The default fixed-reference constructor is closed and source-only. -/
noncomputable def defaultRepresentation (image_valid : image.Valid (BendStructure.Registry.encode R).name) :=
  canonical D bank image (BendClosedArity.Source.defaultReference D bank image image_valid) image_valid

-- [proof->req~formalcd-metamodel-realization~1]
theorem default_roundtrip (image_valid : image.Valid (BendStructure.Registry.encode R).name) :
    decodeRaw (defaultRepresentation D bank image image_valid) = D.toRawOver :=
  roundtrip D bank image _ image_valid

end Closed

end FormalCD.BendLocalReconstruction
