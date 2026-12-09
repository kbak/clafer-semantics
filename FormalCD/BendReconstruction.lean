module

public import FormalCD.BendCanonicalNames
public import FormalCD.BendCanonicalArities
public import FormalCD.Metamodel.Realization.Reconstruction

/-! Exact raw reconstruction, SoSyM B.4 Definition 8 and Figure 21c.
The decoder reads only the represented carrier, full selected candidates,
name/arity context and explicit mode side data. Packet/restriction agreement
is retained independently. It does not receive the original CD, a declaration
bank, source metadata, support/separation or a model. Raw malformed candidates
are allowed; membership is compared only at typed full formulas. -/

@[expose] public section
universe s av ae v e p u w f h
namespace FormalCD.BendReconstruction
open CategoryTheory DPGraph DPGraph.Predicates BendMorphism BendAmbientGraph BendVocabulary Metamodel

variable {σ : Signature.{s,av,ae}} {G : Quiv.{v,e}} {U : Type u}

abbrev CandidateCode := BendFormulaIdentity.Original.Raw σ G

/-- Exactly the original raw support fiber, before semantic-key quotienting. -/
def rawFiber (packet : BendArityDiscipline.Packet.{u,w} U) (f : packet.formulas.Carrier) :=
  {x : packet.args.val.Head //
    Eq.mp (congrArg Vertex.Carrier packet.args.property.1) (packet.args.val.raw.source x) = f}

def Edges : Option (CandidateCode (σ := σ) (G := G)) → Type (max av ae)
  | none => PEmpty
  | some c => ArrowData (σ.arity c.symbol)

/-- The complete optional descriptor is retained. Reconstruction never reads
its index field, so missing/malformed indexing is not an admission assumption. -/
structure Descriptor (packet : BendArityDiscipline.Packet.{u,w} U) where
  candidate : packet.formulas.Carrier → Option (CandidateCode (σ := σ) (G := G))
  index : ∀ f, rawFiber packet f → Option (Box (Edges (candidate f)))

structure Context (Id : Type p) (σ : Signature.{s,av,ae}) (G : Quiv.{v,e}) (U : Type u) where
  names : BendNameDiscipline.Code U Id
  arities : BendArityDiscipline.Context σ G U
  describe : (packet : BendArityDiscipline.Packet.{u,w} U) → Descriptor (σ := σ) (G := G) packet

structure ModeData (G : Quiv.{v,e}) where
  mode : ArrowData G → MapMode

/-- This mirrors the inspectable native representation. G is the explicitly
represented typed carrier; no source diagram occurs in any field. -/
structure Representation (Id : Type p) (σ : Signature.{s,av,ae}) (G : Quiv.{v,e}) (U : Type u) where
  encoded : Code BendMetamodelShape.shape (rawGraph.{u,w} U)
  context : Context.{s,av,ae,v,e,p,u,w} Id σ G U
  packet : BendArityDiscipline.Packet.{u,w} U
  descriptor : Descriptor (σ := σ) (G := G) packet
  modes : ModeData G

namespace Representation
variable {Id : Type p}

def Valid (r : Representation.{s,av,ae,v,e,p,u,w} Id σ G U) : Prop :=
  r.descriptor = r.context.describe r.packet ∧
    r.packet.binding.Same (BendMetamodelShape.arityMap.code.comp r.encoded)
end Representation

/-- Existing full formula semantic equality closes the selected candidates. -/
-- [impl->req~formalcd-declarations~1]
structure Member {X : Type f} (candidate : X → Option (CandidateCode (σ := σ) (G := G)))
    (query : CandidateCode (σ := σ) (G := G)) where
  object : X
  value : CandidateCode (σ := σ) (G := G)
  selected : candidate object = some value
  same : FormulaCode.Same value query

-- [proof->req~formalcd-formula-identity~1]
theorem member_exact {X : Type f} (candidate : X → Option (CandidateCode (σ := σ) (G := G)))
    (query : CandidateCode (σ := σ) (G := G)) :
    Nonempty (Member candidate query) ↔ ∃ object, candidate object = some query := by
  constructor
  · rintro ⟨⟨object,value,selected,same⟩⟩
    exact ⟨object,((FormulaCode.same_exact _ _).mp same) ▸ selected⟩
  · rintro ⟨object,selected⟩
    exact ⟨⟨object,query,selected,(FormulaCode.same_exact _ _).mpr rfl⟩⟩

-- [proof->req~formalcd-declarations~1]
theorem member_transport {X : Type f} (candidate : X → Option (CandidateCode (σ := σ) (G := G)))
    (a b : CandidateCode (σ := σ) (G := G)) (same : FormulaCode.Same a b) :
    Nonempty (Member candidate a) ↔ Nonempty (Member candidate b) := by
  rw [(FormulaCode.same_exact _ _).mp same]

-- [impl->req~formalcd-metamodel-realization~1]
noncomputable def decodeRaw {Voc : Vocabulary.{s,av,ae}} {R : Registry.{p}}
    (r : Representation.{s,av,ae,v,e,p,u,w} R.Id Voc.signature G U) : RawOver Voc R where
  carrier := G
  declarations := {formula | Nonempty (Member r.descriptor.candidate (BendEffectiveSyntax.raw formula))}
  className v := BendName.decode (r.context.names.name (r.context.arities.vertex v))
  mapName edge := BendName.decode (r.context.names.name (r.context.arities.arrow ⟨_,_,edge⟩))
  predefined v := r.context.names.identifier (r.context.arities.vertex v)
  mode edge := r.modes.mode ⟨_,_,edge⟩

/-- Full candidate equality, not equality of argument bags. Incidence is
retained by the typed query; the selected optional value need not be valid. -/
-- [proof->req~formalcd-declarations~1]
theorem decoded_member {Voc : Vocabulary.{s,av,ae}} {R : Registry.{p}}
    (r : Representation.{s,av,ae,v,e,p,u,w} R.Id Voc.signature G U) (formula : Formula Voc.signature G) :
    formula ∈ (decodeRaw r).declarations ↔
      ∃ object, r.descriptor.candidate object = some (BendEffectiveSyntax.raw formula) :=
  member_exact _ _

/-- Reindexing formula objects is harmless only with their actual selected
full candidates fixed pointwise. No bag equality or span-iso law is used. -/
-- [proof->req~formalcd-formula-identity~1]
theorem reindex_member {X : Type f} {Y : Type h}
    (candidate : X → Option (CandidateCode (σ := σ) (G := G))) (reindex : X ≃ Y)
    (query : CandidateCode (σ := σ) (G := G)) :
    Nonempty (Member candidate query) ↔ Nonempty (Member (candidate ∘ reindex.symm) query) := by
  rw [member_exact,member_exact]
  constructor
  · rintro ⟨x,h⟩; exact ⟨reindex x,by simpa only [Function.comp_apply,Equiv.symm_apply_apply] using h⟩
  · rintro ⟨y,h⟩; exact ⟨reindex.symm y,h⟩

/-- On a fixed represented carrier, equality of declarations and all metadata
is ordinary equality of raw syntax. Function extensionality is mathematical. -/
-- [proof->req~formalcd-metamodel-realization~1]
theorem fixed_raw_ext {Voc : Vocabulary.{s,av,ae}} {R : Registry.{p}}
    (P Q : Set (Formula Voc.signature G)) (names names' : G → String)
    (maps maps' : ArrowData G → String) (ids ids' : G → Option R.Id)
    (modes modes' : ArrowData G → MapMode)
    (declared : ∀ formula, formula ∈ P ↔ formula ∈ Q)
    (class_names : ∀ v, names v = names' v) (map_names : ∀ e, maps e = maps' e)
    (identifiers : ∀ v, ids v = ids' v) (mode : ∀ e, modes e = modes' e) :
    (RawOver.mk ⟨G,P⟩ names (fun e => maps ⟨_,_,e⟩) ids (fun e => modes ⟨_,_,e⟩) : RawOver Voc R) =
    RawOver.mk ⟨G,Q⟩ names' (fun e => maps' ⟨_,_,e⟩) ids' (fun e => modes' ⟨_,_,e⟩) := by
  have hP : P = Q := Set.ext declared
  have hn := funext class_names
  have hm := funext map_names
  have hi := funext identifiers
  have hmode := funext mode
  subst Q; subst names'; subst maps'; subst ids'; subst modes'
  rfl


/-- Exact typed Declared boundary. No equivalence is asserted on arbitrary
malformed raw candidates or raw declaration predicates. -/
def Declared {X : Type f} (candidate : X → Option (CandidateCode (σ := σ) (G := G)))
    (query : CandidateCode (σ := σ) (G := G)) : Prop :=
  query.Valid ∧ Nonempty (Member candidate query)

-- [proof->req~formalcd-declarations~1]
theorem declared_exact {Voc : Vocabulary.{s,av,ae}} {R : Registry.{p}}
    (r : Representation.{s,av,ae,v,e,p,u,w} R.Id Voc.signature G U)
    (formula : Formula Voc.signature G) :
    Declared r.descriptor.candidate (BendEffectiveSyntax.raw formula) ↔
      formula ∈ (decodeRaw r).declarations :=
  ⟨And.right,fun member => ⟨(BendFormulaIdentity.Original.formulaEquiv.symm formula).property,member⟩⟩

-- [proof->req~formalcd-declarations~1]
theorem typed_sets_exact (P Q : Set (Formula σ G)) :
    (∀ f, f ∈ P → f ∈ Q) ∧ (∀ f, f ∈ Q → f ∈ P) ↔ P = Q := by
  constructor
  · rintro ⟨forward,backward⟩
    exact Set.ext (fun f => ⟨forward f,backward f⟩)
  · rintro rfl; exact ⟨fun _ h => h,fun _ h => h⟩


/-- Ordinary exactness of the native observational content: both typed
membership directions, then all four pointwise metadata actions. Carrier
incidence is handled separately by carrier_exact. -/
-- [proof->req~formalcd-metamodel-realization~1]
theorem observations_exact {Id : Type p} (P Q : Set (Formula σ G))
    (names names' : G → BendName.Name) (maps maps' : ArrowData G → BendName.Name)
    (ids ids' : G → Option Id) (modes modes' : ArrowData G → MapMode) :
    (((∀ f, f ∈ P → f ∈ Q) ∧ (∀ f, f ∈ Q → f ∈ P)) ∧
      (∀ v, names v = names' v) ∧ (∀ e, maps e = maps' e) ∧
      (∀ v, ids v = ids' v) ∧ (∀ e, modes e = modes' e)) ↔
    (P = Q ∧ names = names' ∧ maps = maps' ∧ ids = ids' ∧ modes = modes') := by
  constructor
  · rintro ⟨declared,classes,arrows,identifiers,kinds⟩
    exact ⟨(typed_sets_exact P Q).mp declared,funext classes,funext arrows,funext identifiers,funext kinds⟩
  · rintro ⟨rfl,rfl,rfl,rfl,rfl⟩
    exact ⟨⟨fun _ h => h,fun _ h => h⟩,fun _ => rfl,fun _ => rfl,fun _ => rfl,fun _ => rfl⟩

/-- Reconstruction uses only the exposed candidate projection of the full
selected descriptor. This is an exact independence law, not a replacement of
its original argument-index data. -/
-- [proof->req~formalcd-formula-identity~1]
theorem descriptor_independent {Voc : Vocabulary.{s,av,ae}} {R : Registry.{p}}
    (r : Representation.{s,av,ae,v,e,p,u,w} R.Id Voc.signature G U)
    (d : Descriptor (σ := Voc.signature) (G := G) r.packet)
    (same : d.candidate = r.descriptor.candidate) :
    decodeRaw {r with descriptor := d} = decodeRaw r := by
  exact congrArg (fun candidate =>
    (RawOver.mk ⟨G,{formula | Nonempty (Member candidate (BendEffectiveSyntax.raw formula))}⟩
      (fun v => BendName.decode (r.context.names.name (r.context.arities.vertex v)))
      (fun edge => BendName.decode (r.context.names.name (r.context.arities.arrow ⟨_,_,edge⟩)))
      (fun v => r.context.names.identifier (r.context.arities.vertex v))
      (fun edge => r.modes.mode ⟨_,_,edge⟩) : RawOver Voc R)) same

/-- A correspondence supplies actual formula-object reindexing and exact
selected candidates, not an invariant-under-span-isomorphism assumption about
an arbitrary selector. Metadata observations are likewise explicit. -/
structure Agreement {Voc : Vocabulary.{s,av,ae}} {R : Registry.{p}}
    (r : Representation.{s,av,ae,v,e,p,u,w} R.Id Voc.signature G U)
    (m : graph ⥤q semanticGraph.{u,w} U)
    (C : Metamodel.Context.{p,s,av,ae,v,e,u,w} R Voc.signature G U)
    (M : Metamodel.Realization.ModeData G) where
  objects : r.packet.formulas.Carrier ≃ objects (arityBinding.comp m) .formula
  candidate : ∀ x, Option.map BendFormulaIdentity.Original.decode (r.descriptor.candidate x) =
    (C.describe (arityBinding.comp m)).candidate (objects x)
  className : ∀ v, BendName.decode (r.context.names.name (r.context.arities.vertex v)) =
    C.names.name (C.arities.vertex v)
  mapName : ∀ e, BendName.decode (r.context.names.name (r.context.arities.arrow e)) =
    C.names.name (C.arities.arrow e)
  predefined : ∀ v, r.context.names.identifier (r.context.arities.vertex v) =
    C.names.identifier (C.arities.vertex v)
  mode : ∀ e, r.modes.mode e = M.mode e

namespace Agreement
variable {Voc : Vocabulary.{s,av,ae}} {R : Registry.{p}}
  {r : Representation.{s,av,ae,v,e,p,u,w} R.Id Voc.signature G U}
  {m : graph ⥤q semanticGraph.{u,w} U}
  {C : Metamodel.Context.{p,s,av,ae,v,e,u,w} R Voc.signature G U}
  {M : Metamodel.Realization.ModeData G}

-- [proof->req~formalcd-formula-identity~1]
theorem candidate_exact (a : Agreement r m C M) (x : r.packet.formulas.Carrier)
    (formula : Formula Voc.signature G) :
    r.descriptor.candidate x = some (BendEffectiveSyntax.raw formula) ↔
      (C.describe (arityBinding.comp m)).candidate (a.objects x) = some (Candidate.ofFormula formula) := by
  rw [← a.candidate]
  cases selected : r.descriptor.candidate x with
  | none => simp
  | some value =>
    simp only [Option.map_some,Option.some.injEq]
    exact ⟨fun eq => by rw [eq]; exact BendFormulaIdentity.Original.decode_encode _,
      fun eq => BendFormulaIdentity.Original.candidateEquiv.injective
        (eq.trans (BendFormulaIdentity.Original.decode_encode _).symm)⟩

/-- Generic exact agreement with the original raw decoder. Neither side assumes
candidate validity, an arity discipline, support, separation or a model. -/
-- [proof->req~formalcd-metamodel-realization~1]
theorem decode_exact (a : Agreement r m C M) :
    decodeRaw r = Metamodel.Realization.decodeRaw m C M := by
  unfold decodeRaw Metamodel.Realization.decodeRaw
  apply fixed_raw_ext (G := G) _ _ _ _
    (fun e => BendName.decode (r.context.names.name (r.context.arities.arrow e)))
    (fun e => C.names.name (C.arities.arrow e)) _ _ r.modes.mode M.mode
  · intro formula
    change Nonempty (Member r.descriptor.candidate (BendEffectiveSyntax.raw formula)) ↔ _
    rw [member_exact]
    constructor
    · rintro ⟨x,h⟩
      exact ⟨a.objects x,(a.candidate_exact x formula).mp h⟩
    · rintro ⟨x,h⟩
      obtain ⟨x,rfl⟩ := a.objects.surjective x
      exact ⟨x,(a.candidate_exact x formula).mpr h⟩
  · exact a.className
  · exact a.mapName
  · exact a.predefined
  · exact a.mode
end Agreement



/-- The full bank proof is used only at typed formulas. Uniqueness is not
needed for reconstruction; every selected candidate is sound and every typed
member has an actual formula-object preimage. -/
-- [proof->req~formalcd-declarations~1]
theorem bank_member_exact {X : Type f} {Y : Type h}
    (P : Set (Formula σ G)) (decode : X → CandidateCode (σ := σ) (G := G))
    (bank : BendEffectiveSyntax.Exact P X decode)
    (candidate : Y → Option (CandidateCode (σ := σ) (G := G))) (objects : Y ≃ X)
    (action : ∀ y, candidate y = some (decode (objects y))) (formula : Formula σ G) :
    Nonempty (Member candidate (BendEffectiveSyntax.raw formula)) ↔ formula ∈ P := by
  rw [member_exact]
  constructor
  · rintro ⟨y,selected⟩
    have equal : decode (objects y) = BendEffectiveSyntax.raw formula := Option.some.inj ((action y).symm.trans selected)
    obtain ⟨original,member,raw_eq⟩ := bank.declared (objects y)
    have full := (BendFormulaIdentity.Original.full_binding_identity original formula).mp
      ((FormulaCode.same_exact _ _).mpr (raw_eq.trans equal))
    exact full ▸ member
  · intro member
    let query := BendEffectiveSyntax.raw formula
    obtain ⟨x,same⟩ := bank.covers query (BendFormulaIdentity.Original.formulaEquiv.symm formula).property
      ⟨formula,member,rfl⟩
    refine ⟨objects.symm x,?_⟩
    rw [action,Equiv.apply_symm_apply,(FormulaCode.same_exact _ _).mp same]

/-- Complete raw reconstruction for an arbitrary raw source, before naming or
default well-formedness. The source appears only in this theorem; the decoder
receives none of its fields or original declaration predicate. -/
-- [proof->req~formalcd-metamodel-realization~1]
theorem raw_roundtrip {Voc : Vocabulary.{s,av,ae}} {R : Registry.{p}}
    (source : RawOver.{s,av,ae,p,v,e} Voc R)
    (r : Representation.{s,av,ae,v,e,p,u,w} R.Id Voc.signature source.carrier U)
    {X : Type f} (decode : X → CandidateCode (σ := Voc.signature) (G := source.carrier))
    (bank : BendEffectiveSyntax.Exact source.declarations X decode)
    (objects : r.packet.formulas.Carrier ≃ X)
    (action : ∀ y, r.descriptor.candidate y = some (decode (objects y)))
    (class_names : ∀ v, BendName.decode (r.context.names.name (r.context.arities.vertex v)) = source.className v)
    (map_names : ∀ e, BendName.decode (r.context.names.name (r.context.arities.arrow e)) = source.mapName e.2.2)
    (identifiers : ∀ v, r.context.names.identifier (r.context.arities.vertex v) = source.predefined v)
    (modes : ∀ e, r.modes.mode e = source.mode e.2.2) :
    decodeRaw r = source := by
  change RawOver.mk ⟨source.carrier,_⟩ _ _ _ _ = source
  apply fixed_raw_ext (G := source.carrier) _ source.declarations _ source.className
    (fun e => BendName.decode (r.context.names.name (r.context.arities.arrow e)))
    (fun e => source.mapName e.2.2) _ source.predefined r.modes.mode (fun e => source.mode e.2.2)
  · exact bank_member_exact source.declarations decode bank r.descriptor.candidate objects action
  · exact class_names
  · exact map_names
  · exact identifiers
  · exact modes

/-- Pointwise equality of both incidence functions is equality of the typed
represented carrier. It does not identify any vertex or original edge identity. -/
-- [proof->req~formalcd-structure~1]
theorem carrier_exact {V : Type v} {E : Type e}
    (source target source' target' : E → V)
    (same_source : ∀ e, source e = source' e) (same_target : ∀ e, target e = target' e) :
    (Graph.mk V E source target) = Graph.mk V E source' target' := by
  rw [funext same_source,funext same_target]

namespace Canonical
open BendTaggedExtents BendRealizationArrows
variable {Voc : Vocabulary.{s,av,ae}} {R : Registry.{p}}
  (D : CDOver.{s,av,ae,p,v,e} Voc R) {F : Type f} {H : Type h}
  (bank : F ≃ Metamodel.Realization.Declared D)
  (image : BendReferentImage.Image R.Id BendName.Name H)

noncomputable def formulaObjects (valid : image.Valid (BendStructure.Registry.encode R).name) :
    (BendCanonicalArities.packet D bank image).formulas.Carrier ≃ F :=
  ((BendCanonicalArities.packet D bank image).formulas.extentEquiv
    ((BendCanonicalArities.packet_valid D bank image valid).vertices .formula)).trans
      (BendCanonicalArities.formulas D bank image valid).symm

noncomputable def candidates (valid : image.Valid (BendStructure.Registry.encode R).name) :
    (BendCanonicalArities.packet D bank image).formulas.Carrier →
      Option (CandidateCode (σ := Voc.signature) (G := D.carrier)) :=
  fun object => some (BendEffectiveSyntax.raw (bank (formulaObjects D bank image valid object)).val)

/-- The candidate projection is precisely that of the actual existing canonical
fiber descriptor on the same actual formula object. Its indexing is unchanged
and unused by reconstruction. -/
-- [proof->req~formalcd-formula-identity~1]
theorem candidate_projection (valid : image.Valid (BendStructure.Registry.encode R).name)
    (object : (BendCanonicalArities.packet D bank image).formulas.Carrier) :
    candidates D bank image valid object =
      Option.map BendFormulaIdentity.Original.encode
        ((BendCanonicalArities.fiberDescriptor D bank image valid).candidate
          ((BendCanonicalArities.packet D bank image).formulas.extentEquiv
            ((BendCanonicalArities.packet_valid D bank image valid).vertices .formula) object)) := rfl

/-- A full selected descriptor can carry any index data. Only its fixed full
candidate action is observed; this equality is supplied by the canonical code. -/
def CandidateAgreement (valid : image.Valid (BendStructure.Registry.encode R).name)
    (descriptor : Descriptor (σ := Voc.signature) (G := D.carrier) (BendCanonicalArities.packet D bank image)) : Prop :=
  descriptor.candidate = candidates D bank image valid

noncomputable def context
    (describe : (packet : BendArityDiscipline.Packet.{_,max av ae} (SourceAmbient (F := F) (H := H) D)) →
      Descriptor (σ := Voc.signature) (G := D.carrier) packet) :
    Context.{s,av,ae,v,e,p,_,max av ae} R.Id Voc.signature D.carrier (SourceAmbient (F := F) (H := H) D) :=
  ⟨BendCanonicalNames.context D,BendCanonicalArities.context D,describe⟩

noncomputable def representation (valid : image.Valid (BendStructure.Registry.encode R).name)
    (describe : (packet : BendArityDiscipline.Packet.{_,max av ae} (SourceAmbient (F := F) (H := H) D)) →
      Descriptor (σ := Voc.signature) (G := D.carrier) packet)
    (descriptor : Descriptor (σ := Voc.signature) (G := D.carrier) (BendCanonicalArities.packet D bank image)) :
    Representation.{s,av,ae,v,e,p,_,max av ae} R.Id Voc.signature D.carrier (SourceAmbient (F := F) (H := H) D) where
  encoded := (binding D bank image valid).map.code
  context := context D describe
  packet := BendCanonicalArities.packet D bank image
  descriptor := descriptor
  modes := ⟨fun e => D.mode e.2.2⟩

-- [proof->req~formalcd-realization-boundaries~1]
theorem representation_valid (valid : image.Valid (BendStructure.Registry.encode R).name)
    (describe : (packet : BendArityDiscipline.Packet.{_,max av ae} (SourceAmbient (F := F) (H := H) D)) →
      Descriptor (σ := Voc.signature) (G := D.carrier) packet)
    (descriptor : Descriptor (σ := Voc.signature) (G := D.carrier) (BendCanonicalArities.packet D bank image))
    (selected : descriptor = describe (BendCanonicalArities.packet D bank image)) :
    (representation D bank image valid describe descriptor).Valid :=
  ⟨selected,BendCanonicalArities.full_map_same D bank image valid⟩

-- [proof->req~formalcd-formula-identity~1]
theorem candidate_roundtrip (valid : image.Valid (BendStructure.Registry.encode R).name)
    (descriptor : Descriptor (σ := Voc.signature) (G := D.carrier) (BendCanonicalArities.packet D bank image))
    (action : CandidateAgreement D bank image valid descriptor) (f : F) :
    descriptor.candidate ((formulaObjects D bank image valid).symm f) =
      some (BendEffectiveSyntax.raw (bank f).val) := by
  rw [show descriptor.candidate = candidates D bank image valid from action]
  simp only [candidates,Equiv.apply_symm_apply]

-- [proof->req~formalcd-declarations~1]
theorem declarations_exact (valid : image.Valid (BendStructure.Registry.encode R).name)
    (describe : (packet : BendArityDiscipline.Packet.{_,max av ae} (SourceAmbient (F := F) (H := H) D)) →
      Descriptor (σ := Voc.signature) (G := D.carrier) packet)
    (descriptor : Descriptor (σ := Voc.signature) (G := D.carrier) (BendCanonicalArities.packet D bank image))
    (action : CandidateAgreement D bank image valid descriptor) :
    (decodeRaw (representation D bank image valid describe descriptor)).declarations = D.declarations := by
  change {formula : Formula Voc.signature D.carrier |
    Nonempty (Member descriptor.candidate (BendEffectiveSyntax.raw formula))} = D.declarations
  apply Set.ext
  intro formula
  change Nonempty (Member descriptor.candidate (BendEffectiveSyntax.raw formula)) ↔ _
  rw [member_exact]
  constructor
  · rintro ⟨object,selected⟩
    rw [show descriptor.candidate = candidates D bank image valid from action] at selected
    have exactCandidate := Option.some.inj selected
    have full := (BendFormulaIdentity.Original.full_binding_identity _ _).mp
      ((FormulaCode.same_exact _ _).mpr exactCandidate)
    exact full ▸ (bank (formulaObjects D bank image valid object)).property
  · intro member
    obtain ⟨f,equal⟩ := bank.surjective ⟨formula,member⟩
    refine ⟨(formulaObjects D bank image valid).symm f,?_⟩
    rw [candidate_roundtrip D bank image valid descriptor action f,equal]

/-- Exact complete raw syntax, including metadata and modes, independently of
whether the represented source passes the whole-model restrictions. -/
-- [proof->req~formalcd-metamodel-realization~1]
theorem decode_encode (valid : image.Valid (BendStructure.Registry.encode R).name)
    (describe : (packet : BendArityDiscipline.Packet.{_,max av ae} (SourceAmbient (F := F) (H := H) D)) →
      Descriptor (σ := Voc.signature) (G := D.carrier) packet)
    (descriptor : Descriptor (σ := Voc.signature) (G := D.carrier) (BendCanonicalArities.packet D bank image))
    (action : CandidateAgreement D bank image valid descriptor) :
    decodeRaw (representation D bank image valid describe descriptor) = D.toRawOver := by
  have declarations := declarations_exact D bank image valid describe descriptor action
  dsimp only [decodeRaw,representation,context,BendCanonicalNames.context,BendCanonicalArities.context]
  simp only [BendName.decode_encode]
  change RawOver.mk ⟨D.carrier,(decodeRaw (representation D bank image valid describe descriptor)).declarations⟩
    D.className D.mapName D.predefined D.mode = _
  rw [declarations]

-- [proof->req~formalcd-metamodel-realization~1]
theorem original_decoder_exact (valid : image.Valid (BendStructure.Registry.encode R).name)
    (describe : (packet : BendArityDiscipline.Packet.{_,max av ae} (SourceAmbient (F := F) (H := H) D)) →
      Descriptor (σ := Voc.signature) (G := D.carrier) packet)
    (descriptor : Descriptor (σ := Voc.signature) (G := D.carrier) (BendCanonicalArities.packet D bank image))
    (action : CandidateAgreement D bank image valid descriptor) :
    decodeRaw (representation D bank image valid describe descriptor) =
      Metamodel.Realization.decodeRaw (Metamodel.Realization.encode D)
        (Metamodel.Realization.context D) (Metamodel.Realization.modes D) :=
  (decode_encode D bank image valid describe descriptor action).trans (Metamodel.Realization.decode_encode D).symm
end Canonical

end FormalCD.BendReconstruction
