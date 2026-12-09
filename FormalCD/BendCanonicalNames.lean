module

public import FormalCD.BendRealizationArrows
public import FormalCD.BendNameDiscipline
public import FormalCD.Metamodel.Realization.Context

/-! Canonical name context and discipline for the Figure 21c encoding.
SoSyM §6.1.3 and Appendix 2 Definition 8. The source naming laws and exact
registry-name image imply all ten obligations. Mathematical live resources
refer to the same fixed descriptions; they impose no finite-domain assumption.
-/

@[expose] public section
universe v e f s p h av ae u w
namespace FormalCD.BendCanonicalNames
open CategoryTheory DPGraph BendAmbientGraph BendReferentImage Metamodel
open BendTaggedExtents BendRealizationArrows

variable {Voc : Vocabulary.{s,av,ae}} {R : Registry.{p}}
  (D : CDOver.{s,av,ae,p,v,e} Voc R) {F : Type f} {H : Type h}
  (bank : F ≃ Metamodel.Realization.Declared D) (image : Image R.Id BendName.Name H)

-- [impl->req~formalcd-metamodel-realization~1]
def context : BendNameDiscipline.Code (SourceAmbient (F := F) (H := H) D) R.Id where
  text := .text
  name
    | .vertex v => BendName.encode (D.className v)
    | .arrow e => BendName.encode (D.mapName e.2.2)
    | _ => BendName.encode ""
  identifier
    | .vertex v => D.predefined v
    | _ => none

-- [proof->req~formalcd-metamodel-realization~1]
theorem context_valid : (context (F := F) (H := H) D).Valid where
  respects _ _ same := congrArg _ (BendName.stringEquiv.injective ((BendName.same_exact _ _).mp same))
  injective _ _ same := (BendName.same_exact _ _).mpr (congrArg BendName.decode (Tagged.text.inj same))

-- [proof->req~formalcd-metamodel-realization~1]
theorem context_live : Nonempty (context (F := F) (H := H) D).Live :=
  (BendNameDiscipline.Code.live_exact _).mpr (context_valid D)

-- [proof->req~formalcd-metamodel-realization~1]
theorem context_name (x : SourceAmbient (F := F) (H := H) D) :
    BendName.decode ((context D).name x) = (Metamodel.Realization.names D).name (toOriginal D bank x) := by
  cases x <;> simp [context,toOriginal,Metamodel.Realization.names]

theorem context_identifier (x : SourceAmbient (F := F) (H := H) D) :
    (context D).identifier x = (Metamodel.Realization.names D).identifier (toOriginal D bank x) := by
  cases x <;> rfl

theorem context_text (n : BendName.Name) :
    toOriginal D bank ((context (F := F) (H := H) D).text n) = (Metamodel.Realization.names D).text (BendName.decode n) := rfl

-- [impl->req~formalcd-metamodel-realization~1]
def packet : BendNameDiscipline.Packet.{_,max av ae} (SourceAmbient (F := F) (H := H) D) where
  vertex n := object D image (nameBinding.obj n)
  edge e := BendPredicateInterpretation.Edge.ofArrow (descriptor D bank image (nameBinding.map e)) rfl rfl

-- [proof->req~formalcd-metamodel-realization~1]
theorem packet_valid (valid : image.Valid (BendStructure.Registry.encode R).name) : (packet D bank image).Valid where
  vertices n := vertex_valid _ _ _ _ valid _
  edges e := by
    change (BendPredicateInterpretation.Edge.ofArrow (descriptor D bank image (nameBinding.map e)) rfl rfl).Valid
    rw [BendPredicateInterpretation.Edge.Valid,BendPredicateInterpretation.Edge.arrow_ofArrow]
    exact descriptor_valid D bank image valid _

-- Every entry is exactly the corresponding entry of the full encoding.
-- [proof->req~formalcd-metamodel-realization~1]
theorem packet_edge {a b : NameNode} (e : NameEdge a b) :
    ((packet D bank image).edge e).arrow = descriptor D bank image (nameBinding.map e) :=
  BendPredicateInterpretation.Edge.arrow_ofArrow _ _ _

-- The action of each name edge is its target at the unique original source link.
def sourceLink {a b : NameNode} (e : NameEdge a b)
    (x : ((packet D bank image).vertex a).Carrier) : ((packet D bank image).edge e).Support := by
  cases e <;> exact ⟨x.value⟩

def action {a b : NameNode} (e : NameEdge a b) :
    ((packet D bank image).vertex a).Carrier → ((packet D bank image).vertex b).Carrier :=
  fun x => ((packet D bank image).edge e).target (sourceLink D bank image e x)

-- [proof->req~span-representation~1]
def supportIso {a b : NameNode} (e : NameEdge a b) : Span.Iso
    (BendNameDiscipline.SupportEdge.supports ((packet D bank image).edge e))
    (Span.ofFunction (action D bank image e)) where
  equiv :=
    { toFun := ((packet D bank image).edge e).source
      invFun := sourceLink D bank image e
      left_inv := by cases e <;> intro x <;> cases x <;> rfl
      right_inv := by cases e <;> intro x <;> cases x <;> rfl }
  source_eq _ := rfl
  target_eq := by cases e <;> intro x <;> cases x <;> rfl

-- The normalization is bijective on original keys, not just on endpoints.
-- [proof->req~formalcd-metamodel-realization~1]
noncomputable def linkIso (valid : image.Valid (BendStructure.Registry.encode R).name)
    {a b : NameNode} (e : NameEdge a b) : Span.Iso
    ((packet D bank image).link (packet_valid D bank image valid) e)
    (Span.ofFunction (action D bank image e)) :=
  (BendNameDiscipline.SupportEdge.wrap ((packet D bank image).edge e)
    ((packet_valid D bank image valid).edges e)).toSpanIso.symm.trans
    (((BendNameDiscipline.SupportEdge.presentation ((packet D bank image).edge e)
      ((packet_valid D bank image valid).edges e)).isoOfKeyInjective (by intro x y eq; exact eq)).trans
      (supportIso D bank image e))

-- [proof->req~formalcd-naming~1]
theorem action_square (valid : image.Valid (BendStructure.Registry.encode R).name) :
    action D bank image .name ∘ (action D bank image .classIn ∘ action D bank image .predefIn) =
      action D bank image .predefStrIn ∘ action D bank image .predefName := by
  funext x
  change (⟨⟨BendName.encode (D.className x.value.down.val)⟩⟩ : ((packet D bank image).vertex .string).Carrier) =
    ⟨⟨image.referent (image.label (chosen (D.predefined x.value.down.val) x.value.down.property))⟩⟩
  rw [valid.factor]
  congr 2
  exact congrArg BendName.encode (D.wellFormed.predefined_name _ _ (chosen_some _ _))

-- [proof->req~formalcd-metamodel-realization~1]
noncomputable def restriction (valid : image.Valid (BendStructure.Registry.encode R).name) :
    (packet D bank image).Restriction (packet_valid D bank image valid) := by
  let d := packet D bank image
  let h := packet_valid D bank image valid
  have left : Span.Iso (d.left h).toSpan
      (Span.ofFunction (action D bank image .name ∘ (action D bank image .classIn ∘ action D bank image .predefIn))) :=
    (d.leftIso h).trans
      ((((linkIso D bank image valid .predefIn).comp (linkIso D bank image valid .classIn)).comp (linkIso D bank image valid .name)).trans
        (((Metamodel.Realization.functionComp _ _).comp (Span.Iso.refl _)).trans (Metamodel.Realization.functionComp _ _)))
  have right : Span.Iso (d.right h).toSpan
      (Span.ofFunction (action D bank image .predefStrIn ∘ action D bank image .predefName)) :=
    (d.rightIso h).trans (((linkIso D bank image valid .predefName).comp (linkIso D bank image valid .predefStrIn)).trans
      (Metamodel.Realization.functionComp _ _))
  rw [action_square D bank image valid] at left
  exact BendIsomorphism.ofSpanIso (left.trans right.symm)

theorem packet_extent (valid : image.Valid (BendStructure.Registry.encode R).name) (n : NameNode) :
    ((packet D bank image).vertex n).extent =
      meaning (F := F) (S := Voc.signature.Symbol) (H := H) (BendStructure.Registry.encode R)
        D.predefined (fun e : ArrowData D.carrier => D.mode e.2.2) (nameBinding.obj n) :=
  extent_exact _ _ _ _ valid _

-- [proof->req~formalcd-metamodel-realization~1]
theorem laws (valid : image.Valid (BendStructure.Registry.encode R).name) :
    (packet D bank image).Law (packet_valid D bank image valid) (context D) (BendStructure.Registry.encode R) where
  names l := by
    rcases l with ⟨⟨⟨v | e⟩⟩⟩ <;> rfl
  predefined_names u hu i hi := by
    rw [packet_extent D bank image valid] at hu
    rcases hu with ⟨v,rfl⟩
    exact (BendName.same_exact _ _).mpr (by simpa [context,BendStructure.Registry.encode] using D.wellFormed.predefined_name v i hi)
  user_names u hu hi := by
    rw [packet_extent D bank image valid] at hu
    rcases hu with ⟨v,rfl⟩
    intro reserved
    apply D.wellFormed.user_name v hi
    simpa [context,BendStructure.Registry.decode_encode] using ((BendStructure.Registry.encode R).reserved_exact _).mp reserved
  unique_identifier u hu z hz i hi hj := by
    rw [packet_extent D bank image valid] at hu hz
    rcases hu with ⟨v,rfl⟩
    rcases hz with ⟨w,rfl⟩
    exact congrArg Tagged.vertex (D.wellFormed.unique_predefined v w i hi hj)
  realized u := by
    rw [packet_extent D bank image valid,packet_extent D bank image valid]
    constructor
    · rintro ⟨v,i,hi,rfl⟩; exact ⟨⟨v,rfl⟩,i,hi⟩
    · rintro ⟨⟨v,rfl⟩,i,hi⟩; exact ⟨v,i,hi,rfl⟩
  reserved u := by
    rw [packet_extent D bank image valid]
    rfl
  singleton_kind u := by
    rw [packet_extent D bank image valid,packet_extent D bank image valid]
    constructor
    · rintro ⟨v,i,hi,hk,rfl⟩; exact ⟨⟨v,rfl⟩,i,hi,hk⟩
    · rintro ⟨⟨v,rfl⟩,i,hi,hk⟩; exact ⟨v,i,hi,hk,rfl⟩
  primitive_kind u := by
    rw [packet_extent D bank image valid,packet_extent D bank image valid]
    constructor
    · rintro ⟨v,i,hi,hk,rfl⟩; exact ⟨⟨v,rfl⟩,i,hi,hk⟩
    · rintro ⟨⟨v,rfl⟩,i,hi,hk⟩; exact ⟨v,i,hi,hk,rfl⟩
  inclusion_names u hu := by
    rw [packet_extent D bank image valid] at hu
    rcases hu with ⟨e,he,rfl⟩
    exact (BendName.same_exact _ _).mpr (by simpa [context] using D.wellFormed.inclusion_name e.2.2 he)
  restriction := ⟨restriction D bank image valid⟩

-- The existing discipline correspondence supplies all live carrier witnesses.
-- [proof->req~formalcd-realization-boundaries~1]
theorem live (valid : image.Valid (BendStructure.Registry.encode R).name) :
    Nonempty ((packet D bank image).Live (packet_valid D bank image valid) (context D) (BendStructure.Registry.encode R)) :=
  ((packet D bank image).live_law_exact _ _ _).mpr (laws D bank image valid)

-- [proof->req~formalcd-metamodel-realization~1]
theorem name_discipline (valid : image.Valid (BendStructure.Registry.encode R).name) :
    NameDiscipline ((context D).toContext (BendStructure.Registry.encode R) (context_valid D))
      ((packet D bank image).diagram (packet_valid D bank image valid)) :=
  ((packet D bank image).law_exact _ _ _ (context_valid D)).mp (laws D bank image valid)

-- [proof->req~formalcd-metamodel-realization~1]
theorem full_map_same (valid : image.Valid (BendStructure.Registry.encode R).name) :
    (packet D bank image).map.Same ((binding D bank image valid).precompose BendMetamodelShape.nameMap).map := by
  constructor
  · intro n; cases n <;> rfl
  · intro e; cases e <;> rfl

-- [proof->req~formalcd-metamodel-realization~1]
theorem satisfies_names (valid : image.Valid (BendStructure.Registry.encode R).name) :
    BendNameDiscipline.Meaning (context D) (BendStructure.Registry.encode R)
      ((binding D bank image valid).precompose BendMetamodelShape.nameMap) :=
  ⟨packet D bank image,packet_valid D bank image valid,full_map_same D bank image valid,live D bank image valid⟩

-- The same original edges retain their endpoint-commuting identity bijections.
-- [proof->req~formalcd-metamodel-realization~1]
noncomputable def original_edge (valid : image.Valid (BendStructure.Registry.encode R).name)
    {a b : NameNode} (e : NameEdge a b) : Span.Iso
    (decodedAmbient D bank image valid (nameBinding.map e)) (ordinary D (nameBinding.map e)) :=
  encodingIso D bank image valid (nameBinding.map e)

-- Fin indexes independent requests, never the arbitrary semantic domains.
structure MetadataLive where
  classes : ∀ v, {n // n = BendName.encode (D.className v)}
  maps : ∀ e : ArrowData D.carrier, {n // n = BendName.encode (D.mapName e.2.2)}
  annotations : ∀ v, {i // i = D.predefined v}
  modes : ∀ e : ArrowData D.carrier, {m // m = D.mode e.2.2}

def metadataLive : MetadataLive D :=
  ⟨fun _ => ⟨_,rfl⟩,fun _ => ⟨_,rfl⟩,fun _ => ⟨_,rfl⟩,fun _ => ⟨_,rfl⟩⟩

def source : BendStructure.Raw Voc R.Id where
  object := D.toDPGraph
  className v := BendName.encode (D.className v)
  mapName e := BendName.encode (D.mapName e)
  predefined := D.predefined
  mode := D.mode

theorem source_naming : (source D).Naming (BendStructure.Registry.encode R) where
  predefined_name v i hi := (BendName.same_exact _ _).mpr (by
    simpa [source,BendStructure.Registry.encode] using D.wellFormed.predefined_name v i hi)
  user_name v hi reserved := D.wellFormed.user_name v hi (by
    simpa [source,BendStructure.Registry.decode_encode] using ((BendStructure.Registry.encode R).reserved_exact _).mp reserved)
  unique_predefined := D.wellFormed.unique_predefined
  inclusion_name e he := (BendName.same_exact _ _).mpr (by simpa [source] using D.wellFormed.inclusion_name e he)

structure AgreementInputs where
  naming : (source D).Naming (BendStructure.Registry.encode R)
  image : Image.Live (BendStructure.Registry.encode R).name image
  metadata : MetadataLive D
  registry : (BendStructure.Registry.encode R).Live

structure Inputs where
  context : (context (F := F) (H := H) D).Live
  naming : Fin 4 → (source D).Naming (BendStructure.Registry.encode R)
  metadata : Fin 4 → MetadataLive D
  registry : Fin 2 → (BendStructure.Registry.encode R).Live
  reserved : Fin 2 → Image.Live (BendStructure.Registry.encode R).name image
  square_agreement : Fin 4 → AgreementInputs D image
  square_metadata : Fin 2 → MetadataLive D
  square_image : Fin 2 → Image.Live (BendStructure.Registry.encode R).name image

-- [proof->req~formalcd-realization-boundaries~1]
theorem inputs_exact : Nonempty (Inputs (F := F) D image) ↔ image.Valid (BendStructure.Registry.encode R).name := by
  constructor
  · rintro ⟨inputs⟩
    exact (Image.live_exact _ _).mp ⟨inputs.reserved 0⟩
  · intro valid
    obtain ⟨im⟩ := (Image.live_exact _ _).mpr valid
    obtain ⟨reg⟩ := BendStructure.Registry.live_exact (BendStructure.Registry.encode R)
    obtain ⟨ctx⟩ := context_live (F := F) (H := H) D
    exact ⟨⟨ctx,fun _ => source_naming D,fun _ => metadataLive D,fun _ => reg,
      fun _ => im,fun _ => ⟨source_naming D,im,metadataLive D,reg⟩,fun _ => metadataLive D,fun _ => im⟩⟩

-- [proof->req~formalcd-realization-boundaries~1]
theorem every_source (valid : image.Valid (BendStructure.Registry.encode R).name) :
    Nonempty (Inputs (F := F) D image) ∧ BendNameDiscipline.Meaning (context D) (BendStructure.Registry.encode R)
      ((binding D bank image valid).precompose BendMetamodelShape.nameMap) :=
  ⟨(inputs_exact D image).mpr valid,satisfies_names D bank image valid⟩

end FormalCD.BendCanonicalNames
