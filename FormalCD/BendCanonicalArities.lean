module

public import FormalCD.BendRealizationArrows
public import FormalCD.BendArityDiscipline
public import FormalCD.BendFiberDescriptor
public import FormalCD.Metamodel.Realization.Context

/-! Canonical arity context and the actual Figure 21c argument packet.
SoSyM §6.1.3, Appendix 2 Definition 8 and Appendix 1 span/family semantics.
Every effective formula retains its full binding and every original occurrence.
The mathematical carriers have independent universes. The ordinary descriptor
correspondence below does not postulate a native dependent equality eliminator.
-/

@[expose] public section
universe v e f s p h av ae u w
namespace FormalCD.BendCanonicalArities
open CategoryTheory DPGraph DPGraph.Predicates BendAmbientGraph BendReferentImage Metamodel
open BendTaggedExtents BendRealizationArrows

variable {Voc : Vocabulary.{s,av,ae}} {R : Registry.{p}}
  (D : CDOver.{s,av,ae,p,v,e} Voc R) {F : Type f} {H : Type h}
  (bank : F ≃ Metamodel.Realization.Declared D) (image : Image R.Id BendName.Name H)

-- [impl->req~formalcd-metamodel-realization~1]
def context : BendArityDiscipline.Context Voc.signature D.carrier (SourceAmbient (F := F) (H := H) D) where
  symbol := .symbol
  vertex := .vertex
  arrow := .arrow

-- [proof->req~formalcd-metamodel-realization~1]
theorem context_valid : (context (F := F) (H := H) D).Valid :=
  ⟨fun _ _ h => Tagged.symbol.inj h,fun _ _ h => Tagged.vertex.inj h,fun _ _ h => Tagged.arrow.inj h⟩

def context_live : (context (F := F) (H := H) D).Live := BendArityDiscipline.Context.live _

-- [proof->req~formalcd-metamodel-realization~1]
theorem context_symbol (x : Voc.signature.Symbol) :
    toOriginal D bank ((context (H := H) D).symbol x) = (Metamodel.Realization.arities D).symbol x := rfl

theorem context_vertex (x : D.carrier) :
    toOriginal D bank ((context (H := H) D).vertex x) = (Metamodel.Realization.arities D).vertex x := rfl

theorem context_arrow (x : ArrowData D.carrier) :
    toOriginal D bank ((context (H := H) D).arrow x) = (Metamodel.Realization.arities D).arrow x := rfl

-- [impl->req~formalcd-metamodel-realization~1]
def packet : BendArityDiscipline.Packet.{_,max av ae} (SourceAmbient (F := F) (H := H) D) where
  formulas := object D image .formula
  symbols := object D image .signature
  maps := object D image .map
  classes := object D image .class
  so := ⟨descriptor D bank image .so,rfl,rfl⟩
  ta := ⟨descriptor D bank image .ta,rfl,rfl⟩
  args := ⟨descriptor D bank image .args,rfl,rfl⟩
  pred := ⟨descriptor D bank image .pred,rfl,rfl⟩

-- [proof->req~formalcd-metamodel-realization~1]
theorem packet_valid (valid : image.Valid (BendStructure.Registry.encode R).name) : (packet D bank image).Admitted where
  vertices n := by cases n <;> exact vertex_valid _ _ _ _ valid _
  arrows e := by cases e <;> exact descriptor_valid D bank image valid _

-- [proof->req~formalcd-metamodel-realization~1]
theorem full_map_same (valid : image.Valid (BendStructure.Registry.encode R).name) :
    (packet D bank image).binding.Same ((binding D bank image valid).precompose BendMetamodelShape.arityMap).map.code := by
  constructor
  · intro n; cases n <;> rfl
  · intro a; cases a <;> rfl

noncomputable abbrev diagram (valid : image.Valid (BendStructure.Registry.encode R).name) :=
  (packet D bank image).decode (packet_valid D bank image valid)

-- [proof->req~span-representation~1]
noncomputable def linkEquiv (valid : image.Valid (BendStructure.Registry.encode R).name)
    {a b : ArityNode} (edge : ArityEdge a b) :
    ((diagram D bank image valid).map edge).Link ≃ (spans D bank image (arityBinding.map edge)).Link := by
  cases edge <;> exact (presentationIso D bank image valid _).equiv

-- [proof->req~span-representation~1]
theorem link_source (valid : image.Valid (BendStructure.Registry.encode R).name)
    {a b : ArityNode} (edge : ArityEdge a b) (x : ((diagram D bank image valid).map edge).Link) :
    (((diagram D bank image valid).map edge).source x).val =
      put D image (arityBinding.obj a) ((spans D bank image (arityBinding.map edge)).source (linkEquiv D bank image valid edge x)) := by
  apply (ambientEquiv D bank).injective
  cases edge <;> exact ((presentationIso D bank image valid _).source_eq x).symm

-- [proof->req~span-representation~1]
theorem link_target (valid : image.Valid (BendStructure.Registry.encode R).name)
    {a b : ArityNode} (edge : ArityEdge a b) (x : ((diagram D bank image valid).map edge).Link) :
    (((diagram D bank image valid).map edge).target x).val =
      put D image (arityBinding.obj b) ((spans D bank image (arityBinding.map edge)).target (linkEquiv D bank image valid edge x)) := by
  apply (ambientEquiv D bank).injective
  cases edge <;> exact ((presentationIso D bank image valid _).target_eq x).symm

-- Equality of original dependent occurrence identities agrees mathematically
-- with equality of primitive indices at a fixed owner. This is not native UIP.
-- [proof->req~span-family-correspondence~1]
theorem packed_same {A : Type u} {I : A → Type w} (a : A) (i j : I a) :
    (⟨a,i⟩ : Sigma I) = ⟨a,j⟩ ↔ i = j := by
  constructor
  · intro same
    exact eq_of_heq (Sigma.mk.inj same).2
  · intro same; cases same; rfl

def sigmaFiber {A : Type u} (I : A → Type w) (a : A) :
    {x : Sigma I // x.1 = a} ≃ I a where
  toFun x := x.property ▸ x.val.2
  invFun i := ⟨⟨a,i⟩,rfl⟩
  left_inv := by rintro ⟨⟨b,i⟩,same⟩; cases same; rfl
  right_inv _ := rfl

theorem sigmaFiber_original {A : Type u} (I : A → Type w) (a : A)
    (x : {x : Sigma I // x.1 = a}) : (⟨a,sigmaFiber I a x⟩ : Sigma I) = x.val := by
  rcases x with ⟨⟨b,i⟩,same⟩; cases same; rfl

def formulaObject (valid : image.Valid (BendStructure.Registry.encode R).name) (x : F) :
    objects (diagram D bank image valid) .formula :=
  ⟨Tagged.formula x,⟨⟨⟨x⟩⟩,rfl⟩⟩

-- [proof->req~formalcd-formula-identity~1]
noncomputable def formulas (valid : image.Valid (BendStructure.Registry.encode R).name) :
    F ≃ objects (diagram D bank image valid) .formula :=
  Equiv.ofBijective (formulaObject D bank image valid) ⟨by
    intro x y same
    exact Tagged.formula.inj (congrArg Subtype.val same),by
    rintro ⟨y,⟨⟨⟨x⟩⟩,rfl⟩⟩
    exact ⟨x,rfl⟩⟩

@[simp] theorem formulas_value (valid : image.Valid (BendStructure.Registry.encode R).name) (x : F) :
    (formulas D bank image valid x).val = Tagged.formula x := rfl

theorem formula_origin (valid : image.Valid (BendStructure.Registry.encode R).name)
    (x : objects (diagram D bank image valid) .formula) :
    x.val = Tagged.formula ((formulas D bank image valid).symm x) :=
  (congrArg Subtype.val ((formulas D bank image valid).apply_symm_apply x)).symm

-- [proof->req~formalcd-metamodel-realization~1]
theorem formulas_original (valid : image.Valid (BendStructure.Registry.encode R).name) (x : F) :
    toOriginal D bank (formulas D bank image valid x).val = (Metamodel.Realization.formulas D (bank x)).val := rfl

abbrev Indices (x : F) := ArrowData (Voc.signature.arity (bank x).val.symbol)

-- [proof->req~span-family-correspondence~1]
noncomputable def argumentFiber (valid : image.Valid (BendStructure.Registry.encode R).name)
    (f : objects (diagram D bank image valid) .formula) :
    ((diagram D bank image valid).map ArityEdge.args).toFamily.Index f ≃
      {x : Sigma (Indices D bank) // x.1 = (formulas D bank image valid).symm f} where
  toFun l := ⟨(linkEquiv D bank image valid ArityEdge.args l.val).down,by
    apply Tagged.formula.inj
    exact (link_source D bank image valid ArityEdge.args l.val).symm.trans
      ((congrArg Subtype.val l.property).trans (formula_origin D bank image valid f))⟩
  invFun x := ⟨(linkEquiv D bank image valid ArityEdge.args).symm ⟨x.val⟩,by
    apply Subtype.ext
    exact (link_source D bank image valid ArityEdge.args _).trans
      ((congrArg (fun y : (spans D bank image .args).Link => Tagged.formula y.down.1)
        ((linkEquiv D bank image valid ArityEdge.args).apply_symm_apply ⟨x.val⟩)).trans
        ((congrArg Tagged.formula x.property).trans (formula_origin D bank image valid f).symm))⟩
  left_inv l := by
    apply Subtype.ext
    exact (linkEquiv D bank image valid ArityEdge.args).symm_apply_apply l.val
  right_inv x := by
    apply Subtype.ext
    exact congrArg ULift.down ((linkEquiv D bank image valid ArityEdge.args).apply_symm_apply ⟨x.val⟩)

-- [proof->req~formalcd-metamodel-realization~1]
noncomputable def argumentIndex (valid : image.Valid (BendStructure.Registry.encode R).name)
    (f : objects (diagram D bank image valid) .formula) :
    ((diagram D bank image valid).map ArityEdge.args).toFamily.Index f ≃
      Indices D bank ((formulas D bank image valid).symm f) :=
  (argumentFiber D bank image valid f).trans (sigmaFiber (Indices D bank) _)

-- [proof->req~span-representation~1]
theorem argumentIndex_original (valid : image.Valid (BendStructure.Registry.encode R).name)
    (f : objects (diagram D bank image valid) .formula)
    (l : ((diagram D bank image valid).map ArityEdge.args).toFamily.Index f) :
    (⟨(formulas D bank image valid).symm f,argumentIndex D bank image valid f l⟩ : Sigma (Indices D bank)) =
      (linkEquiv D bank image valid ArityEdge.args l.val).down :=
  sigmaFiber_original (Indices D bank) _ (argumentFiber D bank image valid f l)

-- [proof->req~formalcd-metamodel-realization~1]
theorem argumentIndex_target (valid : image.Valid (BendStructure.Registry.encode R).name)
    (f : objects (diagram D bank image valid) .formula)
    (l : ((diagram D bank image valid).map ArityEdge.args).toFamily.Index f) :
    (((diagram D bank image valid).map ArityEdge.args).target l.val).val =
      (context D).arrow ((Candidate.ofFormula (bank ((formulas D bank image valid).symm f)).val).argument
        (argumentIndex D bank image valid f l)) := by
  exact (link_target D bank image valid ArityEdge.args l.val).trans
    (congrArg (fun x : Sigma (Indices D bank) =>
      (context D).arrow ((Candidate.ofFormula (bank x.1).val).argument x.2))
      (argumentIndex_original D bank image valid f l).symm)

noncomputable def predicateLink (valid : image.Valid (BendStructure.Registry.encode R).name)
    (f : objects (diagram D bank image valid) .formula) :
    ((diagram D bank image valid).map ArityEdge.pred).toFamily.Index f :=
  ⟨(linkEquiv D bank image valid ArityEdge.pred).symm ⟨⟨(formulas D bank image valid).symm f⟩⟩,by
    apply Subtype.ext
    exact (link_source D bank image valid ArityEdge.pred _).trans
      ((congrArg (fun y : (spans D bank image .pred).Link => Tagged.formula y.down.down)
        ((linkEquiv D bank image valid ArityEdge.pred).apply_symm_apply ⟨⟨(formulas D bank image valid).symm f⟩⟩)).trans
        (formula_origin D bank image valid f).symm)⟩

-- [proof->req~formalcd-metamodel-realization~1]
theorem predicate_value (valid : image.Valid (BendStructure.Registry.encode R).name)
    (f : objects (diagram D bank image valid) .formula)
    (l : ((diagram D bank image valid).map ArityEdge.pred).toFamily.Index f) :
    (((diagram D bank image valid).map ArityEdge.pred).target l.val).val =
      (context D).symbol (bank ((formulas D bank image valid).symm f)).val.symbol := by
  have owned : (linkEquiv D bank image valid ArityEdge.pred l.val).down.down =
      (formulas D bank image valid).symm f :=
    Tagged.formula.inj ((link_source D bank image valid ArityEdge.pred l.val).symm.trans
      ((congrArg Subtype.val l.property).trans (formula_origin D bank image valid f)))
  exact (link_target D bank image valid ArityEdge.pred l.val).trans
    (congrArg (fun x => (context D).symbol (bank x).val.symbol) owned)

-- This is the ordinary optional descriptor on the actual decoded packet.
-- Its off-selected-symbol completion is mathematical data, not a native UIP claim.
-- [impl->req~formalcd-metamodel-realization~1]
noncomputable def descriptor (valid : image.Valid (BendStructure.Registry.encode R).name) :
    ArityDescriptor (σ := Voc.signature) (G := D.carrier) (diagram D bank image valid) where
  candidate f := some (Candidate.ofFormula (bank ((formulas D bank image valid).symm f)).val)
  index f c l := by
    classical
    exact if same : c.symbol = (bank ((formulas D bank image valid).symm f)).val.symbol then
      some (same.symm ▸ argumentIndex D bank image valid f l) else none

-- No target model, positive-arrow support or literal-key separation is assumed.
-- [proof->req~formalcd-metamodel-realization~1]
theorem arity_discipline (valid : image.Valid (BendStructure.Registry.encode R).name) :
    ArityDiscipline ((context D).toOrdinary (context_valid D))
      (diagram D bank image valid) (descriptor D bank image valid) := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · exact extent_exact _ _ _ _ valid .class
  · exact extent_exact _ _ _ _ valid .map
  · exact extent_exact _ _ _ _ valid .signature
  · intro e l source
    have same : (linkEquiv D bank image valid ArityEdge.so l).down.down = e :=
      Tagged.arrow.inj ((link_source D bank image valid ArityEdge.so l).symm.trans source)
    exact (link_target D bank image valid ArityEdge.so l).trans
      (congrArg (fun x : ArrowData D.carrier => (context D).vertex x.1) same)
  · intro e l source
    have same : (linkEquiv D bank image valid ArityEdge.ta l).down.down = e :=
      Tagged.arrow.inj ((link_source D bank image valid ArityEdge.ta l).symm.trans source)
    exact (link_target D bank image valid ArityEdge.ta l).trans
      (congrArg (fun x : ArrowData D.carrier => (context D).vertex x.2.1) same)
  · intro f
    refine ⟨Candidate.ofFormula (bank ((formulas D bank image valid).symm f)).val,rfl,
      Candidate.ofFormula_valid _,⟨argumentIndex D bank image valid f,?_,argumentIndex_target D bank image valid f⟩,
      ⟨predicateLink D bank image valid f⟩,predicate_value D bank image valid f⟩
    intro l
    simp only [descriptor,Candidate.ofFormula]
    split
    · rfl
    · contradiction

-- [proof->req~formalcd-metamodel-realization~1]
theorem live (valid : image.Valid (BendStructure.Registry.encode R).name) :
    Nonempty (BendArityDiscipline.Meaning ((context D).toOrdinary (context_valid D))
      (diagram D bank image valid) (BendArityDiscipline.Descriptor.encode (descriptor D bank image valid))) :=
  (BendArityDiscipline.ordinary_meaning_exact _ _ _).mpr (arity_discipline D bank image valid)

/-- The native descriptor computes only the selected fiber's original index.
Its output packs that index with its formula owner; boxes are lossless by
BendFiberDescriptor.boxedOccurrences. -/
-- [impl->req~formalcd-metamodel-realization~1]
noncomputable def fiberDescriptor (valid : image.Valid (BendStructure.Registry.encode R).name) :
    BendFiberDescriptor.Code (σ := Voc.signature) (G := D.carrier) (diagram D bank image valid) where
  candidate f := some (Candidate.ofFormula (bank ((formulas D bank image valid).symm f)).val)
  index f l := some (argumentIndex D bank image valid f l)

-- [proof->req~formalcd-formula-identity~1]
theorem fiber_candidate (valid : image.Valid (BendStructure.Registry.encode R).name)
    (f : objects (diagram D bank image valid) .formula) :
    (fiberDescriptor D bank image valid).candidate f = (descriptor D bank image valid).candidate f := rfl

-- [proof->req~formalcd-formula-identity~1]
theorem fiber_index (valid : image.Valid (BendStructure.Registry.encode R).name)
    (f : objects (diagram D bank image valid) .formula)
    (l : ((diagram D bank image valid).map ArityEdge.args).toFamily.Index f) :
    (fiberDescriptor D bank image valid).index f l = some (argumentIndex D bank image valid f l) := rfl

-- [proof->req~formalcd-metamodel-realization~1]
theorem fiber_at (valid : image.Valid (BendStructure.Registry.encode R).name)
    (f : objects (diagram D bank image valid) .formula) :
    Nonempty (BendFiberDescriptor.At ((context D).toOrdinary (context_valid D))
      (fiberDescriptor D bank image valid) f) := by
  obtain ⟨indexed⟩ := (BendFiberDescriptor.selected_indexed_exact
    ((context D).toOrdinary (context_valid D)) f
    ((fiberDescriptor D bank image valid).candidate f) ((fiberDescriptor D bank image valid).index f)
    (Candidate.ofFormula (bank ((formulas D bank image valid).symm f)).val) rfl).mpr
      ⟨argumentIndex D bank image valid f,fun _ => rfl,argumentIndex_target D bank image valid f⟩
  exact ⟨⟨_,rfl,Candidate.ofFormula_valid _,indexed,
    predicateLink D bank image valid f,predicate_value D bank image valid f⟩⟩

-- [proof->req~formalcd-metamodel-realization~1]
theorem fiber_meaning (valid : image.Valid (BendStructure.Registry.encode R).name) :
    Nonempty (BendFiberDescriptor.Meaning ((context D).toOrdinary (context_valid D))
      (diagram D bank image valid) (fiberDescriptor D bank image valid)) := by
  have h := arity_discipline D bank image valid
  exact ⟨⟨h.classes,h.maps,h.symbols,h.sources,h.targets,
    fun f => Classical.choice (fiber_at D bank image valid f)⟩⟩

/-- Equality at each selected query pins the same ordinary canonical descriptor;
no equality test over arbitrary native candidates is needed. -/
-- [proof->req~formalcd-formula-identity~1]
theorem selected_index_agreement (valid : image.Valid (BendStructure.Registry.encode R).name)
    (f : objects (diagram D bank image valid) .formula)
    (l : ((diagram D bank image valid).map ArityEdge.args).toFamily.Index f) :
    (fiberDescriptor D bank image valid).decode.index f
        (Candidate.ofFormula (bank ((formulas D bank image valid).symm f)).val) l =
      (descriptor D bank image valid).index f
        (Candidate.ofFormula (bank ((formulas D bank image valid).symm f)).val) l := by
  rw [BendFiberDescriptor.Code.decode_index _ _ _ rfl]
  simp only [descriptor,Candidate.ofFormula]
  split
  · rfl
  · contradiction

/-- Each native formula carrier refers to exactly the same ordinary formula,
including the full vertex and arrow binding, not just argument images. -/
-- [proof->req~formalcd-formula-identity~1]
theorem original_candidate (valid : image.Valid (BendStructure.Registry.encode R).name)
    (f : objects (diagram D bank image valid) .formula) :
    (fiberDescriptor D bank image valid).candidate f =
      (Metamodel.Realization.descriptor D).candidate
        (Metamodel.Realization.formulas D (bank ((formulas D bank image valid).symm f))) := by
  simp only [fiberDescriptor,Metamodel.Realization.descriptor,Equiv.symm_apply_apply]

/-- Exact original occurrence identity, before quotienting support certificates. -/
-- [proof->req~span-representation~1]
theorem original_occurrence (valid : image.Valid (BendStructure.Registry.encode R).name)
    (f : objects (diagram D bank image valid) .formula)
    (l : ((diagram D bank image valid).map ArityEdge.args).toFamily.Index f) :
    (links D bank image valid Edge.args) ((linkEquiv D bank image valid ArityEdge.args) l.val) =
      (links D bank image valid Edge.args) ⟨⟨(formulas D bank image valid).symm f,
        argumentIndex D bank image valid f l⟩⟩ := by
  apply congrArg (links D bank image valid Edge.args)
  exact congrArg ULift.up (argumentIndex_original D bank image valid f l).symm

/-- Independently consumed callbacks realize exactly the same fixed source data.
The two decoder and argument packets do not add a semantic hypothesis. -/
structure Inputs where
  endpoints : (∀ e : ArrowData D.carrier, {v // v = e.1}) ×
    (∀ e : ArrowData D.carrier, {v // v = e.2.1})
  admission_formulas : ∀ x, {c // c = BendEffectiveSyntax.raw (bank x).val}
  admission_arguments : BendEffectiveSyntax.Arguments (fun x => BendEffectiveSyntax.raw (bank x).val)
    (fun x a => (BendEffectiveSyntax.raw (bank x).val).binding.edge a)
  formulas : ∀ x, {c // c = BendEffectiveSyntax.raw (bank x).val}
  admitted : ∀ x, BendMorphism.Code.Realization (BendEffectiveSyntax.raw (bank x).val).binding
  arguments : BendEffectiveSyntax.Arguments (fun x => BendEffectiveSyntax.raw (bank x).val)
    (fun x a => (BendEffectiveSyntax.raw (bank x).val).binding.edge a)

-- [proof->req~formalcd-realization-boundaries~1]
theorem inputs_exact : Nonempty (Inputs D bank) := by
  refine ⟨⟨⟨fun _ => ⟨_,rfl⟩,fun _ => ⟨_,rfl⟩⟩,fun _ => ⟨_,rfl⟩,
    BendEffectiveSyntax.arguments_exact _,fun _ => ⟨_,rfl⟩,?_,BendEffectiveSyntax.arguments_exact _⟩⟩
  intro x
  exact Classical.choice ((BendMorphism.Code.realization_iff_valid _).mpr
    (BendFormulaIdentity.Original.formulaEquiv.symm (bank x).val).property)

noncomputable def admittedPacket (valid : image.Valid (BendStructure.Registry.encode R).name) :
    BendDisciplineInterpretation.AdmittedPacket (SourceAmbient (F := F) (H := H) D) :=
  ⟨packet D bank image,packet_valid D bank image valid⟩

/-- Native selected_meaning requires alignment with the fixed external selector.
It does not compute equality on arbitrary packets or replace their choice. -/
-- [proof->req~formalcd-metamodel-realization~1]
theorem selected_meaning (valid : image.Valid (BendStructure.Registry.encode R).name)
    (choice : BendFiberDescriptor.Selector Voc.signature D.carrier (SourceAmbient (F := F) (H := H) D))
    (selected : choice.describe (admittedPacket D bank image valid) = fiberDescriptor D bank image valid) :
    choice.Evidence ((context D).toOrdinary (context_valid D))
      ((binding D bank image valid).precompose BendMetamodelShape.arityMap).map.code := by
  refine ⟨admittedPacket D bank image valid,fiberDescriptor D bank image valid,selected.symm,
    full_map_same D bank image valid,fiber_meaning D bank image valid⟩

/-- Mathematical existence of the canonical fixed context, with no native
packet-equality decision procedure claimed by this construction. -/
noncomputable def selector (valid : image.Valid (BendStructure.Registry.encode R).name) :
    BendFiberDescriptor.Selector Voc.signature D.carrier (SourceAmbient (F := F) (H := H) D) :=
  BendFiberDescriptor.Selector.atPacket (admittedPacket D bank image valid) (fiberDescriptor D bank image valid)

-- [proof->req~formalcd-metamodel-realization~1]
theorem satisfies_arities (valid : image.Valid (BendStructure.Registry.encode R).name) :
    (selector D bank image valid).Evidence ((context D).toOrdinary (context_valid D))
      ((binding D bank image valid).precompose BendMetamodelShape.arityMap).map.code :=
  selected_meaning D bank image valid _ (BendFiberDescriptor.Selector.atPacket_selected _ _)

/-- The ordinary source theorem and the represented canonical assertion agree;
the preceding candidate, occurrence and endpoint laws specify their actual
identity-preserving correspondence. No key/totality/model theorem is inferred. -/
-- [proof->req~formalcd-metamodel-realization~1]
theorem ordinary_satisfaction (valid : image.Valid (BendStructure.Registry.encode R).name) :
    (selector D bank image valid).Evidence ((context D).toOrdinary (context_valid D))
      ((binding D bank image valid).precompose BendMetamodelShape.arityMap).map.code ↔
      (Metamodel.interpretation (Metamodel.Realization.context D)).Satisfies (Metamodel.Realization.encode D) ad :=
  ⟨fun _ => Metamodel.Realization.satisfies_arities D,fun _ => satisfies_arities D bank image valid⟩

end FormalCD.BendCanonicalArities
