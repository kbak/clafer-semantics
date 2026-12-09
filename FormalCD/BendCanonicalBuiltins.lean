module

public import DPGraph.BendPredicateInterpretation
public import FormalCD.BendRealizationArrows
public import FormalCD.Metamodel.Realization.Correctness

/-! The remaining Figure 21c built-ins on the actual canonical full binding.
SoSyM §6.1.3, Table 3, Appendix 1 and accepted Q8. All original link identities
and literal ambient identities are retained. Source support, bag separation,
source satisfiability and a target model are not premises. -/

@[expose] public section
universe v e f s p h av ae
namespace FormalCD.BendCanonicalBuiltins
open CategoryTheory DPGraph DPGraph.Predicates BendAmbientGraph BendReferentImage Metamodel
open BendTaggedExtents BendRealizationArrows

variable {Voc : Vocabulary.{s,av,ae}} {R : Registry.{p}}
  (D : CDOver.{s,av,ae,p,v,e} Voc R) {F : Type f} {H : Type h}
  (bank : F ≃ Metamodel.Realization.Declared D) (image : Image R.Id BendName.Name H)

-- [impl->req~formalcd-metamodel-realization~1]
noncomputable def model (valid : image.Valid (BendStructure.Registry.encode R).name) :
    Metamodel.graph ⥤q semanticGraph.{_,max av ae} (SourceAmbient (F := F) (H := H) D) :=
  (BendMetamodelShape.Bridge.backward BendMetamodelShape.shapeEquiv).comp (binding D bank image valid).decode

-- [proof->req~formalcd-metamodel-realization~1]
noncomputable def nodeEquiv (valid : image.Valid (BendStructure.Registry.encode R).name) (n : Node) :
    Metamodel.objects (model D bank image valid) n ≃ Metamodel.Realization.extent D n where
  toFun x := ⟨toOriginal D bank x.val,(source_extents D bank image valid n x.val).mp x.property⟩
  invFun x := ⟨(ambientEquiv D bank).symm x.val,
    (source_extents D bank image valid n _).mpr (by simpa only [Equiv.apply_symm_apply] using x.property)⟩
  left_inv x := Subtype.ext ((ambientEquiv D bank).symm_apply_apply x.val)
  right_inv x := Subtype.ext ((ambientEquiv D bank).apply_symm_apply x.val)

-- [proof->req~span-representation~1]
noncomputable def linkEquiv (valid : image.Valid (BendStructure.Registry.encode R).name)
    {a b : Node} (edge : Edge a b) :
    ((model D bank image valid).map edge).Link ≃ ((Metamodel.Realization.encode D).map edge).Link := by
  cases edge <;> exact (encodingIso D bank image valid _).equiv

-- [proof->req~span-representation~1]
theorem link_source (valid : image.Valid (BendStructure.Registry.encode R).name)
    {a b : Node} (edge : Edge a b) (x : ((model D bank image valid).map edge).Link) :
    ((Metamodel.Realization.encode D).map edge).source (linkEquiv D bank image valid edge x) =
      nodeEquiv D bank image valid a (((model D bank image valid).map edge).source x) := by
  apply Subtype.ext
  cases edge <;> exact (encodingIso D bank image valid _).source_eq x

-- [proof->req~span-representation~1]
theorem link_target (valid : image.Valid (BendStructure.Registry.encode R).name)
    {a b : Node} (edge : Edge a b) (x : ((model D bank image valid).map edge).Link) :
    ((Metamodel.Realization.encode D).map edge).target (linkEquiv D bank image valid edge x) =
      nodeEquiv D bank image valid b (((model D bank image valid).map edge).target x) := by
  apply Subtype.ext
  cases edge <;> exact (encodingIso D bank image valid _).target_eq x

-- [proof->req~predicate-unary-maps~1]
theorem single_iff (valid : image.Valid (BendStructure.Registry.encode R).name)
    {a b : Node} (edge : Edge a b) :
    SingleValued ((model D bank image valid).map edge) ↔
      SingleValued ((Metamodel.Realization.encode D).map edge) := by
  constructor
  · intro single x y same
    obtain ⟨x,rfl⟩ := (linkEquiv D bank image valid edge).surjective x
    obtain ⟨y,rfl⟩ := (linkEquiv D bank image valid edge).surjective y
    rw [link_source,link_source] at same
    exact congrArg (linkEquiv D bank image valid edge)
      (single ((nodeEquiv D bank image valid a).injective same))
  · intro single x y same
    apply (linkEquiv D bank image valid edge).injective
    apply single
    rw [link_source,link_source,same]

-- [proof->req~predicate-unary-maps~1]
theorem total_iff (valid : image.Valid (BendStructure.Registry.encode R).name)
    {a b : Node} (edge : Edge a b) :
    Total ((model D bank image valid).map edge) ↔
      Total ((Metamodel.Realization.encode D).map edge) := by
  constructor
  · intro total x
    obtain ⟨x,rfl⟩ := (nodeEquiv D bank image valid a).surjective x
    obtain ⟨l,hl⟩ := total x
    exact ⟨linkEquiv D bank image valid edge l,(link_source D bank image valid edge l).trans
      (congrArg (nodeEquiv D bank image valid a) hl)⟩
  · intro total x
    obtain ⟨l,hl⟩ := total (nodeEquiv D bank image valid a x)
    obtain ⟨l,rfl⟩ := (linkEquiv D bank image valid edge).surjective l
    refine ⟨l,(nodeEquiv D bank image valid a).injective ?_⟩
    exact (link_source D bank image valid edge l).symm.trans hl

-- [proof->req~predicate-unary-maps~1]
theorem set_iff (valid : image.Valid (BendStructure.Registry.encode R).name)
    {a b : Node} (edge : Edge a b) :
    SetValued ((model D bank image valid).map edge) ↔
      SetValued ((Metamodel.Realization.encode D).map edge) := by
  constructor
  · intro single x y same
    obtain ⟨x,rfl⟩ := (linkEquiv D bank image valid edge).surjective x
    obtain ⟨y,rfl⟩ := (linkEquiv D bank image valid edge).surjective y
    apply congrArg (linkEquiv D bank image valid edge)
    apply single
    apply Prod.ext
    · apply (nodeEquiv D bank image valid a).injective
      rw [←link_source,←link_source]
      exact congrArg Prod.fst same
    · apply (nodeEquiv D bank image valid b).injective
      rw [←link_target,←link_target]
      exact congrArg Prod.snd same
  · intro single x y same
    apply (linkEquiv D bank image valid edge).injective
    apply single
    apply Prod.ext
    · change ((Metamodel.Realization.encode D).map edge).source _ = ((Metamodel.Realization.encode D).map edge).source _
      rw [link_source,link_source]
      exact congrArg (nodeEquiv D bank image valid a) (congrArg Prod.fst same)
    · change ((Metamodel.Realization.encode D).map edge).target _ = ((Metamodel.Realization.encode D).map edge).target _
      rw [link_target,link_target]
      exact congrArg (nodeEquiv D bank image valid b) (congrArg Prod.snd same)

-- The ambient equivalence is the same at both ends; endpoint renaming cannot
-- silently turn a nonliteral function into an inclusion.
-- [proof->req~predicate-unary-maps~1]
theorem inclusion_iff (valid : image.Valid (BendStructure.Registry.encode R).name)
    {a b : Node} (edge : Edge a b) :
    Inclusion ((model D bank image valid).map edge) ↔
      Inclusion ((Metamodel.Realization.encode D).map edge) := by
  constructor
  · rintro ⟨⟨single,total⟩,literal⟩
    refine ⟨⟨(single_iff D bank image valid edge).mp single,(total_iff D bank image valid edge).mp total⟩,?_⟩
    intro l
    obtain ⟨l,rfl⟩ := (linkEquiv D bank image valid edge).surjective l
    rw [link_target,link_source]
    exact congrArg (toOriginal D bank) (literal l)
  · rintro ⟨⟨single,total⟩,literal⟩
    refine ⟨⟨(single_iff D bank image valid edge).mpr single,(total_iff D bank image valid edge).mpr total⟩,?_⟩
    intro l
    apply (ambientEquiv D bank).injective
    exact (congrArg Subtype.val (link_target D bank image valid edge l)).symm.trans
      ((literal (linkEquiv D bank image valid edge l)).trans (congrArg Subtype.val (link_source D bank image valid edge l)))

-- [proof->req~predicate-cover~1]
theorem cover_iff (valid : image.Valid (BendStructure.Registry.encode R).name)
    {n : Nat} (diagram : Arity.fanIn n ⥤q Metamodel.graph) :
    Cover (fun i => (diagram.comp (model D bank image valid)).map (Arity.InEdge.edge i)) ↔
      Cover (fun i => (diagram.comp (Metamodel.Realization.encode D)).map (Arity.InEdge.edge i)) := by
  constructor
  · intro cover x
    obtain ⟨x,rfl⟩ := (nodeEquiv D bank image valid (diagram.obj .center)).surjective x
    obtain ⟨i,l,hl⟩ := cover x
    exact ⟨i,linkEquiv D bank image valid (diagram.map (Arity.InEdge.edge i)) l,
      (link_target D bank image valid _ l).trans (congrArg (nodeEquiv D bank image valid _) hl)⟩
  · intro cover x
    obtain ⟨i,l,hl⟩ := cover (nodeEquiv D bank image valid (diagram.obj .center) x)
    obtain ⟨l,rfl⟩ := (linkEquiv D bank image valid (diagram.map (Arity.InEdge.edge i))).surjective l
    exact ⟨i,l,(nodeEquiv D bank image valid _).injective ((link_target D bank image valid _ l).symm.trans hl)⟩

-- [proof->req~predicate-disjointness~1]
theorem disjoint_iff (valid : image.Valid (BendStructure.Registry.encode R).name)
    {n : Nat} (diagram : Arity.fanIn n ⥤q Metamodel.graph) :
    Disjoint (fun i => (diagram.comp (model D bank image valid)).map (Arity.InEdge.edge i)) ↔
      Disjoint (fun i => (diagram.comp (Metamodel.Realization.encode D)).map (Arity.InEdge.edge i)) := by
  constructor
  · intro disjoint i j distinct l m same
    obtain ⟨l,rfl⟩ := (linkEquiv D bank image valid (diagram.map (Arity.InEdge.edge i))).surjective l
    obtain ⟨m,rfl⟩ := (linkEquiv D bank image valid (diagram.map (Arity.InEdge.edge j))).surjective m
    apply disjoint i j distinct l m
    apply (nodeEquiv D bank image valid (diagram.obj .center)).injective
    exact (link_target D bank image valid _ l).symm.trans (same.trans (link_target D bank image valid _ m))
  · intro disjoint i j distinct l m same
    apply disjoint i j distinct (linkEquiv D bank image valid (diagram.map (Arity.InEdge.edge i)) l)
      (linkEquiv D bank image valid (diagram.map (Arity.InEdge.edge j)) m)
    exact (link_target D bank image valid _ l).trans
      ((congrArg (nodeEquiv D bank image valid (diagram.obj .center)) same).trans
        (link_target D bank image valid _ m).symm)

-- [proof->req~formalcd-metamodel-realization~1]
theorem classifiers_cover (valid : image.Valid (BendStructure.Registry.encode R).name) :
    Cover (fun i => (Metamodel.classifiers.comp (model D bank image valid)).map (Arity.InEdge.edge i)) :=
  (cover_iff D bank image valid Metamodel.classifiers).mpr (Metamodel.Realization.classifiers_cover D)

-- [proof->req~formalcd-metamodel-realization~1]
theorem classifiers_disjoint (valid : image.Valid (BendStructure.Registry.encode R).name) :
    Disjoint (fun i => (Metamodel.classifiers.comp (model D bank image valid)).map (Arity.InEdge.edge i)) :=
  (disjoint_iff D bank image valid Metamodel.classifiers).mpr (Metamodel.Realization.classifiers_disjoint D)

-- [proof->req~formalcd-metamodel-realization~1]
theorem predefined_cover (valid : image.Valid (BendStructure.Registry.encode R).name) :
    Cover (fun i => (Metamodel.predefinedKinds.comp (model D bank image valid)).map (Arity.InEdge.edge i)) :=
  (cover_iff D bank image valid Metamodel.predefinedKinds).mpr (Metamodel.Realization.predefined_cover D)

-- [proof->req~formalcd-metamodel-realization~1]
theorem predefined_disjoint (valid : image.Valid (BendStructure.Registry.encode R).name) :
    Disjoint (fun i => (Metamodel.predefinedKinds.comp (model D bank image valid)).map (Arity.InEdge.edge i)) :=
  (disjoint_iff D bank image valid Metamodel.predefinedKinds).mpr (Metamodel.Realization.predefined_disjoint D)

/-- The twenty-six unconditional built-ins. Names/arity and the two conditional
support/key declarations are separate obligations, not smuggled into this set. -/
-- [impl->req~formalcd-metamodel-realization~1]
def IsBuiltin : Declaration → Prop
  | .argsTotal | .key | .nd | .ad => False
  | _ => True

-- [proof->req~formalcd-metamodel-realization~1]
theorem builtin_exact (valid : image.Valid (BendStructure.Registry.encode R).name)
    (C : Metamodel.Context.{p,s,av,ae,v,e,_,max av ae} R Voc.signature D.carrier (SourceAmbient (F := F) (H := H) D))
    (d : Declaration) (builtin : IsBuiltin d) :
    (Metamodel.interpretation C).Satisfies (model D bank image valid) (declaration d) ↔
      (Metamodel.interpretation (Metamodel.Realization.context D)).Satisfies (Metamodel.Realization.encode D) (declaration d) := by
  cases d
  case predefStrIn => exact inclusion_iff D bank image valid Edge.predefStrIn
  case classIn => exact inclusion_iff D bank image valid Edge.classIn
  case mapIn => exact inclusion_iff D bank image valid Edge.mapIn
  case predefIn => exact inclusion_iff D bank image valid Edge.predefIn
  case singIn => exact inclusion_iff D bank image valid Edge.singIn
  case domIn => exact inclusion_iff D bank image valid Edge.domIn
  case inclIn => exact inclusion_iff D bank image valid Edge.inclIn
  case nameSet => exact set_iff D bank image valid Edge.name
  case nameTotal => exact total_iff D bank image valid Edge.name
  case nameSingle => exact single_iff D bank image valid Edge.name
  case predefNameSet => exact set_iff D bank image valid Edge.predefName
  case predefNameTotal => exact total_iff D bank image valid Edge.predefName
  case predefNameSingle => exact single_iff D bank image valid Edge.predefName
  case soSet => exact set_iff D bank image valid Edge.so
  case soTotal => exact total_iff D bank image valid Edge.so
  case soSingle => exact single_iff D bank image valid Edge.so
  case taSet => exact set_iff D bank image valid Edge.ta
  case taTotal => exact total_iff D bank image valid Edge.ta
  case taSingle => exact single_iff D bank image valid Edge.ta
  case predSet => exact set_iff D bank image valid Edge.pred
  case predTotal => exact total_iff D bank image valid Edge.pred
  case predSingle => exact single_iff D bank image valid Edge.pred
  case classifiersCover => exact cover_iff D bank image valid Metamodel.classifiers
  case classifiersDisjoint => exact disjoint_iff D bank image valid Metamodel.classifiers
  case predefinedCover => exact cover_iff D bank image valid Metamodel.predefinedKinds
  case predefinedDisjoint => exact disjoint_iff D bank image valid Metamodel.predefinedKinds
  case argsTotal | key | nd | ad => cases builtin

-- [proof->req~formalcd-metamodel-realization~1]
theorem other_declarations (valid : image.Valid (BendStructure.Registry.encode R).name)
    (C : Metamodel.Context.{p,s,av,ae,v,e,_,max av ae} R Voc.signature D.carrier (SourceAmbient (F := F) (H := H) D))
    (d : Declaration) (builtin : IsBuiltin d) :
    (Metamodel.interpretation C).Satisfies (model D bank image valid) (declaration d) :=
  (builtin_exact D bank image valid C d builtin).mpr
    (Metamodel.Realization.other_declarations D d
      (fun eq => by subst d; cases builtin) (fun eq => by subst d; cases builtin))

/-- Native interpretation restrictions do not inspect a context's external
name/arity descriptor. Both contexts retain their original meanings. -/
-- [proof->req~formalcd-metamodel-realization~1]
theorem context_independent (valid : image.Valid (BendStructure.Registry.encode R).name)
    (C C' : Metamodel.Context.{p,s,av,ae,v,e,_,max av ae} R Voc.signature D.carrier (SourceAmbient (F := F) (H := H) D))
    (d : Declaration) (builtin : IsBuiltin d) :
    (Metamodel.interpretation C).Satisfies (model D bank image valid) (declaration d) ↔
      (Metamodel.interpretation C').Satisfies (model D bank image valid) (declaration d) :=
  (builtin_exact D bank image valid C d builtin).trans (builtin_exact D bank image valid C' d builtin).symm

-- Only this finite declaration inventory is enumerated, not any source carrier.
def builtins : List Declaration := [
.predefStrIn, .classIn, .mapIn, .predefIn, .singIn, .domIn, .inclIn, .nameSet, .nameTotal, .nameSingle, .predefNameSet, .predefNameTotal, .predefNameSingle, .soSet, .soTotal, .soSingle, .taSet, .taTotal, .taSingle, .predSet, .predTotal, .predSingle, .classifiersCover, .classifiersDisjoint, .predefinedCover, .predefinedDisjoint]

-- [proof->req~formalcd-metamodel-realization~1]
theorem builtins_count : builtins.length = 26 := rfl

-- [proof->req~formalcd-metamodel-realization~1]
theorem builtins_complete (d : Declaration) : d ∈ builtins ↔ IsBuiltin d := by
  cases d <;> simp [builtins,IsBuiltin]

-- A selected full built-in packet uses exactly the original descriptor at
-- every bound edge, with all vertex assignments preserved.
-- [impl->req~formalcd-metamodel-realization~1]
def packet {p : Predicates.Symbol} (selected : Predicates.signature.arity p ⥤q Metamodel.graph) :
    BendPredicateInterpretation.Packet.{_,max av ae} (SourceAmbient (F := F) (H := H) D) p where
  vertex x := object D image (selected.obj x)
  edge e := BendPredicateInterpretation.Edge.ofArrow (descriptor D bank image (selected.map e)) rfl rfl

-- [proof->req~formalcd-metamodel-realization~1]
theorem packet_valid (valid : image.Valid (BendStructure.Registry.encode R).name)
    {p : Predicates.Symbol} (selected : Predicates.signature.arity p ⥤q Metamodel.graph) :
    (packet D bank image selected).Valid where
  vertices x := vertex_valid _ _ _ _ valid _
  edges e := by
    change (BendPredicateInterpretation.Edge.ofArrow (descriptor D bank image (selected.map e)) rfl rfl).Valid
    rw [BendPredicateInterpretation.Edge.Valid,BendPredicateInterpretation.Edge.arrow_ofArrow]
    exact descriptor_valid D bank image valid _

-- [proof->req~formalcd-metamodel-realization~1]
theorem model_span (valid : image.Valid (BendStructure.Registry.encode R).name)
    {a b : Node} (edge : Edge a b) :
    (model D bank image valid).map edge =
      (descriptor D bank image edge).decode (descriptor_valid D bank image valid edge) := by
  cases edge <;> rfl

-- [proof->req~formalcd-formula-identity~1]
theorem packet_diagram (valid : image.Valid (BendStructure.Registry.encode R).name)
    {p : Predicates.Symbol} (selected : Predicates.signature.arity p ⥤q Metamodel.graph) :
    (packet D bank image selected).diagram (packet_valid D bank image valid selected) =
      selected.comp (model D bank image valid) := by
  apply Prefunctor.ext
    (F := (packet D bank image selected).diagram (packet_valid D bank image valid selected))
    (G := selected.comp (model D bank image valid)) (fun _ => rfl)
  intro a b edge
  change ((BendPredicateInterpretation.Edge.ofArrow (descriptor D bank image (selected.map edge)) rfl rfl).arrow).decode _ = _
  exact (model_span D bank image valid (selected.map edge)).symm

/-- Exact interpretation of native dispatch on the actual full selected packet.
This holds for every built-in symbol, not just the twenty-six proved instances. -/
-- [proof->req~predicate-interpretation~1]
theorem primitive_exact (valid : image.Valid (BendStructure.Registry.encode R).name)
    {p : Predicates.Symbol} (selected : Predicates.signature.arity p ⥤q Metamodel.graph) :
    (packet D bank image selected).Primitive p (packet_valid D bank image valid selected) ↔
      (Predicates.interpretation _).Satisfies (model D bank image valid) ⟨p,selected⟩ := by
  rw [BendPredicateInterpretation.Packet.primitive_exact,packet_diagram]
  rfl

/-- Every independently consumed native source packet describes the same
metadata, registry-name image, decoder and argument evaluation. -/
-- [proof->req~formalcd-realization-boundaries~1]
theorem unary_inputs_exact : Nonempty (Fin 2 → BendRealizationArrows.Inputs D bank image) ↔
    image.Valid (BendStructure.Registry.encode R).name := by
  constructor
  · rintro ⟨inputs⟩
    exact (BendRealizationArrows.inputs_exact D bank image).mp ⟨inputs 0⟩
  · intro valid
    obtain ⟨inputs⟩ := (BendRealizationArrows.inputs_exact D bank image).mpr valid
    exact ⟨fun _ => inputs⟩

-- [proof->req~formalcd-realization-boundaries~1]
theorem inclusion_inputs_exact : Nonempty (Fin 3 → BendRealizationArrows.Inputs D bank image) ↔
    image.Valid (BendStructure.Registry.encode R).name := by
  constructor
  · rintro ⟨inputs⟩
    exact (BendRealizationArrows.inputs_exact D bank image).mp ⟨inputs 0⟩
  · intro valid
    obtain ⟨inputs⟩ := (BendRealizationArrows.inputs_exact D bank image).mpr valid
    exact ⟨fun _ => inputs⟩

-- Kind and annotation observations do not require naming injectivity or any
-- formula support, nor do they assert a discipline/model as an input.
structure PartitionInputs where
  registry : (BendStructure.Registry.encode R).Live
  annotations : ∀ v, {i // i = D.predefined v}
  refinement : ∀ v, {i // i = D.predefined v}
  admission_annotations : ∀ v, {i // i = D.predefined v}

-- [proof->req~formalcd-realization-boundaries~1]
theorem partition_inputs : Nonempty (PartitionInputs D) := by
  obtain ⟨registry⟩ := BendStructure.Registry.live_exact (BendStructure.Registry.encode R)
  exact ⟨⟨registry,fun _ => ⟨_,rfl⟩,fun _ => ⟨_,rfl⟩,fun _ => ⟨_,rfl⟩⟩⟩

/-- A chosen built-in declaration yields its actual native-dispatch meaning.
The matching equation is the complete ordinary formula, not an arrow bag. -/
-- [proof->req~formalcd-metamodel-realization~1]
-- [proof->req~formalcd-formula-identity~1]
theorem builtin_primitive (valid : image.Valid (BendStructure.Registry.encode R).name)
    (C : Metamodel.Context.{p,s,av,ae,v,e,_,max av ae} R Voc.signature D.carrier (SourceAmbient (F := F) (H := H) D))
    (d : Declaration) (builtin : IsBuiltin d) {symbol : Predicates.Symbol}
    (selected : Predicates.signature.arity symbol ⥤q Metamodel.graph)
    (formula_eq : declaration d = Metamodel.vocabulary.embed ⟨symbol,selected⟩) :
    (packet D bank image selected).Primitive symbol (packet_valid D bank image valid selected) := by
  apply (primitive_exact D bank image valid selected).mpr
  have holds := other_declarations D bank image valid C d builtin
  rw [formula_eq] at holds
  exact holds

end FormalCD.BendCanonicalBuiltins
