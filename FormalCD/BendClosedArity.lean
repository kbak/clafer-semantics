module

public import DPGraph.BendSemanticViews
public import FormalCD.BendCanonicalModel

/-! Closed canonical arity contexts, SoSyM §6.1.3/Figure 21c.
The reference binding and original semantic heads are fixed source data.
Canonical/missing proof alternatives implement the ordinary equality-tested
selector on every admitted full reference-domain binding. A support isomorphism
alone never identifies a default head with another canonical reference. -/

@[expose] public section
universe s av ae v e u w v' e' p
namespace FormalCD.BendClosedArity
open CategoryTheory DPGraph DPGraph.Predicates Metamodel
open BendArityDiscipline BendAmbientGraph

namespace Projection
variable {G : BendMorphism.Graph.{v,e}} {U : Type u}

def binding (b : BendSemanticViews.Binding.{u,v,w,e} G U) :
    BendAmbientGraph.Binding.{u,w,v,e} G U where
  map :=
    { code := ⟨b.map.code.vertex,fun e => (b.map.code.edge e).raw⟩
      valid := b.map.valid }
  admitted := ⟨b.admitted.vertices,fun e => (b.admitted.arrows e).raw⟩

/-- This is the fixed support realization stored in the arrow data. -/
-- [proof->req~span-representation~1]
noncomputable def arrow (b : BendSemanticViews.Binding.{u,v,w,e} G U)
    {x y : G.carrier} (e : x ⟶ y) :
    Span.Iso (Arrow.ambient ((binding b).decode.map e))
      (Arrow.ambient (b.decode.map e)) :=
  BendSemanticViews.Realization.toIso _ _ _ (b.admitted.arrows e.val).realization

noncomputable def typedArrow (b : BendSemanticViews.Binding.{u,v,w,e} G U)
    {x y : G.carrier} (e : x ⟶ y) :
    Span.Iso ((binding b).decode.map e) (b.decode.map e) where
  equiv := (arrow b e).equiv
  source_eq x := Subtype.ext ((arrow b e).source_eq x)
  target_eq x := Subtype.ext ((arrow b e).target_eq x)

/-- All vertices, including isolated vertices, and all original link actions
are retained by the fixed projection. This is not literal span equality. -/
-- [proof->req~formalcd-metamodel-disciplines~1]
noncomputable def correspondence (b : BendSemanticViews.Binding.{u,0,w,0} BendMetamodelShape.arityShape U) :
    Correspondence
      ((BendMetamodelShape.Bridge.backward BendMetamodelShape.arityEquiv).comp (binding b).decode)
      ((BendMetamodelShape.Bridge.backward BendMetamodelShape.arityEquiv).comp b.decode) where
  vertices _ := rfl
  arrows edge := arrow b ((BendMetamodelShape.Bridge.backward BendMetamodelShape.arityEquiv).map edge)

noncomputable def packet (b : BendAmbientGraph.Binding.{u,w,0,0} BendMetamodelShape.arityShape U) :
    BendArityDiscipline.Packet.{u,w} U where
  formulas := b.map.code.vertex .formula
  symbols := b.map.code.vertex .signature
  maps := b.map.code.vertex .map
  classes := b.map.code.vertex .class
  so := ⟨b.map.code.edge .so,b.map.valid.1 .so,b.map.valid.2 .so⟩
  ta := ⟨b.map.code.edge .ta,b.map.valid.1 .ta,b.map.valid.2 .ta⟩
  args := ⟨b.map.code.edge .args,b.map.valid.1 .args,b.map.valid.2 .args⟩
  pred := ⟨b.map.code.edge .pred,b.map.valid.1 .pred,b.map.valid.2 .pred⟩

theorem packet_same (b : BendAmbientGraph.Binding.{u,w,0,0} BendMetamodelShape.arityShape U) :
    (packet b).binding.Same b.map.code := by
  constructor
  · intro x; cases x <;> rfl
  · intro x; cases x <;> rfl

theorem packet_admitted (b : BendAmbientGraph.Binding.{u,w,0,0} BendMetamodelShape.arityShape U) :
    (packet b).Admitted := by
  rw [BendArityDiscipline.Packet.Admitted,
    (BendMorphism.Code.same_iff_eq _ _).mp (packet_same b)]
  exact b.admitted

noncomputable def admittedPacket (b : BendAmbientGraph.Binding.{u,w,0,0} BendMetamodelShape.arityShape U) :
    BendDisciplineInterpretation.AdmittedPacket.{u,w} U := ⟨packet b,packet_admitted b⟩

theorem packet_decode (b : BendAmbientGraph.Binding.{u,w,0,0} BendMetamodelShape.arityShape U) :
    (admittedPacket b).decode =
      (BendMetamodelShape.Bridge.backward BendMetamodelShape.arityEquiv).comp b.decode :=
  congrArg ((BendMetamodelShape.Bridge.backward BendMetamodelShape.arityEquiv).comp)
    (BendAmbientGraph.Binding.same_decode _ b (packet_same b))

noncomputable def diagram (b : BendSemanticViews.Binding.{u,0,w,0} BendMetamodelShape.arityShape U) :=
  (BendMetamodelShape.Bridge.backward BendMetamodelShape.arityEquiv).comp b.decode

noncomputable def packetCorrespondence (b : BendSemanticViews.Binding.{u,0,w,0} BendMetamodelShape.arityShape U) :
    Correspondence (admittedPacket (binding b)).decode (diagram b) :=
  (packet_decode (binding b)).symm ▸ correspondence b

-- [proof->req~formalcd-formula-identity~1]
theorem diagram_same (a b : BendSemanticViews.Binding.{u,0,w,0} BendMetamodelShape.arityShape U) :
    a.Same b ↔ diagram a = diagram b := by
  rw [BendSemanticViews.Binding.same_exact]
  constructor
  · intro same; exact congrArg ((BendMetamodelShape.Bridge.backward BendMetamodelShape.arityEquiv).comp) same
  · intro same
    have eq := congrArg ((BendMetamodelShape.Bridge.forward BendMetamodelShape.arityEquiv).comp) same
    simpa only [diagram,← Prefunctor.comp_assoc,BendMetamodelShape.Bridge.native_roundtrip,
      Prefunctor.id_comp] using eq

end Projection

namespace Ordinary
variable {σ : Signature.{s,av,ae}} {G : Quiv.{v,e}} {U : Type u}

-- [impl->req~formalcd-metamodel-disciplines~1]
def Closed (C : ArityContext σ G U) (fixed : arityShape ⥤q semanticGraph.{u,w} U)
    (descriptor : ArityDescriptor (σ := σ) (G := G) fixed)
    (d : arityShape ⥤q semanticGraph.{u,w} U) : Prop :=
  (fixed = d ∧ ArityDiscipline C fixed descriptor) ∨
    ArityDiscipline C d (ArityDescriptor.missing d)

noncomputable def choose (fixed : arityShape ⥤q semanticGraph.{u,w} U)
    (descriptor : ArityDescriptor (σ := σ) (G := G) fixed)
    (d : arityShape ⥤q semanticGraph.{u,w} U) : ArityDescriptor (σ := σ) (G := G) d := by
  classical
  exact if h : d = fixed then h.symm ▸ descriptor else ArityDescriptor.missing d

-- [proof->req~formalcd-realization-boundaries~1]
theorem missing_empty (C : ArityContext σ G U) (d : arityShape ⥤q semanticGraph.{u,w} U)
    (missing : ArityDiscipline C d (ArityDescriptor.missing d)) : IsEmpty (objects d .formula) := by
  constructor
  intro f
  rcases missing.formulas f with ⟨candidate,eq,_⟩
  cases eq

-- [proof->req~formalcd-metamodel-disciplines~1]
theorem missing_replace (C : ArityContext σ G U) (d : arityShape ⥤q semanticGraph.{u,w} U)
    (missing : ArityDiscipline C d (ArityDescriptor.missing d))
    (descriptor : ArityDescriptor (σ := σ) (G := G) d) : ArityDiscipline C d descriptor := by
  let := missing_empty C d missing
  exact ⟨missing.classes,missing.maps,missing.symbols,missing.sources,missing.targets,fun f => isEmptyElim f⟩

-- [proof->req~formalcd-metamodel-disciplines~1]
theorem closed_exact (C : ArityContext σ G U) (fixed : arityShape ⥤q semanticGraph.{u,w} U)
    (descriptor : ArityDescriptor (σ := σ) (G := G) fixed)
    (d : arityShape ⥤q semanticGraph.{u,w} U) :
    Closed C fixed descriptor d ↔ ArityDiscipline C d (choose fixed descriptor d) := by
  classical
  by_cases same : d = fixed
  · subst d
    have selection : choose fixed descriptor fixed = descriptor := by simp [choose]
    rw [selection]
    unfold Closed
    exact ⟨fun h => h.elim (fun h => h.2) (fun h => missing_replace C fixed h descriptor),fun h => Or.inl ⟨rfl,h⟩⟩
  · have selection : choose fixed descriptor d = ArityDescriptor.missing d := by simp [choose,same]
    rw [selection]
    unfold Closed
    exact ⟨fun h => h.elim (fun h => (same h.1.symm).elim) id,Or.inr⟩

end Ordinary

namespace Correspondence
variable {σ : Signature.{s,av,ae}} {G : Quiv.{v,e}} {U : Type u}
  {d : arityShape ⥤q semanticGraph.{u,w} U} {d' : arityShape ⥤q semanticGraph.{u,w} U}

theorem missing (c : BendArityDiscipline.Correspondence d d') :
    c.descriptor (ArityDescriptor.missing (σ := σ) (G := G) d) = ArityDescriptor.missing d' := rfl

-- [proof->req~formalcd-metamodel-disciplines~1]
theorem missing_exact (c : BendArityDiscipline.Correspondence d d') (context : ArityContext σ G U) :
    ArityDiscipline context d' (ArityDescriptor.missing d') ↔
      ArityDiscipline context d (ArityDescriptor.missing d) :=
  c.discipline_exact context (ArityDescriptor.missing d)
end Correspondence

namespace Closed
variable {Id : Type p} {σ : Signature.{s,av,ae}} {G : Quiv.{v,e}} {U : Type u}

/-- The admitted form of the native fixed context. The certificates are exactly
`Context.Valid`; choosing a reference or descriptor asserts no discipline. -/
-- [impl->req~formalcd-metamodel-disciplines~1]
structure Context (Id : Type p) (σ : Signature.{s,av,ae}) (G : Quiv.{v,e}) (U : Type u) where
  names : BendNameDiscipline.Code U Id
  arities : BendArityDiscipline.Context σ G U
  arities_valid : arities.Valid
  packet : BendDisciplineInterpretation.AdmittedPacket.{u,w} U
  descriptor : BendFiberDescriptor.Code (σ := σ) (G := G) packet.decode
  reference : BendSemanticViews.Binding.{u,0,w,0} BendMetamodelShape.arityShape U
  projection : (Projection.binding reference).map.code.Same packet.val.binding

namespace Context
variable (c : Context.{s,av,ae,v,e,u,w,p} Id σ G U)

noncomputable def ordinary : ArityContext σ G U := c.arities.toOrdinary c.arities_valid
noncomputable def fixed := Projection.diagram c.reference

theorem projection_decode : c.packet.decode =
    (BendMetamodelShape.Bridge.backward BendMetamodelShape.arityEquiv).comp
      (Projection.binding c.reference).decode :=
  congrArg ((BendMetamodelShape.Bridge.backward BendMetamodelShape.arityEquiv).comp)
    (BendAmbientGraph.Binding.same_decode _ _ ⟨fun x => (c.projection.1 x).symm,fun x => (c.projection.2 x).symm⟩)

noncomputable def correspondence : BendArityDiscipline.Correspondence c.packet.decode c.fixed :=
  c.projection_decode.symm ▸ Projection.correspondence c.reference

/-- The selected candidate is preserved, and only the original occurrence index
is reindexed by the fixed support realization. -/
noncomputable def selected : ArityDescriptor (σ := σ) (G := G) c.fixed :=
  c.correspondence.descriptor c.descriptor.decode

-- [proof->req~formalcd-formula-identity~1]
theorem selected_candidate (f : objects c.fixed .formula) :
    c.selected.candidate f = c.descriptor.decode.candidate ((c.correspondence.object .formula).symm f) := rfl

-- [proof->req~formalcd-formula-identity~1]
theorem selected_index (f : objects c.fixed .formula) (candidate : Metamodel.Candidate σ G)
    (l : (c.fixed.map ArityEdge.args).toFamily.Index f) :
    c.selected.index f candidate l = c.descriptor.decode.index
      ((c.correspondence.object .formula).symm f) candidate
      ((c.correspondence.fiber ArityEdge.args ((c.correspondence.object .formula).symm f) f rfl).symm l) := rfl

-- [proof->req~formalcd-metamodel-disciplines~1]
theorem canonical_exact : Nonempty (BendFiberDescriptor.Meaning c.ordinary c.packet.decode c.descriptor) ↔
    ArityDiscipline c.ordinary c.fixed c.selected :=
  (BendFiberDescriptor.meaning_exact _ _ _).trans (c.correspondence.discipline_exact _ _).symm
end Context

-- [impl->req~formalcd-metamodel-disciplines~1]
def Primitive (c : Context.{s,av,ae,v,e,u,w,p} Id σ G U)
    (b : BendSemanticViews.Binding.{u,0,w,0} BendMetamodelShape.arityShape U) : Prop :=
  (c.reference.Same b ∧ Nonempty (BendFiberDescriptor.Meaning c.ordinary c.packet.decode c.descriptor)) ∨
  ∃ packet : BendDisciplineInterpretation.AdmittedPacket.{u,w} U,
    (Projection.binding b).map.code.Same packet.val.binding ∧
    Nonempty (BendFiberDescriptor.Meaning c.ordinary packet.decode
      (BendFiberDescriptor.Code.encode (ArityDescriptor.missing packet.decode)))

theorem packet_same_decode (b : BendSemanticViews.Binding.{u,0,w,0} BendMetamodelShape.arityShape U)
    (packet : BendDisciplineInterpretation.AdmittedPacket.{u,w} U)
    (same : (Projection.binding b).map.code.Same packet.val.binding) :
    packet.decode = (Projection.admittedPacket (Projection.binding b)).decode := by
  apply congrArg BendDisciplineInterpretation.AdmittedPacket.decode
  apply Subtype.ext
  apply BendArityDiscipline.Packet.binding_injective
  exact ⟨fun x => (same.1 x).symm.trans ((Projection.packet_same _).1 x).symm,
    fun x => (same.2 x).symm.trans ((Projection.packet_same _).2 x).symm⟩

-- [proof->req~formalcd-metamodel-disciplines~1]
theorem primitive_exact (c : Context.{s,av,ae,v,e,u,w,p} Id σ G U)
    (b : BendSemanticViews.Binding.{u,0,w,0} BendMetamodelShape.arityShape U) :
    Primitive c b ↔ Ordinary.Closed c.ordinary c.fixed c.selected (Projection.diagram b) := by
  constructor
  · intro h
    rcases h with ⟨same,proof⟩ | ⟨packet,same,proof⟩
    · exact Or.inl ⟨(Projection.diagram_same _ _).mp same,c.canonical_exact.mp proof⟩
    · apply Or.inr
      have raw := (BendFiberDescriptor.encode_meaning_exact _ _ _).mp proof
      rw [packet_same_decode b packet same] at raw
      exact (Correspondence.missing_exact (Projection.packetCorrespondence b) c.ordinary).mpr raw
  · intro h
    rcases h with ⟨same,proof⟩ | proof
    · exact Or.inl ⟨(Projection.diagram_same _ _).mpr same,c.canonical_exact.mpr proof⟩
    · refine Or.inr ⟨Projection.admittedPacket (Projection.binding b),
        ⟨fun x => ((Projection.packet_same _).1 x).symm,fun x => ((Projection.packet_same _).2 x).symm⟩,?_⟩
      apply (BendFiberDescriptor.encode_meaning_exact _ _ _).mpr
      exact (Correspondence.missing_exact (Projection.packetCorrespondence b) c.ordinary).mp proof

/-- Exactly the full raw-map equality envelope used by the native interpreter. -/
-- [impl->req~formalcd-metamodel-disciplines~1]
def Meaning (c : Context.{s,av,ae,v,e,u,w,p} Id σ G U)
    (binding : BendMorphism.Code BendMetamodelShape.arityShape (BendSemanticViews.graph.{u,w} U)) : Prop :=
  ∃ b : BendSemanticViews.Binding.{u,0,w,0} BendMetamodelShape.arityShape U,
    b.map.code.Same binding ∧ Primitive c b

-- [proof->req~formalcd-metamodel-disciplines~1]
theorem meaning_exact (c : Context.{s,av,ae,v,e,u,w,p} Id σ G U)
    (b : BendSemanticViews.Binding.{u,0,w,0} BendMetamodelShape.arityShape U) :
    Meaning c b.map.code ↔ ArityDiscipline c.ordinary (Projection.diagram b)
      (Ordinary.choose c.fixed c.selected (Projection.diagram b)) := by
  rw [← Ordinary.closed_exact]
  constructor
  · rintro ⟨other,same,proof⟩
    have sem := BendSemanticViews.Binding.same_of_raw same
    rw [← (Projection.diagram_same other b).mp sem]
    exact (primitive_exact c other).mp proof
  · intro proof
    exact ⟨b,⟨fun _ => rfl,fun _ => rfl⟩,(primitive_exact c b).mpr proof⟩

-- [proof->req~dpgraph-interpretation~1]
theorem meaning_respects (c : Context.{s,av,ae,v,e,u,w,p} Id σ G U)
    (a b : BendMorphism.Code BendMetamodelShape.arityShape (BendSemanticViews.graph.{u,w} U))
    (same : a.Same b) : Meaning c a ↔ Meaning c b := by
  rw [(BendMorphism.Code.same_iff_eq _ _).mp same]

-- [proof->req~formalcd-metamodel-disciplines~1]
theorem meaning_semantic (c : Context.{s,av,ae,v,e,u,w,p} Id σ G U)
    (a b : BendSemanticViews.Binding.{u,0,w,0} BendMetamodelShape.arityShape U)
    (same : a.Same b) : Meaning c a.map.code ↔ Meaning c b.map.code := by
  rw [meaning_exact,meaning_exact,(Projection.diagram_same a b).mp same]

namespace Interpretation
variable (c : Context.{s,av,ae,v,e,u,w,p} Id σ G U) (registry : BendStructure.Registry Id)

noncomputable def meaning (symbol : BendMetamodelShape.Symbol)
    (binding : BendMorphism.Code (BendMetamodelShape.arities symbol) (BendSemanticViews.graph.{u,w} U)) : Prop :=
  match symbol with
  | .inl p => ∃ b : BendSemanticViews.Binding.{u,0,w,0} (BendPredicateSignature.arity p) U,
      b.map.code.Same binding ∧ Nonempty (BendPredicateInterpretation.Evidence p (Projection.binding b).map.code)
  | .inr .nd => ∃ b : BendSemanticViews.Binding.{u,0,w,0} BendMetamodelShape.nameShape U,
      b.map.code.Same binding ∧ BendNameDiscipline.Meaning c.names registry (Projection.binding b)
  | .inr .ad => Meaning c binding

-- [proof->req~dpgraph-interpretation~1]
theorem meaning_respects (symbol : BendMetamodelShape.Symbol)
    (a b : BendMorphism.Code (BendMetamodelShape.arities symbol) (BendSemanticViews.graph.{u,w} U))
    (same : a.Same b) : meaning c registry symbol a ↔ meaning c registry symbol b := by
  rw [(BendMorphism.Code.same_iff_eq _ _).mp same]

noncomputable def ordinary (names : c.names.Valid) :
    Metamodel.Context.{p,s,av,ae,v,e,u,w} registry.decode σ G U where
  names := c.names.toContext registry names
  arities := c.ordinary
  describe := Ordinary.choose c.fixed c.selected

/-- Every admitted query is interpreted, including queries distinct from the
canonical reference. Builtins and name meanings retain their established laws. -/
-- [proof->req~formalcd-metamodel-disciplines~1]
theorem all_bindings (names : c.names.Valid) (p : BendMetamodelShape.Symbol)
    (b : BendSemanticViews.Binding.{u,0,w,0} (BendMetamodelShape.arities p) U) :
    meaning c registry p b.map.code ↔
      (BendMetamodelShape.symbolFrom p).comp b.decode ∈
        (Metamodel.interpretation (ordinary c registry names)).meaning p := by
  cases p with
  | inr p => cases p with
    | ad => exact Closed.meaning_exact c b
    | nd =>
      have fixed : meaning c registry (.inr .nd) b.map.code ↔
          NameDiscipline (c.names.toContext registry names) (BendMetamodelShape.nameFrom.comp (Projection.binding b).decode) := by
        constructor
        · rintro ⟨other,same,proof⟩
          have decoded := BendAmbientGraph.Binding.same_decode (Projection.binding other) (Projection.binding b)
            ⟨same.1,fun e => congrArg BendSemanticViews.Arrow.raw (same.2 e)⟩
          have h := (BendNameDiscipline.meaning_exact c.names registry names (Projection.binding other)).mp proof
          rw [decoded] at h
          exact h
        · intro proof
          exact ⟨b,⟨fun _ => rfl,fun _ => rfl⟩,
            (BendNameDiscipline.meaning_exact c.names registry names _).mpr proof⟩
      exact fixed.trans (BendNameDiscipline.selected_iso _ _ _ rfl
        (fun e => ⟨Projection.typedArrow b (BendMetamodelShape.nameFrom.map e)⟩))
  | inl p =>
    have fixed : meaning c registry (.inl p) b.map.code ↔
        (BendPredicateSignature.fromOriginal p).comp (Projection.binding b).decode ∈
          (Predicates.interpretation U).meaning p := by
      constructor
      · rintro ⟨other,same,proof⟩
        have decoded := BendAmbientGraph.Binding.same_decode (Projection.binding other) (Projection.binding b)
          ⟨same.1,fun e => congrArg BendSemanticViews.Arrow.raw (same.2 e)⟩
        have h := (BendPredicateInterpretation.evidence_exact (Projection.binding other)).mp proof
        rw [decoded] at h
        exact h
      · intro proof
        exact ⟨b,⟨fun _ => rfl,fun _ => rfl⟩,(BendPredicateInterpretation.evidence_exact _).mpr proof⟩
    exact fixed.trans (BendPredicateInterpretation.selected_iso _ _ rfl
      (fun e => ⟨Projection.typedArrow b ((BendPredicateSignature.fromOriginal p).map e)⟩))

-- [impl->req~dpgraph-interpretation~1]
noncomputable def interpretation :
    DPGraph.Interpretation BendMetamodelShape.vocabulary.signature (BendSemanticViews.graph.{u,w} U).carrier where
  meaning p := {d | meaning c registry p (BendMorphism.Map.fromPrefunctor
    (G := BendMetamodelShape.arities p) (H := BendSemanticViews.graph U) d).code}

-- [proof->req~dpgraph-interpretation~1]
theorem action (p : BendMetamodelShape.Symbol)
    (binding : BendMorphism.Map (BendMetamodelShape.arities p) (BendSemanticViews.graph.{u,w} U)) :
    binding.toPrefunctor ∈ (interpretation c registry).meaning p ↔ meaning c registry p binding.code := by
  change meaning c registry p (BendMorphism.Map.fromPrefunctor binding.toPrefunctor).code ↔ _
  rw [BendMorphism.Map.from_to]

-- [proof->req~dpgraph-interpretation~1]
theorem satisfaction {K : BendMorphism.Graph.{v',e'}} (p : BendMetamodelShape.Symbol)
    (binding : BendMorphism.Map (BendMetamodelShape.arities p) K)
    (model : BendMorphism.Map K (BendSemanticViews.graph.{u,w} U)) :
    (interpretation c registry).Satisfies model.toPrefunctor ⟨p,binding.toPrefunctor⟩ ↔
      meaning c registry p (binding.comp model).code := action c registry p (binding.comp model)

-- [proof->req~formalcd-formula-identity~1]
theorem formula_transport {K : BendMorphism.Graph.{v',e'}}
    (a b : BendVocabulary.FormulaCode.Certified BendMetamodelShape.Symbol BendMetamodelShape.arities K)
    (same : BendVocabulary.FormulaCode.Same a.val b.val)
    (model : BendMorphism.Map K (BendSemanticViews.graph.{u,w} U)) :
    (interpretation c registry).Satisfies model.toPrefunctor (BendVocabulary.FormulaCode.toFormula a) ↔
    (interpretation c registry).Satisfies model.toPrefunctor (BendVocabulary.FormulaCode.toFormula b) := by
  rw [(BendVocabulary.FormulaCode.full_formula_exact a b).mp same]

-- [proof->req~predicate-interpretation~1]
theorem builtin_raw (p : Predicates.Symbol)
    (b : BendSemanticViews.Binding.{u,0,w,0} (BendPredicateSignature.arity p) U) :
    meaning c registry (.inl p) b.map.code ↔
      Nonempty (BendPredicateInterpretation.Evidence p (Projection.binding b).map.code) := by
  constructor
  · rintro ⟨other,same,proof⟩
    exact (BendPredicateInterpretation.evidence_respects
      ⟨same.1,fun e => congrArg BendSemanticViews.Arrow.raw (same.2 e)⟩).mp proof
  · intro proof; exact ⟨b,⟨fun _ => rfl,fun _ => rfl⟩,proof⟩

-- [proof->req~formalcd-metamodel-disciplines~1]
theorem name_raw (b : BendSemanticViews.Binding.{u,0,w,0} BendMetamodelShape.nameShape U) :
    meaning c registry (.inr .nd) b.map.code ↔ BendNameDiscipline.Meaning c.names registry (Projection.binding b) := by
  constructor
  · rintro ⟨other,same,proof⟩
    exact (BendNameDiscipline.meaning_respects c.names registry (Projection.binding other) (Projection.binding b)
      ⟨same.1,fun e => congrArg BendSemanticViews.Arrow.raw (same.2 e)⟩).mp proof
  · intro proof; exact ⟨b,⟨fun _ => rfl,fun _ => rfl⟩,proof⟩
end Interpretation
end Closed



namespace Reference
variable {U : Type u} {G : BendMorphism.Graph.{v,e}}

/-- A view uses the supplied original head and the fixed realization action.
This constructor does not normalize an arbitrary raw quotient natively. -/
noncomputable def arrow (raw : BendAmbientGraph.Arrow.{u,w} U) (valid : raw.Valid)
    (view : BendSemanticViews.View.{u,max u w} U)
    (same : Span.Iso (BendAmbientGraph.Arrow.ambient (raw.decode valid)) view.decode) :
    BendSemanticViews.Arrow.{u,w} U where
  raw := raw
  span := view
  realize x := ⟨same.equiv ((raw.presentation valid).present x)⟩

-- [proof->req~span-representation~1]
theorem arrow_valid (raw : BendAmbientGraph.Arrow.{u,w} U) (valid : raw.Valid)
    (view : BendSemanticViews.View.{u,max u w} U)
    (same : Span.Iso (BendAmbientGraph.Arrow.ambient (raw.decode valid)) view.decode) :
    (arrow raw valid view same).Valid :=
by
  refine ⟨valid,?_⟩
  constructor
  · intro h
    obtain ⟨x,hx⟩ := (raw.presentation valid).present_surjective (same.equiv.symm h)
    exact ⟨x,by change same.equiv ((raw.presentation valid).present x) = h; exact (congrArg same.equiv hx).trans (same.equiv.apply_symm_apply h)⟩
  · intro x y
    exact same.equiv.injective.eq_iff.trans (raw.head_equality valid x y)
  · intro x
    exact (same.source_eq ((raw.presentation valid).present x)).trans (raw.source_action valid x)
  · intro x
    exact (same.target_eq ((raw.presentation valid).present x)).trans (raw.target_action valid x)

-- [proof->req~span-representation~1]
theorem original_head (raw : BendAmbientGraph.Arrow.{u,w} U) (valid : raw.Valid)
    (view : BendSemanticViews.View.{u,max u w} U)
    (same : Span.Iso (BendAmbientGraph.Arrow.ambient (raw.decode valid)) view.decode) :
    (arrow raw valid view same).span.Head = view.Head := rfl

noncomputable def binding (raw : BendAmbientGraph.Binding.{u,w,v,e} G U)
    (views : G.Edge → BendSemanticViews.View.{u,max u w} U)
    (same : ∀ e, Span.Iso (BendAmbientGraph.Arrow.ambient
      ((raw.map.code.edge e).decode (raw.admitted.arrows e))) (views e).decode) :
    BendSemanticViews.Binding.{u,v,w,e} G U where
  map := ⟨⟨raw.map.code.vertex,fun e => arrow (raw.map.code.edge e) (raw.admitted.arrows e) (views e) (same e)⟩,raw.map.valid⟩
  admitted := ⟨raw.admitted.vertices,fun _ => arrow_valid _ _ _ _⟩

-- [proof->req~formalcd-metamodel-realization~1]
theorem projection (raw : BendAmbientGraph.Binding.{u,w,v,e} G U)
    (views : G.Edge → BendSemanticViews.View.{u,max u w} U)
    (same : ∀ e, Span.Iso (BendAmbientGraph.Arrow.ambient
      ((raw.map.code.edge e).decode (raw.admitted.arrows e))) (views e).decode) :
    (Projection.binding (binding raw views same)).map.code = raw.map.code := rfl

/-- Mathematical availability for every fixed raw binding. The designated head
is fixed before meaning; no discipline or global selector is supplied. -/
noncomputable def available (raw : BendAmbientGraph.Binding.{u,w,v,e} G U) :
    BendSemanticViews.Binding.{u,v,w,e} G U :=
  binding raw (fun e => BendSemanticViews.ofTyped ((raw.map.code.edge e).decode (raw.admitted.arrows e)))
    (fun _ => Span.Iso.refl _)

-- [proof->req~formalcd-realization-boundaries~1]
theorem available_projection (raw : BendAmbientGraph.Binding.{u,w,v,e} G U) :
    (Projection.binding (available raw)).map.code = raw.map.code := rfl

end Reference

namespace Source
open BendTaggedExtents BendRealizationArrows BendReferentImage
universe f h
variable {Voc : Vocabulary.{s,av,ae}} {R : Registry.{p}}
  (D : CDOver.{s,av,ae,p,v,e} Voc R) {F : Type f} {H : Type h}
  (bank : F ≃ Metamodel.Realization.Declared D) (image : Image R.Id BendName.Name H)

/-- Fixed semantic heads and support actions are source encoding data. No target
meaning, support, separation or global selector occurs in this certificate. -/
-- [impl->req~formalcd-metamodel-realization~1]
structure Reference where
  binding : BendSemanticViews.Binding.{_,0,max av ae,0} BendMetamodelShape.shape (SourceAmbient (F := F) (H := H) D)
  projection : (Projection.binding binding).map.code.Same (BendRealizationArrows.code D bank image)


noncomputable def defaultArrow {a b : Node} (edge : Edge a b) :
    BendSemanticViews.Arrow.{_,max av ae} (SourceAmbient (F := F) (H := H) D) :=
  BendSemanticViews.Arrow.original (object D image a) (object D image b)
    ⟨(spans D bank image edge).Link,fun x => ⟨(spans D bank image edge).source x⟩,
      fun x => ⟨(spans D bank image edge).target x⟩⟩

theorem defaultArrow_valid (valid : image.Valid (BendStructure.Registry.encode R).name)
    {a b : Node} (edge : Edge a b) : (defaultArrow D bank image edge).Valid :=
  BendSemanticViews.Arrow.original_valid _ _ _ (vertex_valid _ _ _ _ valid a) (vertex_valid _ _ _ _ valid b)

-- [proof->req~formalcd-metamodel-realization~1]
noncomputable def defaultReference (valid : image.Valid (BendStructure.Registry.encode R).name) : Reference D bank image where
  binding :=
    { map := ⟨⟨object D image,fun e => defaultArrow D bank image (BendMetamodelShape.shapeEquiv.edge e).2.2⟩,
        BendRealizationArrows.incidence D bank image⟩
      admitted := ⟨fun n => vertex_valid _ _ _ _ valid n,fun _ => defaultArrow_valid D bank image valid _⟩ }
  projection := ⟨fun _ => rfl,fun _ => rfl⟩

-- [proof->req~span-representation~1]
theorem default_original_head (valid : image.Valid (BendStructure.Registry.encode R).name)
    (edge : BendMetamodelShape.Edge) :
    ((defaultReference D bank image valid).binding.map.code.edge edge).span.Head =
      (spans D bank image (BendMetamodelShape.shapeEquiv.edge edge).2.2).Link := rfl


/-- The six native default-construction fields are independent observations of
one fixed image and encoding. Existence adds precisely image validity. -/
structure DefaultInputs where
  image0 : Image.Live (BendStructure.Registry.encode R).name image
  admission0 : BendRealizationArrows.Inputs D bank image
  image1 : Image.Live (BendStructure.Registry.encode R).name image
  admission1 : BendRealizationArrows.Inputs D bank image
  image2 : Image.Live (BendStructure.Registry.encode R).name image
  admission2 : BendRealizationArrows.Inputs D bank image

-- [proof->req~formalcd-realization-boundaries~1]
theorem default_inputs_exact : Nonempty (DefaultInputs D bank image) ↔ image.Valid (BendStructure.Registry.encode R).name := by
  constructor
  · rintro ⟨h⟩; exact (Image.live_exact _ _).mp ⟨h.image0⟩
  · intro valid
    obtain ⟨live⟩ := (Image.live_exact _ _).mpr valid
    obtain ⟨admitted⟩ := (BendRealizationArrows.inputs_exact D bank image).mpr valid
    exact ⟨⟨live,admitted,live,admitted,live,admitted⟩⟩

/-- Source-only existence, independent of support/separation/model acceptance. -/
noncomputable def available (valid : image.Valid (BendStructure.Registry.encode R).name) : Reference D bank image :=
  ⟨BendClosedArity.Reference.available (BendRealizationArrows.binding D bank image valid),
    ⟨fun _ => rfl,fun _ => rfl⟩⟩

variable (reference : Reference D bank image)

noncomputable def context (valid : image.Valid (BendStructure.Registry.encode R).name) :
    Closed.Context R.Id Voc.signature D.carrier (SourceAmbient (F := F) (H := H) D) where
  names := BendCanonicalNames.context D
  arities := BendCanonicalArities.context D
  arities_valid := BendCanonicalArities.context_valid D
  packet := BendCanonicalArities.admittedPacket D bank image valid
  descriptor := BendCanonicalArities.fiberDescriptor D bank image valid
  reference := reference.binding.restrict BendMetamodelShape.arityMap
  projection := ⟨fun x => (reference.projection.1 (BendMetamodelShape.arityMap.code.vertex x)).trans
      ((BendCanonicalArities.full_map_same D bank image valid).1 x).symm,
    fun x => (reference.projection.2 (BendMetamodelShape.arityMap.code.edge x)).trans
      ((BendCanonicalArities.full_map_same D bank image valid).2 x).symm⟩


/-- Full source candidates are unchanged by the chosen reference presentation. -/
-- [proof->req~formalcd-formula-identity~1]
theorem selected_original_candidate (valid : image.Valid (BendStructure.Registry.encode R).name)
    (f : objects (context D bank image reference valid).fixed .formula) :
    (context D bank image reference valid).selected.candidate f =
      (Metamodel.Realization.descriptor D).candidate
        (Metamodel.Realization.formulas D (bank ((BendCanonicalArities.formulas D bank image valid).symm
          (((context D bank image reference valid).correspondence.object .formula).symm f)))) :=
  BendCanonicalArities.original_candidate D bank image valid _

noncomputable def interpretation (valid : image.Valid (BendStructure.Registry.encode R).name) :=
  Closed.Interpretation.interpretation (context D bank image reference valid) (BendStructure.Registry.encode R)

-- [proof->req~formalcd-metamodel-realization~1]
theorem canonical (valid : image.Valid (BendStructure.Registry.encode R).name) :
    Closed.Meaning (context D bank image reference valid)
      (reference.binding.restrict BendMetamodelShape.arityMap).map.code :=
  ⟨_,⟨fun _ => rfl,fun _ => rfl⟩,Or.inl ⟨BendSemanticViews.Binding.same_refl _,
    BendCanonicalArities.fiber_meaning D bank image valid⟩⟩

-- [proof->req~predicate-interpretation~1]
theorem builtin (valid : image.Valid (BendStructure.Registry.encode R).name)
    (choice : BendFiberDescriptor.Selector Voc.signature D.carrier (SourceAmbient (F := F) (H := H) D))
    (p : Predicates.Symbol) (selected : BendMorphism.Map (BendPredicateSignature.arity p) BendMetamodelShape.shape) :
    (interpretation D bank image reference valid).Satisfies reference.binding.map.toPrefunctor ⟨.inl p,selected.toPrefunctor⟩ ↔
      (BendCanonicalModel.interpreted D choice).Satisfies (BendRealizationArrows.binding D bank image valid).map.toPrefunctor
        ⟨.inl p,selected.toPrefunctor⟩ := by
  exact (Closed.Interpretation.satisfaction (context D bank image reference valid)
    (BendStructure.Registry.encode R) (.inl p) selected reference.binding.map).trans
      ((Closed.Interpretation.builtin_raw _ _ p (reference.binding.restrict selected)).trans
        ((BendPredicateInterpretation.evidence_respects
          ⟨fun x => reference.projection.1 (selected.code.vertex x),
           fun x => reference.projection.2 (selected.code.edge x)⟩).trans
          (BendCanonicalModel.Fiber.satisfaction_action (BendCanonicalModel.context D choice)
            (BendStructure.Registry.encode R) (.inl p) selected (BendRealizationArrows.binding D bank image valid).map).symm))

-- [proof->req~formalcd-metamodel-realization~1]
theorem names (valid : image.Valid (BendStructure.Registry.encode R).name) :
    (interpretation D bank image reference valid).Satisfies reference.binding.map.toPrefunctor
      (BendVocabulary.FormulaCode.toFormula (BendMetamodelShape.declaration .nd)) := by
  apply (Closed.Interpretation.satisfaction _ _ (.inr .nd) BendMetamodelShape.nameMap _).mpr
  apply (Closed.Interpretation.name_raw _ _ (reference.binding.restrict BendMetamodelShape.nameMap)).mpr
  apply (BendNameDiscipline.meaning_respects _ _
    ((BendRealizationArrows.binding D bank image valid).precompose BendMetamodelShape.nameMap)
    (Projection.binding (reference.binding.restrict BendMetamodelShape.nameMap))
    ⟨fun x => (reference.projection.1 (BendMetamodelShape.nameMap.code.vertex x)).symm,
     fun x => (reference.projection.2 (BendMetamodelShape.nameMap.code.edge x)).symm⟩).mp
  exact BendCanonicalNames.satisfies_names D bank image valid

-- [proof->req~formalcd-metamodel-realization~1]
theorem arities (valid : image.Valid (BendStructure.Registry.encode R).name) :
    (interpretation D bank image reference valid).Satisfies reference.binding.map.toPrefunctor
      (BendVocabulary.FormulaCode.toFormula (BendMetamodelShape.declaration .ad)) :=
  (Closed.Interpretation.satisfaction _ _ (.inr .ad) BendMetamodelShape.arityMap _).mpr
    (canonical D bank image reference valid)

-- [proof->req~formalcd-metamodel-realization~1]
theorem declaration (valid : image.Valid (BendStructure.Registry.encode R).name)
    (choice : BendFiberDescriptor.Selector Voc.signature D.carrier (SourceAmbient (F := F) (H := H) D))
    (aligned : BendCanonicalModel.Aligned D bank image valid choice) (d : Declaration) :
    (interpretation D bank image reference valid).Satisfies reference.binding.map.toPrefunctor
      (BendVocabulary.FormulaCode.toFormula (BendMetamodelShape.declaration d)) ↔
    (BendCanonicalModel.interpreted D choice).Satisfies (BendRealizationArrows.binding D bank image valid).map.toPrefunctor
      (BendVocabulary.FormulaCode.toFormula (BendMetamodelShape.declaration d)) := by
  cases d
  case nd => exact ⟨fun _ => BendCanonicalModel.satisfies_names D bank image valid choice,fun _ => names D bank image reference valid⟩
  case ad => exact ⟨fun _ => BendCanonicalModel.satisfies_arities D bank image valid choice aligned,fun _ => arities D bank image reference valid⟩
  all_goals exact builtin D bank image reference valid choice _ _

-- [proof->req~formalcd-metamodel-realization~1]
theorem model_iff (valid : image.Valid (BendStructure.Registry.encode R).name) :
    (interpretation D bank image reference valid).IsModel BendCanonicalModel.diagram reference.binding.map.toPrefunctor ↔
      Metamodel.Realization.Supported D ∧ Metamodel.Realization.Separated D := by
  obtain ⟨choice,aligned⟩ := BendCanonicalModel.aligned_exists D bank image valid
  rw [← BendCanonicalModel.model_iff D bank image valid choice aligned]
  constructor
  · intro model formula member
    obtain ⟨d,rfl⟩ := member
    exact (declaration D bank image reference valid choice aligned d).mp (model _ ⟨d,rfl⟩)
  · intro model formula member
    obtain ⟨d,rfl⟩ := member
    exact (declaration D bank image reference valid choice aligned d).mpr (model _ ⟨d,rfl⟩)

-- [proof->req~formalcd-metamodel-realization~1]
theorem ordinary_model_iff (valid : image.Valid (BendStructure.Registry.encode R).name) :
    (interpretation D bank image reference valid).IsModel BendCanonicalModel.diagram reference.binding.map.toPrefunctor ↔
      (Metamodel.interpretation (Metamodel.Realization.context D)).IsModel Metamodel.diagram.toDPGraph
        (Metamodel.Realization.encode D) :=
  (model_iff D bank image reference valid).trans (Metamodel.Realization.model_iff D).symm

-- [proof->req~formalcd-formula-identity~1]
theorem entry (valid : image.Valid (BendStructure.Registry.encode R).name)
    (supported : Metamodel.Realization.Supported D) (separated : Metamodel.Realization.Separated D)
    (formula : BendMetamodelShape.Certified) (e : BendMetamodelShape.Entry formula.val) :
    (interpretation D bank image reference valid).Satisfies reference.binding.map.toPrefunctor
      (BendVocabulary.FormulaCode.toFormula formula) :=
  (model_iff D bank image reference valid).mpr ⟨supported,separated⟩ _
    ((BendMetamodelShape.declarations_exact formula).mpr ⟨e⟩)

noncomputable def model (valid : image.Valid (BendStructure.Registry.encode R).name)
    (supported : Metamodel.Realization.Supported D) (separated : Metamodel.Realization.Separated D) :
    (interpretation D bank image reference valid).Model BendCanonicalModel.diagram :=
  ⟨reference.binding.map.toPrefunctor,(model_iff D bank image reference valid).mpr ⟨supported,separated⟩⟩


-- [proof->req~formalcd-metamodel-realization~1]
theorem model_code (valid : image.Valid (BendStructure.Registry.encode R).name)
    (supported : Metamodel.Realization.Supported D) (separated : Metamodel.Realization.Separated D) :
    (model D bank image reference valid supported separated).val = reference.binding.map.toPrefunctor := rfl

-- [proof->req~formalcd-realization-boundaries~1]
theorem model_conditions (valid : image.Valid (BendStructure.Registry.encode R).name) :
    (interpretation D bank image reference valid).IsModel BendCanonicalModel.diagram reference.binding.map.toPrefunctor ↔
      Nonempty (BendCanonicalModel.Conditions D bank) :=
  (model_iff D bank image reference valid).trans (BendCanonicalModel.conditions_exact D bank).symm

/-- All finite repetitions here observe exactly the same fixed source data. -/
structure Inputs (valid : image.Valid (BendStructure.Registry.encode R).name) where
  source : BendCanonicalModel.Inputs D bank image
  admitted : BendSemanticViews.Admission reference.binding.map.code
  context : BendSemanticViews.Admission reference.binding.map.code
  observed : BendSemanticViews.Admission reference.binding.map.code
  incidence : reference.binding.map.code.Valid
  exact : (Projection.binding reference.binding).map.code.Same (BendRealizationArrows.code D bank image)

-- [proof->req~formalcd-realization-boundaries~1]
theorem inputs_available (valid : image.Valid (BendStructure.Registry.encode R).name) :
    Nonempty (Inputs D bank image reference valid) :=
  ⟨⟨Classical.choice ((BendCanonicalModel.inputs_exact D bank image).mpr valid),
    reference.binding.admitted,reference.binding.admitted,reference.binding.admitted,
    reference.binding.map.valid,reference.projection⟩⟩

-- [proof->req~formalcd-realization-boundaries~1]
theorem every_ordinary_cd :
    let bank := Equiv.refl (Metamodel.Realization.Declared D)
    let image := Image.canonical (BendStructure.Registry.encode R).name
    let valid := Image.canonical_valid (BendStructure.Registry.encode R).name
    let reference := defaultReference D bank image valid
    Nonempty (Inputs D bank image reference valid) ∧
      ((interpretation D bank image reference valid).IsModel BendCanonicalModel.diagram reference.binding.map.toPrefunctor ↔
        (Metamodel.interpretation (Metamodel.Realization.context D)).IsModel Metamodel.diagram.toDPGraph
          (Metamodel.Realization.encode D)) := by
  dsimp only
  exact ⟨inputs_available D _ _ _ _,ordinary_model_iff D _ _ _ _⟩
end Source



namespace Rebase
variable {U V : Type u} (e : U ≃ V)

def subset (A : Set U) : Set V := {x | e.symm x ∈ A}

theorem subset_range {X : Type v} (f : X → U) : subset e (Set.range f) = Set.range (fun x => e (f x)) := by
  ext x
  constructor
  · rintro ⟨a,ha⟩
    exact ⟨a,(congrArg e ha).trans (e.apply_symm_apply x)⟩
  · rintro ⟨a,rfl⟩; exact ⟨a,(e.symm_apply_apply _).symm⟩

noncomputable def diagram {Q : Quiv.{v,e'}} (d : Q ⥤q semanticGraph.{u,w} U) :
    Q ⥤q semanticGraph.{u,w} V where
  obj x := subset e (d.obj x)
  map edge :=
    { Link := (d.map edge).Link
      source l := ⟨e ((d.map edge).source l).val,by simpa only [subset,Set.mem_ofPred_eq,e.symm_apply_apply] using ((d.map edge).source l).property⟩
      target l := ⟨e ((d.map edge).target l).val,by simpa only [subset,Set.mem_ofPred_eq,e.symm_apply_apply] using ((d.map edge).target l).property⟩ }

-- [proof->req~formalcd-formula-identity~1]
theorem inverse {Q : Quiv.{v,e'}} (d : Q ⥤q semanticGraph.{u,w} U) :
    diagram e.symm (diagram e d) = d := by
  have vertices : ∀ x, (diagram e.symm (diagram e d)).obj x = d.obj x := by
    intro x; apply Set.ext; intro y; simp [diagram,subset]
  apply Prefunctor.ext vertices
  intro x y edge
  apply BendSemanticViews.ambient_injective
  apply Eq.trans ?_ (BendSemanticViews.ambient_cast (vertices x).symm (vertices y).symm (d.map edge)).symm
  change (⟨(d.map edge).Link,(fun l => e.symm (e ((d.map edge).source l).val)),
    (fun l => e.symm (e ((d.map edge).target l).val))⟩ : Span U U) = Arrow.ambient (d.map edge)
  simp only [e.symm_apply_apply]
  rfl

-- [proof->req~formalcd-formula-identity~1]
theorem injective {Q : Quiv.{v,e'}} : Function.Injective (fun d : Q ⥤q semanticGraph.{u,w} U => diagram e d) := by
  intro a b same
  exact (inverse e a).symm.trans ((congrArg (diagram e.symm) same).trans (inverse e b))

def context {σ : Signature.{s,av,ae}} {G : Quiv.{v,e'}} (c : ArityContext σ G U) : ArityContext σ G V where
  symbol := ⟨fun x => e (c.symbol x),e.injective.comp c.symbol.injective⟩
  vertex := ⟨fun x => e (c.vertex x),e.injective.comp c.vertex.injective⟩
  arrow := ⟨fun x => e (c.arrow x),e.injective.comp c.arrow.injective⟩

-- [proof->req~formalcd-metamodel-disciplines~1]
theorem missing {σ : Signature.{s,av,ae}} {G : Quiv.{v,e'}} (c : ArityContext σ G U)
    (d : arityShape ⥤q semanticGraph.{u,w} U) :
    ArityDiscipline c d (ArityDescriptor.missing d) ↔
      ArityDiscipline (context e c) (diagram e d) (ArityDescriptor.missing (diagram e d)) := by
  constructor
  · intro h
    let := Ordinary.missing_empty c d h
    refine ⟨?_,?_,?_,?_,?_,?_⟩
    · exact (congrArg (subset e) h.classes).trans (subset_range e c.vertex)
    · exact (congrArg (subset e) h.maps).trans (subset_range e c.arrow)
    · exact (congrArg (subset e) h.symbols).trans (subset_range e c.symbol)
    · intro a l source
      exact congrArg e (h.sources a l (e.injective source))
    · intro a l source
      exact congrArg e (h.targets a l (e.injective source))
    · intro f; exact isEmptyElim (⟨e.symm f.val,f.property⟩ : objects d .formula)
  · intro h
    let := Ordinary.missing_empty (context e c) (diagram e d) h
    refine ⟨?_,?_,?_,?_,?_,?_⟩
    · ext x
      have hx := Set.ext_iff.mp h.classes (e x)
      simpa only [objects,diagram,subset,Set.mem_ofPred_eq,e.symm_apply_apply,context,Function.Embedding.coeFn_mk,
        Set.mem_range,e.injective.eq_iff] using hx
    · ext x
      have hx := Set.ext_iff.mp h.maps (e x)
      simpa only [objects,diagram,subset,Set.mem_ofPred_eq,e.symm_apply_apply,context,Function.Embedding.coeFn_mk,
        Set.mem_range,e.injective.eq_iff] using hx
    · ext x
      have hx := Set.ext_iff.mp h.symbols (e x)
      simpa only [objects,diagram,subset,Set.mem_ofPred_eq,e.symm_apply_apply,context,Function.Embedding.coeFn_mk,
        Set.mem_range,e.injective.eq_iff] using hx
    · intro a l source; exact e.injective (h.sources a l (congrArg e source))
    · intro a l source; exact e.injective (h.targets a l (congrArg e source))
    · intro f
      exact isEmptyElim (⟨e f.val,by simpa only [objects,diagram,subset,Set.mem_ofPred_eq,e.symm_apply_apply] using f.property⟩ : objects (diagram e d) .formula)
end Rebase

namespace Original
open BendTaggedExtents BendRealizationArrows BendReferentImage
variable {Voc : Vocabulary.{s,av,ae}} {R : Registry.{p}} (D : CDOver.{s,av,ae,p,v,e} Voc R)

abbrev Bank := Metamodel.Realization.Declared D
noncomputable abbrev image := Image.canonical (BendStructure.Registry.encode R).name
abbrev U := SourceAmbient (F := Bank D) (H := Set.range (BendStructure.Registry.encode R).name) D
noncomputable def views (edge : BendMetamodelShape.Edge) : BendSemanticViews.View.{_,max p s av ae v e} (U D) where
  Head := (ordinary D (BendMetamodelShape.shapeEquiv.edge edge).2.2).Link
  endpoints l := (fromOriginal D (Equiv.refl _) ((ordinary D (BendMetamodelShape.shapeEquiv.edge edge).2.2).source l),
    fromOriginal D (Equiv.refl _) ((ordinary D (BendMetamodelShape.shapeEquiv.edge edge).2.2).target l))

noncomputable def spanIso (edge : BendMetamodelShape.Edge) :
    Span.Iso (BendAmbientGraph.Arrow.ambient
      (((BendRealizationArrows.code D (Equiv.refl _) (image (R := R))).edge edge).decode
        (descriptor_valid D (Equiv.refl _) (image (R := R)) (Image.canonical_valid _) _)))
      (views D edge).decode where
  equiv := (encodingIso D (Equiv.refl _) (image (R := R)) (Image.canonical_valid _) _).equiv
  source_eq x := by
    apply (ambientEquiv (H := Set.range (BendStructure.Registry.encode R).name) D (Equiv.refl _)).injective
    exact ((ambientEquiv D (Equiv.refl _)).apply_symm_apply _).trans
      ((encodingIso D (Equiv.refl _) (image (R := R)) (Image.canonical_valid _) _).source_eq x)
  target_eq x := by
    apply (ambientEquiv (H := Set.range (BendStructure.Registry.encode R).name) D (Equiv.refl _)).injective
    exact ((ambientEquiv D (Equiv.refl _)).apply_symm_apply _).trans
      ((encodingIso D (Equiv.refl _) (image (R := R)) (Image.canonical_valid _) _).target_eq x)

noncomputable def reference : Source.Reference D (Equiv.refl _) (image (R := R)) where
  binding := Reference.binding
    (BendRealizationArrows.binding D (Equiv.refl _) (image (R := R)) (Image.canonical_valid _))
    (views D) (spanIso D)
  projection := ⟨fun _ => rfl,fun _ => rfl⟩

/-- Literally the original ordinary encoding heads, rather than a replacement
isomorphic carrier or support quotient. -/
-- [proof->req~span-representation~1]
theorem original_heads (edge : BendMetamodelShape.Edge) :
    ((reference D).binding.map.code.edge edge).span.Head =
      ((Metamodel.Realization.encode D).map (BendMetamodelShape.shapeEquiv.edge edge).2.2).Link := rfl

-- [proof->req~formalcd-metamodel-realization~1]
theorem original_endpoints (edge : BendMetamodelShape.Edge)
    (l : ((reference D).binding.map.code.edge edge).span.Head) :
    (toOriginal D (Equiv.refl _) (((reference D).binding.map.code.edge edge).span.endpoints l).1,
     toOriginal D (Equiv.refl _) (((reference D).binding.map.code.edge edge).span.endpoints l).2) =
    (((Metamodel.Realization.encode D).map (BendMetamodelShape.shapeEquiv.edge edge).2.2).source l |>.val,
     ((Metamodel.Realization.encode D).map (BendMetamodelShape.shapeEquiv.edge edge).2.2).target l |>.val) :=
  Prod.ext ((ambientEquiv D (Equiv.refl _)).apply_symm_apply _) ((ambientEquiv D (Equiv.refl _)).apply_symm_apply _)

-- [proof->req~formalcd-formula-identity~1]
theorem full_decode :
    Rebase.diagram (ambientEquiv D (Equiv.refl _)) (reference D).binding.decode =
      BendMetamodelShape.graphTo.comp (Metamodel.Realization.encode D) := by
  have vertices : ∀ n,
      (Rebase.diagram (ambientEquiv D (Equiv.refl _)) (reference D).binding.decode).obj n =
        (BendMetamodelShape.graphTo.comp (Metamodel.Realization.encode D)).obj n := by
    intro n
    apply Set.ext
    intro x
    change fromOriginal D (Equiv.refl _) x ∈ (object D (image (R := R)) n).extent ↔ _
    have h := source_extents D (Equiv.refl _) (image (R := R)) (Image.canonical_valid _) n
      (fromOriginal D (Equiv.refl _) x)
    exact h.trans (iff_of_eq (congrArg (fun z : Metamodel.Realization.Ambient D => z ∈ Metamodel.Realization.extent D n)
      ((ambientEquiv D (Equiv.refl _)).apply_symm_apply x)))
  apply Prefunctor.ext vertices
  intro x y edge
  apply BendSemanticViews.ambient_injective
  apply Eq.trans ?_ (BendSemanticViews.ambient_cast (vertices x).symm (vertices y).symm
    ((BendMetamodelShape.graphTo.comp (Metamodel.Realization.encode D)).map edge)).symm
  have raw : (⟨(views D edge.val).Head,
      (fun l => toOriginal D (Equiv.refl _) ((views D edge.val).endpoints l).1),
      (fun l => toOriginal D (Equiv.refl _) ((views D edge.val).endpoints l).2)⟩ : Span _ _) =
      ordinary D (BendMetamodelShape.shapeEquiv.edge edge.val).2.2 := by
    have endpoints := original_endpoints D edge.val
    have hs := funext (fun l => congrArg Prod.fst (endpoints l))
    have ht := funext (fun l => congrArg Prod.snd (endpoints l))
    exact congrArg₂ (fun source target => (⟨(views D edge.val).Head,source,target⟩ : Span _ _)) hs ht
  rcases edge with ⟨edge,hs,ht⟩
  cases edge <;> cases hs <;> cases ht
  all_goals exact raw

-- [proof->req~formalcd-metamodel-disciplines~1]
theorem context_exact : Rebase.context (ambientEquiv D (Equiv.refl _))
    (Source.context D (Equiv.refl _) (image (R := R)) (reference D) (Image.canonical_valid _)).ordinary =
      Metamodel.Realization.arities D := rfl

-- [proof->req~formalcd-formula-identity~1]
theorem arity_decode : Rebase.diagram (ambientEquiv D (Equiv.refl _))
    (Projection.diagram ((reference D).binding.restrict BendMetamodelShape.arityMap)) =
      Metamodel.arityBinding.comp (Metamodel.Realization.encode D) := by
  calc
    _ = BendMetamodelShape.arityFrom.comp (BendMetamodelShape.arityMap.toPrefunctor.comp
        (Rebase.diagram (ambientEquiv D (Equiv.refl _)) (reference D).binding.decode)) := rfl
    _ = BendMetamodelShape.arityFrom.comp (BendMetamodelShape.arityMap.toPrefunctor.comp
        (BendMetamodelShape.graphTo.comp (Metamodel.Realization.encode D))) :=
      congrArg (fun d => BendMetamodelShape.arityFrom.comp (BendMetamodelShape.arityMap.toPrefunctor.comp d)) (full_decode D)
    _ = _ := by
      rw [← Prefunctor.comp_assoc BendMetamodelShape.arityMap.toPrefunctor,
        BendMetamodelShape.arity_binding,← Prefunctor.comp_assoc,← Prefunctor.comp_assoc,
        BendMetamodelShape.Bridge.original_roundtrip,Prefunctor.id_comp]


/-- Full-domain agreement with the original canonical context. The query is
transported by the fixed ambient equivalence, preserving every original head;
this theorem does not replace literal equality by an arbitrary span Iso. -/
-- [proof->req~formalcd-metamodel-disciplines~1]
-- [proof->req~formalcd-formula-identity~1]
theorem all_bindings (query : BendSemanticViews.Binding.{_,0,max av ae,0} BendMetamodelShape.arityShape (U D)) :
    Closed.Meaning (Source.context D (Equiv.refl _) (image (R := R)) (reference D) (Image.canonical_valid _)) query.map.code ↔
      ArityDiscipline (Metamodel.Realization.arities D)
        (Rebase.diagram (ambientEquiv D (Equiv.refl _)) (Projection.diagram query))
        ((Metamodel.Realization.context D).describe
          (Rebase.diagram (ambientEquiv D (Equiv.refl _)) (Projection.diagram query))) := by
  let c := Source.context D (Equiv.refl _) (image (R := R)) (reference D) (Image.canonical_valid _)
  have canonical : ArityDiscipline c.ordinary c.fixed c.selected :=
    c.canonical_exact.mp (BendCanonicalArities.fiber_meaning D (Equiv.refl _) (image (R := R)) (Image.canonical_valid _))
  change Closed.Meaning c query.map.code ↔ ArityDiscipline _ _ (Ordinary.choose _ _ _)
  rw [Closed.meaning_exact,← Ordinary.closed_exact,← Ordinary.closed_exact]
  constructor
  · rintro (⟨same,_⟩ | missing)
    · apply Or.inl
      exact ⟨(arity_decode D).symm.trans (congrArg (Rebase.diagram (ambientEquiv D (Equiv.refl _))) same),
        Metamodel.Realization.arity_discipline D⟩
    · apply Or.inr
      have h := (Rebase.missing (ambientEquiv D (Equiv.refl _)) c.ordinary (Projection.diagram query)).mp missing
      exact ⟨h.classes,h.maps,h.symbols,h.sources,h.targets,h.formulas⟩
  · rintro (⟨same,_⟩ | missing)
    · apply Or.inl
      exact ⟨Rebase.injective (ambientEquiv D (Equiv.refl _)) ((arity_decode D).trans same),canonical⟩
    · apply Or.inr
      apply (Rebase.missing (ambientEquiv D (Equiv.refl _)) c.ordinary (Projection.diagram query)).mpr
      exact ⟨missing.classes,missing.maps,missing.symbols,missing.sources,missing.targets,missing.formulas⟩

/-- The diagram correspondence is injective on complete bindings, so a change
in any original head, endpoint or isolated vertex is not collapsed. -/
-- [proof->req~formalcd-formula-identity~1]
theorem query_identity (a b : BendSemanticViews.Binding.{_,0,max av ae,0} BendMetamodelShape.arityShape (U D)) :
    a.Same b ↔
      Rebase.diagram (ambientEquiv D (Equiv.refl _)) (Projection.diagram a) =
      Rebase.diagram (ambientEquiv D (Equiv.refl _)) (Projection.diagram b) :=
  (Projection.diagram_same a b).trans ⟨congrArg _,fun same => Rebase.injective _ same⟩

/-- Every ordinary bounded query has a view presentation retaining its original
heads. This is not a native normalization function on arbitrary raw supports. -/
noncomputable def query (d : Metamodel.arityShape ⥤q semanticGraph.{_,0} (Metamodel.Realization.Ambient D)) :
    BendSemanticViews.Binding.{_,0,max av ae,0} BendMetamodelShape.arityShape (U D) :=
  BendSemanticViews.Binding.ofDiagram
    (BendMetamodelShape.arityTo.comp (Rebase.diagram (ambientEquiv D (Equiv.refl _)).symm d))

-- [proof->req~formalcd-formula-identity~1]
theorem query_roundtrip (d : Metamodel.arityShape ⥤q semanticGraph.{_,0} (Metamodel.Realization.Ambient D)) :
    Rebase.diagram (ambientEquiv D (Equiv.refl _)) (Projection.diagram (query D d)) = d := by
  have inner : Projection.diagram (query D d) = Rebase.diagram (ambientEquiv D (Equiv.refl _)).symm d := by
    unfold Projection.diagram query
    rw [BendSemanticViews.Binding.decode_ofDiagram,← Prefunctor.comp_assoc,
      BendMetamodelShape.Bridge.original_roundtrip,Prefunctor.id_comp]
  exact (congrArg (Rebase.diagram (ambientEquiv D (Equiv.refl _))) inner).trans
    (Rebase.inverse (ambientEquiv D (Equiv.refl _)).symm d)

-- [proof->req~formalcd-metamodel-disciplines~1]
theorem every_query (d : Metamodel.arityShape ⥤q semanticGraph.{_,0} (Metamodel.Realization.Ambient D)) :
    Closed.Meaning (Source.context D (Equiv.refl _) (image (R := R)) (reference D) (Image.canonical_valid _))
      (query D d).map.code ↔
      ArityDiscipline (Metamodel.Realization.arities D) d ((Metamodel.Realization.context D).describe d) := by
  have h := all_bindings D (query D d)
  rw [query_roundtrip D d] at h
  exact h
end Original

end FormalCD.BendClosedArity
