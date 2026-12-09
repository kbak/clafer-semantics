module

public import FormalCD.BendNameDiscipline
public import FormalCD.BendArityDiscipline
public import FormalCD.Metamodel.Interpretation
public import DPGraph.BendPredicateInterpretation

/-!
# Fixed contexts and the extended discipline interpretation

SoSyM §6.1.3/Figure 21c and Appendix 2 Definition 8. A context fixes its
optional candidate and occurrence-index data before either discipline is checked.
The native equality envelope retains the selected descriptor and its full binding.
Its exact mathematical characterization uses literal packet-binding injectivity;
it does not assume that an arbitrary descriptor selector respects span isomorphism.

The admitted-packet model below is the semantic observation of the raw native
selector: malformed packets have no discipline witness. Descriptor representation
and original-key fiber correspondence are provided by BendArityDiscipline. An
explicit presentation assignment transports the *selected original descriptor*,
rather than calling the original selector again on a different decoded diagram.
The one-binding and coherent-family results are stated separately. No arbitrary
whole-model correspondence is inferred from one-binding representability.
-/
@[expose] public section
universe p s av ae v e u w j

namespace FormalCD.BendDisciplineInterpretation
open CategoryTheory DPGraph DPGraph.Predicates FormalCD.Metamodel

abbrev AdmittedPacket (U : Type u) :=
  {packet : BendArityDiscipline.Packet.{u,w} U // packet.Admitted}

namespace AdmittedPacket
noncomputable def decode {U : Type u} (packet : AdmittedPacket.{u,w} U) :=
  packet.val.decode packet.property

-- [proof->req~formalcd-metamodel-disciplines~1]
theorem same_exact {U : Type u} (p q : AdmittedPacket.{u,w} U) :
    p.val.binding.Same q.val.binding ↔ p = q :=
  ⟨fun h => Subtype.ext (BendArityDiscipline.Packet.binding_injective p.val q.val h),
   fun h => h ▸ ⟨fun _ => rfl,fun _ => rfl⟩⟩
end AdmittedPacket

/-- Fixed data only. Choosing a descriptor does not assert its admission,
indexing, literal key, totality or discipline validity. -/
-- [impl->req~formalcd-metamodel-disciplines~1]
structure Selector (σ : Signature.{s,av,ae}) (G : Quiv.{v,e}) (U : Type u) where
  describe : ∀ packet : AdmittedPacket.{u,w} U,
    BendArityDiscipline.Descriptor.Code (σ := σ) (G := G) packet.decode

namespace Selector
variable {σ : Signature.{s,av,ae}} {G : Quiv.{v,e}} {U : Type u}

/-- Live realization is of the same fixed descriptor, not an alternative answer. -/
structure Live (c : Selector.{s,av,ae,v,e,u,w} σ G U) where
  describe : ∀ packet, {actual // actual = c.describe packet}

def live (c : Selector.{s,av,ae,v,e,u,w} σ G U) : c.Live := ⟨fun p => ⟨c.describe p,rfl⟩⟩

-- [proof->req~formalcd-metamodel-disciplines~1]
theorem live_exact (c : Selector.{s,av,ae,v,e,u,w} σ G U) : Nonempty c.Live := ⟨c.live⟩

/-- The envelope retains a selected packet, its actual full binding and exactly
its selected descriptor. Only full binding equality changes the requested code. -/
-- [impl->req~formalcd-metamodel-disciplines~1]
def Evidence (c : Selector.{s,av,ae,v,e,u,w} σ G U) (context : ArityContext σ G U)
    (binding : BendMorphism.Code BendMetamodelShape.arityShape (BendAmbientGraph.rawGraph.{u,w} U)) : Prop :=
  ∃ (packet : AdmittedPacket.{u,w} U)
    (descriptor : BendArityDiscipline.Descriptor.Code (σ := σ) (G := G) packet.decode),
    descriptor = c.describe packet ∧ packet.val.binding.Same binding ∧
      Nonempty (BendArityDiscipline.Meaning context packet.decode descriptor)

-- [proof->req~formalcd-metamodel-disciplines~1]
theorem evidence_exact (c : Selector.{s,av,ae,v,e,u,w} σ G U) (context : ArityContext σ G U)
    (packet : AdmittedPacket.{u,w} U) :
    c.Evidence context packet.val.binding ↔
      Nonempty (BendArityDiscipline.Meaning context packet.decode (c.describe packet)) := by
  constructor
  · rintro ⟨other,descriptor,selected,same,proof⟩
    have equal : other = packet := (AdmittedPacket.same_exact other packet).mp same
    subst other
    subst descriptor
    exact proof
  · intro proof
    exact ⟨packet,c.describe packet,rfl,⟨fun _ => rfl,fun _ => rfl⟩,proof⟩

-- [proof->req~formalcd-metamodel-disciplines~1]
theorem evidence_respects (c : Selector.{s,av,ae,v,e,u,w} σ G U) (context : ArityContext σ G U)
    (a b : BendMorphism.Code BendMetamodelShape.arityShape (BendAmbientGraph.rawGraph.{u,w} U))
    (same : a.Same b) : c.Evidence context a ↔ c.Evidence context b := by
  have equal := (BendMorphism.Code.same_iff_eq a b).mp same
  cases equal
  rfl

end Selector

/-- A presentation assignment chooses an original reference diagram and a
specific original-link-preserving correspondence for every admitted raw packet.
It is representation data, not a semantic invariance condition on `describe`. -/
-- [impl->req~formalcd-metamodel-disciplines~1]
structure Assignment (U : Type u) where
  reference : AdmittedPacket.{u,w} U → (arityShape ⥤q semanticGraph.{u,w} U)
  correspondence : ∀ p, BendArityDiscipline.Correspondence (reference p) p.decode

namespace Assignment
variable {U : Type u}

def reflexive (d : arityShape ⥤q semanticGraph.{u,w} U) : BendArityDiscipline.Correspondence d d where
  vertices _ := rfl
  arrows _ := Span.Iso.refl _

noncomputable def decoded : Assignment.{u,w} U where
  reference p := p.decode
  correspondence p := reflexive p.decode

/-- Every original complete diagram has a certified packet; each original link
identity survives in its supplied correspondence. -/
def original (d : arityShape ⥤q semanticGraph.{u,w} U) : AdmittedPacket.{u,w} U :=
  ⟨BendArityDiscipline.Packet.ofDiagram d,BendArityDiscipline.Packet.ofDiagram_admitted d⟩

/-- A single prescribed presentation extends to one fixed selector context on
all admitted packets. Other packets use their decoded diagrams. -/
noncomputable def atBinding (d : arityShape ⥤q semanticGraph.{u,w} U) : Assignment.{u,w} U where
  reference p := by
    classical
    exact if p = original d then d else p.decode
  correspondence p := by
    classical
    split
    next h => subst p; exact BendArityDiscipline.Packet.originalCorrespondence d
    next => exact reflexive p.decode

-- [proof->req~formalcd-metamodel-disciplines~1]
theorem at_reference (d : arityShape ⥤q semanticGraph.{u,w} U) :
    (atBinding d).reference (original d) = d := by
  classical
  simp [atBinding]

variable {R : Registry.{p}} {σ : Signature.{s,av,ae}} {G : Quiv.{v,e}}

noncomputable def selector (assignment : Assignment.{u,w} U)
    (context : Metamodel.Context.{p,s,av,ae,v,e,u,w} R σ G U) : Selector σ G U where
  describe packet := BendArityDiscipline.Descriptor.encode
    ((assignment.correspondence packet).descriptor (context.describe (assignment.reference packet)))

/-- Both directions retain the descriptor chosen on the original reference.
Only occurrence identities are reindexed; candidates and their full bindings
are unchanged. -/
-- [proof->req~formalcd-metamodel-disciplines~1]
theorem arity_exact (assignment : Assignment.{u,w} U)
    (context : Metamodel.Context.{p,s,av,ae,v,e,u,w} R σ G U)
    (packet : AdmittedPacket.{u,w} U) :
    (assignment.selector context).Evidence context.arities packet.val.binding ↔
      ArityDiscipline context.arities (assignment.reference packet)
        (context.describe (assignment.reference packet)) := by
  rw [Selector.evidence_exact]
  exact (assignment.correspondence packet).meaning_transported_exact context.arities _

-- [proof->req~formalcd-formula-identity~1]
theorem selected_candidate (assignment : Assignment.{u,w} U)
    (context : Metamodel.Context.{p,s,av,ae,v,e,u,w} R σ G U)
    (packet : AdmittedPacket.{u,w} U) (f : objects packet.decode .formula) :
    (BendArityDiscipline.Descriptor.decode ((assignment.selector context).describe packet)).candidate f =
      (context.describe (assignment.reference packet)).candidate
        (((assignment.correspondence packet).object .formula).symm f) := by
  rw [selector,BendArityDiscipline.Descriptor.decode_encode]
  rfl

-- [proof->req~formalcd-formula-identity~1]
theorem selected_index (assignment : Assignment.{u,w} U)
    (context : Metamodel.Context.{p,s,av,ae,v,e,u,w} R σ G U)
    (packet : AdmittedPacket.{u,w} U) (f : objects packet.decode .formula)
    (c : Metamodel.Candidate σ G) (l : (packet.decode.map ArityEdge.args).toFamily.Index f) :
    (BendArityDiscipline.Descriptor.decode ((assignment.selector context).describe packet)).index f c l =
      (context.describe (assignment.reference packet)).index
        (((assignment.correspondence packet).object .formula).symm f) c
        (((assignment.correspondence packet).fiber ArityEdge.args
          (((assignment.correspondence packet).object .formula).symm f) f rfl).symm l) := by
  rw [selector,BendArityDiscipline.Descriptor.decode_encode]
  rfl

/-- Two-way completeness at every chosen original binding, for every original
context. No isomorphism invariance of that context's selector is assumed. -/
-- [proof->req~formalcd-metamodel-disciplines~1]
theorem every_original_binding (context : Metamodel.Context.{p,s,av,ae,v,e,u,w} R σ G U)
    (d : arityShape ⥤q semanticGraph.{u,w} U) :
    ((atBinding d).selector context).Evidence context.arities (original d).val.binding ↔
      ArityDiscipline context.arities d (context.describe d) := by
  rw [arity_exact,at_reference]

/-- Simultaneous truth for any coherent family represented by one fixed
assignment. The stated reference equalities are essential; single-binding
completeness alone does not assert correspondence for a whole model. -/
-- [proof->req~formalcd-metamodel-disciplines~1]
theorem family_exact (assignment : Assignment.{u,w} U)
    (context : Metamodel.Context.{p,s,av,ae,v,e,u,w} R σ G U)
    {J : Type j} (packets : J → AdmittedPacket.{u,w} U)
    (originals : J → (arityShape ⥤q semanticGraph.{u,w} U))
    (coherent : ∀ j, assignment.reference (packets j) = originals j) :
    (∀ j, (assignment.selector context).Evidence context.arities (packets j).val.binding) ↔
      ∀ j, ArityDiscipline context.arities (originals j) (context.describe (originals j)) := by
  constructor
  · intro h j
    have proof := (arity_exact assignment context (packets j)).mp (h j)
    exact (coherent j) ▸ proof
  · intro h j
    apply (arity_exact assignment context (packets j)).mpr
    exact (coherent j).symm ▸ h j

end Assignment

/-- Mathematical observation of the fixed native context. The descriptor data
is independent of the ordinary embedding admission checks. -/
-- [impl->req~formalcd-metamodel-disciplines~1]
structure Code (Id : Type p) (σ : Signature.{s,av,ae}) (G : Quiv.{v,e}) (U : Type u) where
  names : BendNameDiscipline.Code U Id
  arities : BendArityDiscipline.Context σ G U
  selector : Selector.{s,av,ae,v,e,u,w} σ G U

namespace Code
variable {Id : Type p} {σ : Signature.{s,av,ae}} {G : Quiv.{v,e}} {U : Type u}

def Valid (c : Code.{p,s,av,ae,v,e,u,w} Id σ G U) := c.names.Valid ∧ c.arities.Valid

structure Live (c : Code.{p,s,av,ae,v,e,u,w} Id σ G U) where
  names : c.names.Live
  arities : c.arities.Live
  arities_valid : c.arities.Valid
  selector : c.selector.Live

-- [proof->req~formalcd-metamodel-disciplines~1]
theorem live_exact (c : Code.{p,s,av,ae,v,e,u,w} Id σ G U) : Nonempty c.Live ↔ c.Valid := by
  constructor
  · rintro ⟨h⟩
    exact ⟨(BendNameDiscipline.Code.live_exact _).mp ⟨h.names⟩,h.arities_valid⟩
  · intro h
    obtain ⟨names⟩ := (BendNameDiscipline.Code.live_exact _).mpr h.1
    exact ⟨⟨names,c.arities.live,h.2,c.selector.live⟩⟩

/-- Concrete built-ins are reused verbatim. Name admission retains every raw
vertex/arrow; arity admission retains the fixed selected descriptor envelope. -/
-- [impl->req~formalcd-metamodel-disciplines~1]
noncomputable def meaning (c : Code.{p,s,av,ae,v,e,u,w} Id σ G U)
    (registry : BendStructure.Registry Id) (valid : c.Valid)
    (symbol : BendMetamodelShape.Symbol)
    (binding : BendMorphism.Code (BendMetamodelShape.arities symbol) (BendAmbientGraph.rawGraph.{u,w} U)) : Prop :=
  match symbol with
  | .inl p => Nonempty (BendPredicateInterpretation.Evidence p binding)
  | .inr .nd => ∃ b : BendAmbientGraph.Binding.{u,w,0,0} BendMetamodelShape.nameShape U,
      b.map.code = binding ∧ BendNameDiscipline.Meaning c.names registry b
  | .inr .ad => c.selector.Evidence (c.arities.toOrdinary valid.2) binding

-- [proof->req~dpgraph-interpretation~1]
theorem meaning_respects (c : Code.{p,s,av,ae,v,e,u,w} Id σ G U)
    (registry : BendStructure.Registry Id) (valid : c.Valid)
    (p : BendMetamodelShape.Symbol)
    (a b : BendMorphism.Code (BendMetamodelShape.arities p) (BendAmbientGraph.rawGraph.{u,w} U))
    (same : a.Same b) : c.meaning registry valid p a ↔ c.meaning registry valid p b := by
  have equal := (BendMorphism.Code.same_iff_eq a b).mp same
  cases equal
  rfl

/-- The actual interpretation on the existing extended raw graph signature. -/
-- [impl->req~dpgraph-interpretation~1]
noncomputable def interpretation (c : Code.{p,s,av,ae,v,e,u,w} Id σ G U)
    (registry : BendStructure.Registry Id) (valid : c.Valid) :
    Interpretation BendMetamodelShape.vocabulary.signature (BendAmbientGraph.rawGraph.{u,w} U).carrier where
  meaning p := {d | c.meaning registry valid p (BendMorphism.Map.fromPrefunctor
    (G := BendMetamodelShape.arities p) (H := BendAmbientGraph.rawGraph U) d).code}

-- [proof->req~dpgraph-interpretation~1]
theorem interpretation_action (c : Code.{p,s,av,ae,v,e,u,w} Id σ G U)
    (registry : BendStructure.Registry Id) (valid : c.Valid) (p : BendMetamodelShape.Symbol)
    (binding : BendMorphism.Map (BendMetamodelShape.arities p) (BendAmbientGraph.rawGraph.{u,w} U)) :
    binding.toPrefunctor ∈ (c.interpretation registry valid).meaning p ↔
      c.meaning registry valid p binding.code := by
  change c.meaning registry valid p (BendMorphism.Map.fromPrefunctor binding.toPrefunctor).code ↔ _
  rw [BendMorphism.Map.from_to]

-- [proof->req~dpgraph-interpretation~1]
theorem satisfaction_action (c : Code.{p,s,av,ae,v,e,u,w} Id σ G U)
    (registry : BendStructure.Registry Id) (valid : c.Valid) (p : BendMetamodelShape.Symbol)
    {H : BendMorphism.Graph} (binding : BendMorphism.Map (BendMetamodelShape.arities p) H)
    (model : BendMorphism.Map H (BendAmbientGraph.rawGraph.{u,w} U)) :
    (c.interpretation registry valid).Satisfies model.toPrefunctor ⟨p,binding.toPrefunctor⟩ ↔
      c.meaning registry valid p (binding.comp model).code := by
  exact c.interpretation_action registry valid p (binding.comp model)

-- [proof->req~formalcd-signature-extension~1]
theorem builtin_exact (c : Code.{p,s,av,ae,v,e,u,w} Id σ G U)
    (registry : BendStructure.Registry Id) (valid : c.Valid) (p : Predicates.Symbol)
    (b : BendAmbientGraph.Binding.{u,w,0,0} (BendPredicateSignature.arity p) U) :
    c.meaning registry valid (.inl p) b.map.code ↔
      (BendPredicateSignature.fromOriginal p).comp b.decode ∈ (Predicates.interpretation U).meaning p :=
  BendPredicateInterpretation.evidence_exact b

-- [proof->req~formalcd-metamodel-disciplines~1]
theorem name_exact (c : Code.{p,s,av,ae,v,e,u,w} Id σ G U)
    (registry : BendStructure.Registry Id) (valid : c.Valid)
    (b : BendAmbientGraph.Binding.{u,w,0,0} BendMetamodelShape.nameShape U) :
    c.meaning registry valid (.inr .nd) b.map.code ↔
      NameDiscipline (c.names.toContext registry valid.1) (BendMetamodelShape.nameFrom.comp b.decode) := by
  change (∃ b', b'.map.code = b.map.code ∧ BendNameDiscipline.Meaning c.names registry b') ↔ _
  constructor
  · rintro ⟨b',equal,proof⟩
    apply (BendNameDiscipline.meaning_exact c.names registry valid.1 b).mp
    apply (BendNameDiscipline.meaning_respects c.names registry b' b ?_).mp proof
    exact (BendMorphism.Code.same_iff_eq _ _).mpr equal
  · intro proof
    exact ⟨b,rfl,(BendNameDiscipline.meaning_exact c.names registry valid.1 b).mpr proof⟩

-- [proof->req~formalcd-metamodel-disciplines~1]
theorem arity_exact (c : Code.{p,s,av,ae,v,e,u,w} Id σ G U)
    (registry : BendStructure.Registry Id) (valid : c.Valid)
    (packet : AdmittedPacket.{u,w} U) :
    c.meaning registry valid (.inr .ad) packet.val.binding ↔
      ArityDiscipline (c.arities.toOrdinary valid.2) packet.decode
        (BendArityDiscipline.Descriptor.decode (c.selector.describe packet)) :=
  (c.selector.evidence_exact _ packet).trans (BendArityDiscipline.meaning_exact _ _ _)

-- [proof->req~formalcd-formula-identity~1]
theorem literal_key_unchanged (c : Code.{p,s,av,ae,v,e,u,w} Id σ G U)
    (registry : BendStructure.Registry Id) (valid : c.Valid)
    (b : BendAmbientGraph.Binding.{u,w,0,0} (BendPredicateSignature.arity (.key 2)) U) :
    c.meaning registry valid (.inl (.key 2)) b.map.code ↔
      Key (fun i => ((BendPredicateSignature.fromOriginal (.key 2)).comp b.decode).map
        (Arity.OutEdge.edge i)) := c.builtin_exact registry valid (.key 2) b

/-- Every ordinary context supplies the same name/arity data and one fixed
adapted selector for a supplied presentation assignment. -/
noncomputable def ofOrdinary (registry : BendStructure.Registry Id)
    (assignment : Assignment.{u,w} U)
    (context : Metamodel.Context.{p,s,av,ae,v,e,u,w} registry.decode σ G U) :
    Code.{p,s,av,ae,v,e,u,w} Id σ G U :=
  ⟨BendNameDiscipline.ofContext context.names,
   BendArityDiscipline.Context.ofOrdinary context.arities,assignment.selector context⟩

theorem ofOrdinary_valid (registry : BendStructure.Registry Id)
    (assignment : Assignment.{u,w} U)
    (context : Metamodel.Context.{p,s,av,ae,v,e,u,w} registry.decode σ G U) :
    (ofOrdinary registry assignment context).Valid :=
  ⟨BendNameDiscipline.ofContext_valid context.names,
   BendArityDiscipline.Context.ofOrdinary_valid context.arities⟩

-- [proof->req~formalcd-metamodel-disciplines~1]
theorem ofOrdinary_name (registry : BendStructure.Registry Id)
    (assignment : Assignment.{u,w} U)
    (context : Metamodel.Context.{p,s,av,ae,v,e,u,w} registry.decode σ G U)
    (b : BendAmbientGraph.Binding.{u,w,0,0} BendMetamodelShape.nameShape U) :
    (ofOrdinary registry assignment context).meaning registry (ofOrdinary_valid registry assignment context)
      (.inr .nd) b.map.code ↔
      NameDiscipline context.names (BendMetamodelShape.nameFrom.comp b.decode) := by
  rw [name_exact]
  change NameDiscipline ((BendNameDiscipline.ofContext context.names).toContext registry
    (BendNameDiscipline.ofContext_valid context.names)) _ ↔ _
  rw [BendNameDiscipline.every_context]
  rfl

-- [proof->req~formalcd-metamodel-disciplines~1]
theorem ofOrdinary_arity (registry : BendStructure.Registry Id)
    (assignment : Assignment.{u,w} U)
    (context : Metamodel.Context.{p,s,av,ae,v,e,u,w} registry.decode σ G U)
    (packet : AdmittedPacket.{u,w} U) :
    (ofOrdinary registry assignment context).meaning registry (ofOrdinary_valid registry assignment context)
      (.inr .ad) packet.val.binding ↔
      ArityDiscipline context.arities (assignment.reference packet)
        (context.describe (assignment.reference packet)) :=
  assignment.arity_exact context packet

/-- The native full-formula transport changes the actual composed binding,
including its symbol and isolated vertices, exactly by semantic formula equality. -/
-- [proof->req~formalcd-formula-identity~1]
theorem formula_satisfaction_transport (c : Code.{p,s,av,ae,v,e,u,w} Id σ G U)
    (registry : BendStructure.Registry Id) (valid : c.Valid)
    {H : BendMorphism.Graph} (model : BendMorphism.Code H (BendAmbientGraph.rawGraph.{u,w} U))
    (f g : BendVocabulary.FormulaCode BendMetamodelShape.Symbol BendMetamodelShape.arities H)
    (same : BendVocabulary.FormulaCode.Same f g) :
    c.meaning registry valid f.symbol (f.binding.comp model) ↔
      c.meaning registry valid g.symbol (g.binding.comp model) := by
  have equal := (BendVocabulary.FormulaCode.same_exact f g).mp same
  cases equal
  rfl

end Code

/-- Existing ordinary satisfaction is recovered at a chosen original full
metamodel binding, with exactly the descriptor selected on that binding. -/
-- [proof->req~formalcd-metamodel-disciplines~1]
theorem satisfies_ad_original {R : Registry.{p}} {σ : Signature.{s,av,ae}} {G : Quiv.{v,e}} {U : Type u}
    (context : Metamodel.Context.{p,s,av,ae,v,e,u,w} R σ G U)
    (model : Metamodel.graph ⥤q semanticGraph.{u,w} U) :
    ((Assignment.atBinding (arityBinding.comp model)).selector context).Evidence context.arities
      (Assignment.original (arityBinding.comp model)).val.binding ↔
      (Metamodel.interpretation context).Satisfies model ad :=
  (Assignment.every_original_binding context _).trans (Metamodel.satisfies_ad context model).symm

end FormalCD.BendDisciplineInterpretation
