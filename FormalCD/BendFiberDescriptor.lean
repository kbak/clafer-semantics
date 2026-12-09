module

public import FormalCD.BendDisciplineInterpretation

/-! Selected-fiber descriptors for SoSyM §6.1.3 and Appendix 2 Definition 8.
A native index is queried only on the selected formula's actual argument fiber.
Its output identity is the dependent pair of formula object and arity arrow.
The mathematical model uses the established full raw-candidate equivalence and
forgets only proof boxes. It does not assert native UIP or decidability of
symbols, objects, links, or full bindings. Off-selected ordinary descriptor
queries are semantically unused; their completion below does not change any
selected candidate, occurrence index, or discipline truth.
-/

@[expose] public section
universe x i y a b s av ae v e u w p j
namespace FormalCD.BendFiberDescriptor
open CategoryTheory DPGraph DPGraph.Predicates Metamodel BendArityDiscipline

/-- Equality of packed occurrences with a fixed owner is ordinary arrow
identity in the set model. No corresponding native primitive elimination is
assumed. -/
-- [proof->req~span-family-correspondence~1]
theorem packed_same {A : Type a} {I : A → Type i} (owner : A) (l r : I owner) :
    (⟨owner,l⟩ : Sigma I) = ⟨owner,r⟩ ↔ l = r :=
  ⟨fun h => eq_of_heq (Sigma.mk.inj h).2,fun h => h ▸ rfl⟩

/-- The actual native wrapper is lossless, including the dependent owner.
This equivalence accounts for the ambient argument-span boxes. -/
-- [proof->req~span-representation~1]
def boxedOccurrences {A : Type a} (I : A → Type i) :
    BendAmbientGraph.Box (Sigma I) ≃
      (Σ owner : BendAmbientGraph.Box A, BendAmbientGraph.Box (I owner.value)) where
  toFun h := ⟨⟨h.value.1⟩,⟨h.value.2⟩⟩
  invFun h := ⟨⟨h.1.value,h.2.value⟩⟩
  left_inv h := by cases h; rfl
  right_inv h := by rcases h with ⟨⟨a⟩,⟨i⟩⟩; rfl

-- [proof->req~span-family-correspondence~1]
theorem boxed_same {A : Type a} {I : A → Type i} (owner : BendAmbientGraph.Box A)
    (l r : BendAmbientGraph.Box (I owner.value)) :
    (⟨owner,l⟩ : Sigma (fun a : BendAmbientGraph.Box A => BendAmbientGraph.Box (I a.value))) = ⟨owner,r⟩ ↔
      l.value = r.value := by
  rw [packed_same]
  exact ⟨fun h => congrArg BendAmbientGraph.Box.value h,fun h => by cases l; cases r; cases h; rfl⟩

/-- Unlike a global key-index function, a raw fiber callback may see duplicate
supports. Coherence says that those supports still have one semantic index. -/
-- [impl->req~formalcd-metamodel-disciplines~1]
structure Indexed {X : Type x} {I : Type i} {Y : Type y}
    (key : X → I) (index : X → Option Y) (value : X → Y → Prop) where
  forward : ∀ x, {y // index x = some y ∧ value x y}
  backward : ∀ y, {x // index x = some y}
  injective : ∀ x z y t, index x = some y → index z = some t → y = t → key x = key z
  coherent : ∀ x z y t, index x = some y → index z = some t → key x = key z → y = t

namespace Indexed
variable {X : Type x} {I : Type i} {Y : Type y}
  {key : X → I} {index : X → Option Y} {value : X → Y → Prop}

noncomputable def action (h : Indexed key index value) (k : Set.range key) : Y :=
  (h.forward k.property.choose).val

theorem action_at (h : Indexed key index value) (x : X) :
    h.action ⟨key x,x,rfl⟩ = (h.forward x).val :=
  h.coherent _ x _ _ (h.forward _).property.1 (h.forward x).property.1
    (show key (show Set.range key from ⟨key x,x,rfl⟩).property.choose = key x from
      (show Set.range key from ⟨key x,x,rfl⟩).property.choose_spec)

noncomputable def equiv (h : Indexed key index value) : Set.range key ≃ Y :=
  Equiv.ofBijective h.action ⟨by
    intro k l same
    exact Subtype.ext (k.property.choose_spec.symm.trans
      ((h.injective _ _ _ _ (h.forward _).property.1 (h.forward _).property.1 same).trans
        l.property.choose_spec)), by
    intro y
    obtain ⟨x,hx⟩ := h.backward y
    refine ⟨⟨key x,x,rfl⟩, ?_⟩
    exact (h.action_at x).trans (Option.some.inj ((h.forward x).property.1.symm.trans hx))⟩

theorem equiv_index (h : Indexed key index value) (x : X) :
    index x = some (h.equiv ⟨key x,x,rfl⟩) := by
  change index x = some (h.action _)
  rw [h.action_at]
  exact (h.forward x).property.1

theorem equiv_value (h : Indexed key index value) (x : X) :
    value x (h.equiv ⟨key x,x,rfl⟩) := by
  change value x (h.action _)
  rw [h.action_at]
  exact (h.forward x).property.2

noncomputable def ofEquiv (f : Set.range key ≃ Y)
    (indices : ∀ x, index x = some (f ⟨key x,x,rfl⟩))
    (values : ∀ x, value x (f ⟨key x,x,rfl⟩)) : Indexed key index value where
  forward x := ⟨_,indices x,values x⟩
  backward y := ⟨(f.symm y).property.choose, by
    rw [indices]
    congr 1
    have eq : (⟨key (f.symm y).property.choose,(f.symm y).property.choose,rfl⟩ : Set.range key) = f.symm y :=
      Subtype.ext (f.symm y).property.choose_spec
    rw [eq,f.apply_symm_apply]⟩
  injective x z y t hx hz same := by
    have eq := Option.some.inj ((indices x).symm.trans (hx.trans (congrArg some same |>.trans (hz.symm.trans (indices z)))))
    exact congrArg Subtype.val (f.injective eq)
  coherent x z y t hx hz same := by
    have eq : (⟨key x,x,rfl⟩ : Set.range key) = ⟨key z,z,rfl⟩ := Subtype.ext same
    exact Option.some.inj (hx.symm.trans ((indices x).trans
      (congrArg (fun k => some (f k)) eq |>.trans ((indices z).symm.trans hz))))

-- [proof->req~formalcd-metamodel-disciplines~1]
theorem exact : Nonempty (Indexed key index value) ↔
    ∃ f : Set.range key ≃ Y,
      (∀ x, index x = some (f ⟨key x,x,rfl⟩)) ∧ (∀ x, value x (f ⟨key x,x,rfl⟩)) :=
  ⟨fun ⟨h⟩ => ⟨h.equiv,h.equiv_index,h.equiv_value⟩,
   fun ⟨f,hi,hv⟩ => ⟨ofEquiv f hi hv⟩⟩

end Indexed

-- [proof->req~formalcd-metamodel-disciplines~1]
theorem direct_exact {X : Type x} {Y : Type y} (index : X → Option Y) (value : X → Y → Prop) :
    Nonempty (Indexed id index value) ↔
      ∃ f : X ≃ Y, (∀ x, index x = some (f x)) ∧ (∀ x, value x (f x)) := by
  rw [Indexed.exact]
  let e : X ≃ Set.range (@id X) := ⟨fun x => ⟨x,x,rfl⟩,Subtype.val,fun _ => rfl,fun _ => rfl⟩
  exact ⟨fun ⟨f,hi,hv⟩ => ⟨e.trans f,hi,hv⟩,
    fun ⟨f,hi,hv⟩ => ⟨e.symm.trans f,hi,hv⟩⟩

/-- Exact raw-fiber accounting. Coherence, rather than support equality, makes
an occurrence index descend to the original semantic link fiber. -/
-- [proof->req~span-family-correspondence~1]
theorem fiber_exact {A : Type a} {B : Type b} {I : Type i} {Y : Type y}
    {q : Span.{a,b,w} A B} (p : BendSupport.Presentation q I) (a : A)
    (index : q.toFamily.Index a → Option Y) (value : q.toFamily.Index a → Y → Prop) :
    Nonempty (Indexed (fun l : q.toFamily.Index a => p.key l.val) index value) ↔
    ∃ f : p.toSpan.toFamily.Index a ≃ Y,
      (∀ l, index l = some (f (BendBagKey.presentFiber p a l))) ∧
      (∀ l, value l (f (BendBagKey.presentFiber p a l))) := by
  rw [Indexed.exact]
  constructor
  · rintro ⟨f,hi,hv⟩
    refine ⟨(BendBagKey.fiberHeadEquiv p a).symm.trans f, ?_, ?_⟩
    · intro l
      change index l = some (f ((BendBagKey.fiberHeadEquiv p a).symm (BendBagKey.presentFiber p a l)))
      rw [← BendBagKey.fiberHead_present,Equiv.symm_apply_apply]
      exact hi l
    · intro l
      change value l (f ((BendBagKey.fiberHeadEquiv p a).symm (BendBagKey.presentFiber p a l)))
      rw [← BendBagKey.fiberHead_present,Equiv.symm_apply_apply]
      exact hv l
  · rintro ⟨f,hi,hv⟩
    refine ⟨(BendBagKey.fiberHeadEquiv p a).trans f, ?_, ?_⟩
    · intro l
      change index l = some (f ((BendBagKey.fiberHeadEquiv p a) ((BendBagKey.fiber p a).present l)))
      rw [BendBagKey.fiberHead_present]
      exact hi l
    · intro l
      change value l (f ((BendBagKey.fiberHeadEquiv p a) ((BendBagKey.fiber p a).present l)))
      rw [BendBagKey.fiberHead_present]
      exact hv l

variable {σ : Signature.{s,av,ae}} {G : Quiv.{v,e}} {U : Type u}

def Edges : Option (Candidate σ G) → Type (max av ae)
  | none => PEmpty
  | some c => ArrowData (σ.arity c.symbol)

/-- Candidates are observed through Original.candidateEquiv, which preserves
all raw vertex/edge actions and incidence. Box is the identity wrapper here. -/
-- [impl->req~formalcd-formula-identity~1]
structure Code (d : arityShape ⥤q semanticGraph.{u,w} U) where
  candidate : objects d .formula → Option (Candidate σ G)
  index : ∀ f, (d.map ArityEdge.args).toFamily.Index f → Option (Edges (candidate f))

namespace Code
variable {d : arityShape ⥤q semanticGraph.{u,w} U}

def selectedEquiv (slot : Option (Candidate σ G)) (c : Candidate σ G) (h : slot = some c) :
    Edges slot ≃ ArrowData (σ.arity c.symbol) := h ▸ Equiv.refl _

noncomputable def decode (D : Code (σ := σ) (G := G) d) : ArityDescriptor (σ := σ) (G := G) d where
  candidate := D.candidate
  index f c l := by
    classical
    exact if h : D.candidate f = some c then
      (D.index f l).map (selectedEquiv _ c h) else none

def encode (D : ArityDescriptor (σ := σ) (G := G) d) : Code (σ := σ) (G := G) d where
  candidate := D.candidate
  index f l := match D.candidate f with
    | none => none
    | some c => D.index f c l

/-- Equality of selected indices, with exactly the actual candidate fixed. -/
-- [proof->req~formalcd-formula-identity~1]
theorem decode_index (D : Code (σ := σ) (G := G) d) (f : objects d .formula)
    (c : Candidate σ G) (h : D.candidate f = some c) (l) :
    D.decode.index f c l = (D.index f l).map (selectedEquiv _ c h) := by
  classical
  simp only [decode,dite_eq_left h]

-- [proof->req~formalcd-formula-identity~1]
theorem encode_index (D : ArityDescriptor (σ := σ) (G := G) d) (f : objects d .formula)
    (c : Candidate σ G) (h : D.candidate f = some c) (l) :
    ((encode D).index f l).map (selectedEquiv _ c h) = D.index f c l := by
  simp only [encode]
  generalize hx : D.candidate f = slot at *
  cases h
  change Option.map id (D.index f c l) = D.index f c l
  exact congrFun Option.map_id _

end Code

variable {d : arityShape ⥤q semanticGraph.{u,w} U}

def ArgumentValue (C : ArityContext σ G U)
    (slot : Option (Candidate σ G)) (l : (d.map ArityEdge.args).Link) : Edges slot → Prop :=
  match slot with
  | none => fun e => nomatch e
  | some c => fun e => ((d.map ArityEdge.args).target l).val = C.arrow (c.argument e)

-- [proof->req~formalcd-metamodel-disciplines~1]
theorem selected_indexed_exact (C : ArityContext σ G U)
    (f : objects d .formula) (slot : Option (Candidate σ G))
    (index : (d.map ArityEdge.args).toFamily.Index f → Option (Edges slot))
    (c : Candidate σ G) (selected : slot = some c) :
    Nonempty (Indexed id index (fun l e => ArgumentValue C slot l.val e)) ↔
    ∃ eqv : (d.map ArityEdge.args).toFamily.Index f ≃ ArrowData (σ.arity c.symbol),
      (∀ l, (index l).map (Code.selectedEquiv slot c selected) = some (eqv l)) ∧
      (∀ l, ((d.map ArityEdge.args).target l.val).val = C.arrow (c.argument (eqv l))) := by
  subst slot
  change Nonempty (Indexed id index (fun l e => ((d.map ArityEdge.args).target l.val).val = C.arrow (c.argument e))) ↔
    ∃ eqv : (d.map ArityEdge.args).toFamily.Index f ≃ ArrowData (σ.arity c.symbol),
      (∀ l, (index l).map id = some (eqv l)) ∧
      (∀ l, ((d.map ArityEdge.args).target l.val).val = C.arrow (c.argument (eqv l)))
  constructor
  · intro h
    obtain ⟨eqv,indices,targets⟩ := (direct_exact index
      (fun l e => ((d.map ArityEdge.args).target l.val).val = C.arrow (c.argument e))).mp h
    exact ⟨eqv,fun l => (congrFun Option.map_id (index l)).trans (indices l),targets⟩
  · rintro ⟨eqv,indices,targets⟩
    exact (direct_exact index (fun l e => ((d.map ArityEdge.args).target l.val).val = C.arrow (c.argument e))).mpr
      ⟨eqv,fun l => (congrFun Option.map_id (index l)).symm.trans (indices l),targets⟩

/-- These are the native fields after interpreting original support keys by
fiber_exact. Coherent raw callbacks are not assumed to distinguish supports. -/
-- [impl->req~formalcd-metamodel-disciplines~1]
structure At (C : ArityContext σ G U) (D : Code (σ := σ) (G := G) d) (f : objects d .formula) where
  candidate : Candidate σ G
  selected : D.candidate f = some candidate
  admitted : candidate.Valid
  indexed : Indexed id (D.index f) (fun l e => ArgumentValue C (D.candidate f) l.val e)
  pred_nonempty : (d.map ArityEdge.pred).toFamily.Index f
  pred_values : ∀ l : (d.map ArityEdge.pred).toFamily.Index f,
    ((d.map ArityEdge.pred).target l.val).val = C.symbol candidate.symbol

-- [proof->req~formalcd-metamodel-disciplines~1]
theorem validAt_exact (C : ArityContext σ G U) (D : Code (σ := σ) (G := G) d)
    (f : objects d .formula) : Nonempty (At C D f) ↔ D.decode.ValidAt C f := by
  constructor
  · rintro ⟨⟨c,selected,admitted,indexed,pred,values⟩⟩
    obtain ⟨eqv,indices,targets⟩ := (selected_indexed_exact C f _ _ c selected).mp ⟨indexed⟩
    refine ⟨c,selected,admitted,⟨eqv,?_,targets⟩,⟨pred⟩,values⟩
    intro l
    exact (D.decode_index f c selected l).trans (indices l)
  · rintro ⟨c,selected,admitted,⟨eqv,indices,targets⟩,⟨pred⟩,values⟩
    have selected' : D.candidate f = some c := selected
    obtain ⟨indexed⟩ := (selected_indexed_exact C f _ _ c selected').mpr
      ⟨eqv,fun l => (D.decode_index f c selected' l).symm.trans (indices l),targets⟩
    exact ⟨⟨c,selected',admitted,indexed,pred,values⟩⟩

/-- Arbitrary ordinary data, including absent/malformed descriptors, is encoded
without accepting it. Only the selected candidate is queried. -/
-- [proof->req~formalcd-metamodel-disciplines~1]
theorem encode_validAt (C : ArityContext σ G U)
    (D : ArityDescriptor (σ := σ) (G := G) d) (f : objects d .formula) :
    Nonempty (At C (Code.encode D) f) ↔ D.ValidAt C f := by
  rw [validAt_exact]
  constructor
  · rintro ⟨c,selected,admitted,⟨eqv,indices,targets⟩,pred,values⟩
    refine ⟨c,selected,admitted,⟨eqv,?_,targets⟩,pred,values⟩
    intro l
    exact (Code.encode_index D f c selected l).symm.trans
      (((Code.encode D).decode_index f c selected l).symm.trans (indices l))
  · rintro ⟨c,selected,admitted,⟨eqv,indices,targets⟩,pred,values⟩
    refine ⟨c,selected,admitted,⟨eqv,?_,targets⟩,pred,values⟩
    intro l
    exact ((Code.encode D).decode_index f c selected l).trans
      ((Code.encode_index D f c selected l).trans (indices l))

-- [impl->req~formalcd-metamodel-disciplines~1]
structure Meaning (C : ArityContext σ G U) (d : arityShape ⥤q semanticGraph.{u,w} U)
    (D : Code (σ := σ) (G := G) d) where
  classes : objects d .class = Set.range C.vertex
  maps : objects d .map = Set.range C.arrow
  symbols : objects d .signature = Set.range C.symbol
  sources : ∀ e (l : (d.map ArityEdge.so).Link),
    ((d.map ArityEdge.so).source l).val = C.arrow e →
    ((d.map ArityEdge.so).target l).val = C.vertex e.1
  targets : ∀ e (l : (d.map ArityEdge.ta).Link),
    ((d.map ArityEdge.ta).source l).val = C.arrow e →
    ((d.map ArityEdge.ta).target l).val = C.vertex e.2.1
  formulas : ∀ f, At C D f

-- [proof->req~formalcd-metamodel-disciplines~1]
theorem meaning_exact (C : ArityContext σ G U) (d : arityShape ⥤q semanticGraph.{u,w} U)
    (D : Code (σ := σ) (G := G) d) :
    Nonempty (Meaning C d D) ↔ ArityDiscipline C d D.decode := by
  constructor
  · rintro ⟨h⟩
    exact ⟨h.classes,h.maps,h.symbols,h.sources,h.targets,
      fun f => (validAt_exact C D f).mp ⟨h.formulas f⟩⟩
  · intro h
    exact ⟨⟨h.classes,h.maps,h.symbols,h.sources,h.targets,
      fun f => Classical.choice ((validAt_exact C D f).mpr (h.formulas f))⟩⟩

-- [proof->req~formalcd-metamodel-disciplines~1]
theorem encode_meaning_exact (C : ArityContext σ G U) (d : arityShape ⥤q semanticGraph.{u,w} U)
    (D : ArityDescriptor (σ := σ) (G := G) d) :
    Nonempty (Meaning C d (Code.encode D)) ↔ ArityDiscipline C d D := by
  constructor
  · rintro ⟨h⟩
    exact ⟨h.classes,h.maps,h.symbols,h.sources,h.targets,
      fun f => (encode_validAt C D f).mp ⟨h.formulas f⟩⟩
  · intro h
    exact ⟨⟨h.classes,h.maps,h.symbols,h.sources,h.targets,
      fun f => Classical.choice ((encode_validAt C D f).mpr (h.formulas f))⟩⟩

/-- A fixed choice for each admitted complete packet. Admission of these choices
is deliberately not part of the selector data. Invalid raw packets can be
completed by the everywhere-missing descriptor and never witness meaning. -/
-- [impl->req~formalcd-metamodel-disciplines~1]
structure Selector (σ : Signature.{s,av,ae}) (G : Quiv.{v,e}) (U : Type u) where
  describe : ∀ packet : BendDisciplineInterpretation.AdmittedPacket.{u,w} U,
    Code (σ := σ) (G := G) packet.decode

namespace Selector

structure Live (c : Selector.{s,av,ae,v,e,u,w} σ G U) where
  describe : ∀ packet, {actual // actual = c.describe packet}

def live (c : Selector.{s,av,ae,v,e,u,w} σ G U) : c.Live := ⟨fun p => ⟨c.describe p,rfl⟩⟩

-- [proof->req~formalcd-metamodel-disciplines~1]
theorem live_exact (c : Selector.{s,av,ae,v,e,u,w} σ G U) : Nonempty c.Live := ⟨c.live⟩

-- [proof->req~formalcd-metamodel-disciplines~1]
theorem choice_unique (c : Selector.{s,av,ae,v,e,u,w} σ G U)
    (packet : BendDisciplineInterpretation.AdmittedPacket.{u,w} U)
    (a b : Code (σ := σ) (G := G) packet.decode)
    (ha : a = c.describe packet) (hb : b = c.describe packet) : a = b := ha.trans hb.symm

/-- The witness contains the chosen descriptor, never an existential substitute
for it. Complete binding equality is retained unchanged in the envelope. -/
-- [impl->req~formalcd-metamodel-disciplines~1]
def Evidence (c : Selector.{s,av,ae,v,e,u,w} σ G U) (context : ArityContext σ G U)
    (binding : BendMorphism.Code BendMetamodelShape.arityShape (BendAmbientGraph.rawGraph.{u,w} U)) : Prop :=
  ∃ (packet : BendDisciplineInterpretation.AdmittedPacket.{u,w} U)
    (descriptor : Code (σ := σ) (G := G) packet.decode),
    descriptor = c.describe packet ∧ packet.val.binding.Same binding ∧
      Nonempty (Meaning context packet.decode descriptor)

-- [proof->req~formalcd-metamodel-disciplines~1]
theorem evidence_exact (c : Selector.{s,av,ae,v,e,u,w} σ G U) (context : ArityContext σ G U)
    (packet : BendDisciplineInterpretation.AdmittedPacket.{u,w} U) :
    c.Evidence context packet.val.binding ↔
      Nonempty (Meaning context packet.decode (c.describe packet)) := by
  constructor
  · rintro ⟨other,descriptor,selected,same,proof⟩
    have equal : other = packet := (BendDisciplineInterpretation.AdmittedPacket.same_exact other packet).mp same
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

/-- Mathematical existence of a fixed selector extending one prescribed answer.
This is not a native equality decision procedure over packets or functions. -/
noncomputable def atPacket (packet : BendDisciplineInterpretation.AdmittedPacket.{u,w} U)
    (D : Code (σ := σ) (G := G) packet.decode) : Selector σ G U where
  describe other := by
    classical
    by_cases same : other = packet
    · subst other
      exact D
    · exact Code.encode (ArityDescriptor.missing other.decode)

-- [proof->req~formalcd-metamodel-disciplines~1]
theorem atPacket_selected (packet : BendDisciplineInterpretation.AdmittedPacket.{u,w} U)
    (D : Code (σ := σ) (G := G) packet.decode) : (atPacket packet D).describe packet = D := by
  classical
  simp [atPacket]

/-- Reusing the established context interpreter requires only a completion of
unselected index queries. The meaning of the fixed selected data is unchanged. -/
noncomputable def legacy (c : Selector.{s,av,ae,v,e,u,w} σ G U) :
    BendDisciplineInterpretation.Selector σ G U where
  describe p := BendArityDiscipline.Descriptor.encode (c.describe p).decode

-- [proof->req~formalcd-metamodel-disciplines~1]
theorem legacy_exact (c : Selector.{s,av,ae,v,e,u,w} σ G U) (context : ArityContext σ G U)
    (binding : BendMorphism.Code BendMetamodelShape.arityShape (BendAmbientGraph.rawGraph.{u,w} U)) :
    c.Evidence context binding ↔ c.legacy.Evidence context binding := by
  constructor
  · rintro ⟨packet,descriptor,selected,same,proof⟩
    subst descriptor
    exact ⟨packet,c.legacy.describe packet,rfl,same,
      (BendArityDiscipline.ordinary_meaning_exact _ _ _).mpr ((meaning_exact _ _ _).mp proof)⟩
  · rintro ⟨packet,descriptor,selected,same,proof⟩
    subst descriptor
    exact ⟨packet,c.describe packet,rfl,same,
      (meaning_exact _ _ _).mpr ((BendArityDiscipline.ordinary_meaning_exact _ _ _).mp proof)⟩

end Selector

/-- Native FiberContext admission checks the same external embeddings and live
selection only; no descriptor validity is assumed by the context. -/
structure Context (Id : Type p) (σ : Signature.{s,av,ae}) (G : Quiv.{v,e}) (U : Type u) where
  names : BendNameDiscipline.Code U Id
  arities : BendArityDiscipline.Context σ G U
  selector : Selector.{s,av,ae,v,e,u,w} σ G U

namespace Context
variable {Id : Type p}
def Valid (c : Context Id σ G U) : Prop := c.names.Valid ∧ c.arities.Valid
structure Live (c : Context Id σ G U) where
  names : c.names.Live
  arities : c.arities.Live
  valid : c.arities.Valid
  selector : c.selector.Live

-- [proof->req~formalcd-metamodel-disciplines~1]
theorem live_exact (c : Context Id σ G U) : Nonempty c.Live ↔ c.Valid := by
  constructor
  · rintro ⟨h⟩
    exact ⟨(BendNameDiscipline.Code.live_exact _).mp ⟨h.names⟩,h.valid⟩
  · intro h
    obtain ⟨names⟩ := (BendNameDiscipline.Code.live_exact _).mpr h.1
    exact ⟨⟨names,c.arities.live,h.2,c.selector.live⟩⟩

noncomputable def legacy (c : Context Id σ G U) :
    BendDisciplineInterpretation.Code Id σ G U := ⟨c.names,c.arities,c.selector.legacy⟩

-- [proof->req~formalcd-metamodel-disciplines~1]
theorem arity_exact (c : Context Id σ G U)
    (registry : BendStructure.Registry Id) (valid : c.Valid)
    (binding : BendMorphism.Code BendMetamodelShape.arityShape (BendAmbientGraph.rawGraph.{u,w} U)) :
    c.legacy.meaning registry valid (.inr .ad) binding ↔
      c.selector.Evidence (c.arities.toOrdinary valid.2) binding :=
  (c.selector.legacy_exact _ binding).symm
end Context

namespace Assignment
open BendDisciplineInterpretation (Assignment AdmittedPacket)
variable {R : Registry.{p}}

/-- The original context's actual descriptor is transported along the fixed
presentation correspondence before restricting it to selected-fiber queries. -/
noncomputable def selector (assignment : Assignment.{u,w} U)
    (context : Metamodel.Context.{p,s,av,ae,v,e,u,w} R σ G U) : Selector σ G U where
  describe packet := Code.encode
    ((assignment.correspondence packet).descriptor (context.describe (assignment.reference packet)))

-- [proof->req~formalcd-metamodel-disciplines~1]
theorem arity_exact (assignment : Assignment.{u,w} U)
    (context : Metamodel.Context.{p,s,av,ae,v,e,u,w} R σ G U)
    (packet : AdmittedPacket.{u,w} U) :
    (selector assignment context).Evidence context.arities packet.val.binding ↔
      ArityDiscipline context.arities (assignment.reference packet)
        (context.describe (assignment.reference packet)) := by
  rw [Selector.evidence_exact]
  change Nonempty (Meaning _ _ (Code.encode _)) ↔ _
  rw [encode_meaning_exact]
  exact (assignment.correspondence packet).discipline_exact context.arities _

-- [proof->req~formalcd-formula-identity~1]
theorem selected_candidate (assignment : Assignment.{u,w} U)
    (context : Metamodel.Context.{p,s,av,ae,v,e,u,w} R σ G U)
    (packet : AdmittedPacket.{u,w} U) (f : objects packet.decode .formula) :
    ((selector assignment context).describe packet).candidate f =
      (context.describe (assignment.reference packet)).candidate
        (((assignment.correspondence packet).object .formula).symm f) := rfl

-- [proof->req~formalcd-formula-identity~1]
theorem selected_index (assignment : Assignment.{u,w} U)
    (context : Metamodel.Context.{p,s,av,ae,v,e,u,w} R σ G U)
    (packet : AdmittedPacket.{u,w} U) (f : objects packet.decode .formula)
    (c : Metamodel.Candidate σ G)
    (selected : ((selector assignment context).describe packet).candidate f = some c)
    (l : (packet.decode.map ArityEdge.args).toFamily.Index f) :
    (((selector assignment context).describe packet).index f l).map
        (Code.selectedEquiv _ c selected) =
      (context.describe (assignment.reference packet)).index
        (((assignment.correspondence packet).object .formula).symm f) c
        (((assignment.correspondence packet).fiber ArityEdge.args
          (((assignment.correspondence packet).object .formula).symm f) f rfl).symm l) :=
  Code.encode_index ((assignment.correspondence packet).descriptor
    (context.describe (assignment.reference packet))) f c selected l

/-- Two-way completeness at every original diagram, preserving the descriptor
actually selected there. No span-isomorphism invariance of describe is assumed. -/
-- [proof->req~formalcd-metamodel-disciplines~1]
theorem every_original_binding (context : Metamodel.Context.{p,s,av,ae,v,e,u,w} R σ G U)
    (d : arityShape ⥤q semanticGraph.{u,w} U) :
    (selector (BendDisciplineInterpretation.Assignment.atBinding d) context).Evidence context.arities
      (BendDisciplineInterpretation.Assignment.original d).val.binding ↔
      ArityDiscipline context.arities d (context.describe d) := by
  rw [arity_exact,BendDisciplineInterpretation.Assignment.at_reference]

/-- Simultaneous correspondence needs one coherent presentation assignment for
the whole family; it is not inferred merely from single-binding completeness. -/
-- [proof->req~formalcd-metamodel-disciplines~1]
theorem family_exact (assignment : Assignment.{u,w} U)
    (context : Metamodel.Context.{p,s,av,ae,v,e,u,w} R σ G U)
    {J : Type j} (packets : J → AdmittedPacket.{u,w} U)
    (originals : J → (arityShape ⥤q semanticGraph.{u,w} U))
    (coherent : ∀ j, assignment.reference (packets j) = originals j) :
    (∀ j, (selector assignment context).Evidence context.arities (packets j).val.binding) ↔
      ∀ j, ArityDiscipline context.arities (originals j) (context.describe (originals j)) := by
  constructor
  · intro h j
    exact (coherent j) ▸ ((arity_exact assignment context (packets j)).mp (h j))
  · intro h j
    exact (arity_exact assignment context (packets j)).mpr ((coherent j).symm ▸ h j)

end Assignment

-- [proof->req~formalcd-metamodel-disciplines~1]
theorem satisfies_ad_original {R : Registry.{p}}
    (context : Metamodel.Context.{p,s,av,ae,v,e,u,w} R σ G U)
    (model : Metamodel.graph ⥤q semanticGraph.{u,w} U) :
    (Assignment.selector (BendDisciplineInterpretation.Assignment.atBinding (arityBinding.comp model)) context).Evidence
      context.arities (BendDisciplineInterpretation.Assignment.original (arityBinding.comp model)).val.binding ↔
      (Metamodel.interpretation context).Satisfies model ad :=
  (Assignment.every_original_binding context _).trans (Metamodel.satisfies_ad context model).symm

end FormalCD.BendFiberDescriptor
