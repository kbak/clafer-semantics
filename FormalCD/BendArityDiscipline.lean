module

public import FormalCD.Metamodel.Discipline
public import FormalCD.BendFormulaIdentity
public import DPGraph.BendBagKey
public import DPGraph.BendAmbientGraph
public import FormalCD.BendMetamodelShape

/-!
# Full indexed arity discipline

SoSyM Figure 21c and Appendix 2 Definition 8. Optional candidate/index data is
independent of acceptance. Live packets certify the same data as the ordinary
predicate. Indexing compares original semantic link keys and covers every arity
arrow, while repeated argument values are unrestricted. The finite metamodel
shape imposes no bound on signature, graph, ambient objects or link carriers.

This mathematical correspondence preserves Lean's independent universes. Native
Bend uses its established single universe. It is not a verified translation of
Bend source and uses no extra axiom beyond Lean's standard foundations.
-/
@[expose] public section
universe x i y z s av ae v e w w'

namespace FormalCD.BendArityDiscipline
open CategoryTheory DPGraph DPGraph.Predicates FormalCD.Metamodel

/-- A live forward choice with its value law, a backward choice for every arity
arrow, and injectivity on represented keys. The optional index is fixed data. -/
-- [impl->req~formalcd-metamodel-disciplines~1]
structure Indexed {X : Type x} {I : Type i} {Y : Type y}
    (key : X → I) (index : I → Option Y) (value : X → Y → Prop) where
  forward : ∀ x, {y // index (key x) = some y ∧ value x y}
  backward : ∀ y, {x // index (key x) = some y}
  injective : ∀ x x' y, index (key x) = some y → index (key x') = some y → key x = key x'

namespace Indexed
variable {X : Type x} {I : Type i} {Y : Type y}
  {key : X → I} {index : I → Option Y} {value : X → Y → Prop}

noncomputable def image (h : Indexed key index value) (i : Set.range key) : Y :=
  (h.forward i.property.choose).val

theorem image_index (h : Indexed key index value) (i : Set.range key) :
    index i.val = some (h.image i) := by
  simpa only [image, i.property.choose_spec] using (h.forward i.property.choose).property.1

noncomputable def equiv (h : Indexed key index value) : Set.range key ≃ Y :=
  Equiv.ofBijective h.image ⟨by
    intro a b eq
    apply Subtype.ext
    have ha := h.image_index a
    have hb := h.image_index b
    rw [eq] at ha
    exact a.property.choose_spec.symm.trans
      ((h.injective a.property.choose b.property.choose (h.image b)
        (by simpa only [a.property.choose_spec] using ha)
        (by simpa only [b.property.choose_spec] using hb)).trans b.property.choose_spec), by
    intro y
    obtain ⟨x, hx⟩ := h.backward y
    refine ⟨⟨key x, x, rfl⟩, ?_⟩
    exact Option.some.inj ((h.image_index ⟨key x,x,rfl⟩).symm.trans hx)⟩

theorem equiv_index (h : Indexed key index value) (x : X) :
    index (key x) = some (h.equiv ⟨key x,x,rfl⟩) := by
  change index (key x) = some (h.image ⟨key x,x,rfl⟩)
  exact h.image_index ⟨key x,x,rfl⟩

theorem equiv_value (h : Indexed key index value) (x : X) :
    value x (h.equiv ⟨key x,x,rfl⟩) := by
  have he : (h.forward x).val = h.equiv ⟨key x,x,rfl⟩ :=
    Option.some.inj ((h.forward x).property.1.symm.trans (h.equiv_index x))
  exact he ▸ (h.forward x).property.2

noncomputable def ofEquiv (f : Set.range key ≃ Y)
    (indices : ∀ x, index (key x) = some (f ⟨key x,x,rfl⟩))
    (values : ∀ x, value x (f ⟨key x,x,rfl⟩)) : Indexed key index value where
  forward x := ⟨f ⟨key x,x,rfl⟩, indices x, values x⟩
  backward y := ⟨(f.symm y).property.choose, by
    rw [indices]
    congr 1
    have hi : (⟨key (f.symm y).property.choose, (f.symm y).property.choose,rfl⟩ : Set.range key) = f.symm y :=
      Subtype.ext (f.symm y).property.choose_spec
    rw [hi, f.apply_symm_apply]⟩
  injective x x' y hx hx' := by
    have he : f ⟨key x,x,rfl⟩ = f ⟨key x',x',rfl⟩ :=
      Option.some.inj ((indices x).symm.trans (hx.trans (hx'.symm.trans (indices x'))))
    exact congrArg Subtype.val (f.injective he)

-- [proof->req~formalcd-metamodel-disciplines~1]
theorem exact : Nonempty (Indexed key index value) ↔
    ∃ f : Set.range key ≃ Y,
      (∀ x, index (key x) = some (f ⟨key x,x,rfl⟩)) ∧
      (∀ x, value x (f ⟨key x,x,rfl⟩)) :=
  ⟨fun ⟨h⟩ => ⟨h.equiv,h.equiv_index,h.equiv_value⟩,
   fun ⟨f,hi,hv⟩ => ⟨ofEquiv f hi hv⟩⟩

end Indexed

/-- Exact agreement at the actual represented fiber, not at raw support count. -/
-- [proof->req~formalcd-metamodel-disciplines~1]
theorem fiber_index_exact {A : Type x} {B : Type y} {I : Type i}
    {q : Span.{x,y,w} A B} (p : BendSupport.Presentation q I) (a : A)
    {Y : Type z} (index : I → Option Y) (value : q.toFamily.Index a → Y → Prop) :
    Nonempty (Indexed (fun l : q.toFamily.Index a => p.key l.val) index value) ↔
    ∃ f : p.toSpan.toFamily.Index a ≃ Y,
      (∀ l, index (p.key l.val) = some (f (BendBagKey.presentFiber p a l))) ∧
      (∀ l, value l (f (BendBagKey.presentFiber p a l))) := by
  rw [Indexed.exact]
  constructor
  · rintro ⟨f,hi,hv⟩
    refine ⟨(BendBagKey.fiberHeadEquiv p a).symm.trans f, ?_, ?_⟩
    · intro l
      change index (p.key l.val) = some (f ((BendBagKey.fiberHeadEquiv p a).symm (BendBagKey.presentFiber p a l)))
      rw [← BendBagKey.fiberHead_present, Equiv.symm_apply_apply]
      exact hi l
    · intro l
      change value l (f ((BendBagKey.fiberHeadEquiv p a).symm (BendBagKey.presentFiber p a l)))
      rw [← BendBagKey.fiberHead_present, Equiv.symm_apply_apply]
      exact hv l
  · rintro ⟨f,hi,hv⟩
    refine ⟨(BendBagKey.fiberHeadEquiv p a).trans f, ?_, ?_⟩
    · intro l
      change index (p.key l.val) = some (f ((BendBagKey.fiberHeadEquiv p a) ((BendBagKey.fiber p a).present l)))
      rw [BendBagKey.fiberHead_present]
      exact hi l
    · intro l
      change value l (f ((BendBagKey.fiberHeadEquiv p a) ((BendBagKey.fiber p a).present l)))
      rw [BendBagKey.fiberHead_present]
      exact hv l

/-- Endpoint checks on every support are exactly checks on represented links;
source/target respect of original keys is the already required span admission. -/
-- [proof->req~formalcd-metamodel-disciplines~1]
theorem endpoint_rule_exact {A : Type x} {B : Type y} {I : Type i} {E : Type e} {U : Type z}
    {q : Span.{x,y,w} A B} (p : BendSupport.Presentation q I)
    (a : A → U) (b : B → U) (arrow vertex : E → U) :
    (∀ e l, a (q.source l) = arrow e → b (q.target l) = vertex e) ↔
    (∀ e l, a (p.toSpan.source l) = arrow e → b (p.toSpan.target l) = vertex e) := by
  constructor
  · intro h e l
    obtain ⟨l,rfl⟩ := p.present_surjective l
    simpa only [p.source_present,p.target_present] using h e l
  · intro h e l
    simpa only [p.source_present,p.target_present] using h e (p.present l)

/-- Optional functions on represented key subsets extend to the ambient key
carrier. Outside the actual image, the descriptor may simply remain absent. -/
noncomputable def extendOption {X : Type x} {I : Type i} {Y : Type y}
    (j : X ↪ I) (f : X → Option Y) (i : I) : Option Y := by
  classical
  exact if h : ∃ x, j x = i then f h.choose else none

-- [proof->req~formalcd-metamodel-disciplines~1]
theorem extendOption_exact {X : Type x} {I : Type i} {Y : Type y}
    (j : X ↪ I) (f : X → Option Y) (x : X) : extendOption j f (j x) = f x := by
  classical
  simp only [extendOption, dite_eq_left (show ∃ y, j y = j x from ⟨x,rfl⟩)]
  congr 1
  exact j.injective (Exists.choose_spec (show ∃ y, j y = j x from ⟨x,rfl⟩))

/-- Typed raw arrow packets retain every hidden carrier, endpoint function and
identity-key function. The subtype certificates only record their endpoint types. -/
structure Packet (U : Type z) where
  formulas : BendAmbientGraph.Vertex U
  symbols : BendAmbientGraph.Vertex U
  maps : BendAmbientGraph.Vertex U
  classes : BendAmbientGraph.Vertex U
  so : {a : BendAmbientGraph.Arrow.{z,w} U // a.source = maps ∧ a.target = classes}
  ta : {a : BendAmbientGraph.Arrow.{z,w} U // a.source = maps ∧ a.target = classes}
  args : {a : BendAmbientGraph.Arrow.{z,w} U // a.source = formulas ∧ a.target = maps}
  pred : {a : BendAmbientGraph.Arrow.{z,w} U // a.source = formulas ∧ a.target = symbols}

namespace Packet
variable {U : Type z}

def binding (p : Packet.{z,w} U) :
    BendMorphism.Code BendMetamodelShape.arityShape (BendAmbientGraph.rawGraph.{z,w} U) where
  vertex
    | .formula => p.formulas
    | .signature => p.symbols
    | .map => p.maps
    | .class => p.classes
  edge
    | .so => p.so.val
    | .ta => p.ta.val
    | .args => p.args.val
    | .pred => p.pred.val

-- [proof->req~formalcd-metamodel-disciplines~1]
theorem binding_valid (p : Packet.{z,w} U) : p.binding.Valid := by
  constructor
  · intro e; cases e
    · exact p.so.property.1
    · exact p.ta.property.1
    · exact p.args.property.1
    · exact p.pred.property.1
  · intro e; cases e
    · exact p.so.property.2
    · exact p.ta.property.2
    · exact p.args.property.2
    · exact p.pred.property.2

/-- This is literal descriptor equality, not extent equality or span isomorphism.
It is the precise condition needed for a fixed context's descriptor selection. -/
-- [proof->req~formalcd-metamodel-disciplines~1]
theorem binding_injective (p q : Packet.{z,w} U) (same : p.binding.Same q.binding) : p = q := by
  rcases p with ⟨f,s,m,c,so,ta,args,pred⟩
  rcases q with ⟨f',s',m',c',so',ta',args',pred'⟩
  have hf := same.1 ArityNode.formula
  have hs := same.1 ArityNode.signature
  have hm := same.1 ArityNode.map
  have hc := same.1 ArityNode.class
  change f = f' at hf
  change s = s' at hs
  change m = m' at hm
  change c = c' at hc
  subst f'; subst s'; subst m'; subst c'
  have hso : so = so' := Subtype.ext (same.2 .so)
  have hta : ta = ta' := Subtype.ext (same.2 .ta)
  have hargs : args = args' := Subtype.ext (same.2 .args)
  have hpred : pred = pred' := Subtype.ext (same.2 .pred)
  subst so'; subst ta'; subst args'; subst pred'
  rfl

-- [proof->req~formalcd-metamodel-disciplines~1]
theorem same_exact (p q : Packet.{z,w} U) : p.binding.Same q.binding ↔ p = q :=
  ⟨binding_injective p q,fun h => h ▸ ⟨fun _ => rfl,fun _ => rfl⟩⟩

/-- Admission concerns all four vertices and all four original arrows. -/
def Admitted (p : Packet.{z,w} U) := BendAmbientGraph.Admission p.binding

def admittedBinding (p : Packet.{z,w} U) (h : p.Admitted) :
    BendAmbientGraph.Binding BendMetamodelShape.arityShape U :=
  ⟨⟨p.binding,p.binding_valid⟩,h⟩

noncomputable def decode (p : Packet.{z,w} U) (h : p.Admitted) :
    arityShape ⥤q semanticGraph.{z,w} U :=
  (BendMetamodelShape.Bridge.backward BendMetamodelShape.arityEquiv).comp (p.admittedBinding h).decode

end Packet

/-- Exactly the ordinary three embedding fields; validity is separate from data. -/
-- [impl->req~formalcd-metamodel-disciplines~1]
structure Context (σ : Signature.{s,av,ae}) (G : Quiv.{v,e}) (U : Type z) where
  symbol : σ.Symbol → U
  vertex : G → U
  arrow : ArrowData G → U

namespace Context
variable {σ : Signature.{s,av,ae}} {G : Quiv.{v,e}} {U : Type z}
def Valid (C : Context σ G U) : Prop :=
  Function.Injective C.symbol ∧ Function.Injective C.vertex ∧ Function.Injective C.arrow

def toOrdinary (C : Context σ G U) (h : C.Valid) : ArityContext σ G U :=
  ⟨⟨C.symbol,h.1⟩,⟨C.vertex,h.2.1⟩,⟨C.arrow,h.2.2⟩⟩

def ofOrdinary (C : ArityContext σ G U) : Context σ G U := ⟨C.symbol,C.vertex,C.arrow⟩
theorem ofOrdinary_valid (C : ArityContext σ G U) : (ofOrdinary C).Valid :=
  ⟨C.symbol.injective,C.vertex.injective,C.arrow.injective⟩

-- [proof->req~formalcd-metamodel-disciplines~1]
def equivalence : {C : Context σ G U // C.Valid} ≃ ArityContext σ G U where
  toFun C := C.val.toOrdinary C.property
  invFun C := ⟨ofOrdinary C,ofOrdinary_valid C⟩
  left_inv C := by cases C; rfl
  right_inv C := by cases C; rfl
/-- Runtime realizers only return the values of these fixed total functions. -/
structure Live (C : Context σ G U) where
  symbols : ∀ x, {y // y = C.symbol x}
  vertices : ∀ x, {y // y = C.vertex x}
  arrows : ∀ x, {y // y = C.arrow x}

def live (C : Context σ G U) : Live C :=
  ⟨fun x => ⟨C.symbol x,rfl⟩,fun x => ⟨C.vertex x,rfl⟩,fun x => ⟨C.arrow x,rfl⟩⟩

-- [proof->req~formalcd-metamodel-disciplines~1]
theorem live_admission_exact (C : Context σ G U) :
    (Nonempty (Live C) ∧ C.Valid) ↔ C.Valid := ⟨And.right,fun h => ⟨⟨live C⟩,h⟩⟩

end Context

private def idRange (X : Type x) : X ≃ Set.range (@id X) where
  toFun x := ⟨x,x,rfl⟩
  invFun x := x.val
  left_inv _ := rfl
  right_inv _ := rfl

-- [proof->req~formalcd-metamodel-disciplines~1]
theorem direct_index_exact {X : Type x} {Y : Type y}
    (index : X → Option Y) (value : X → Y → Prop) :
    Nonempty (Indexed id index value) ↔
    ∃ f : X ≃ Y, (∀ x, index x = some (f x)) ∧ (∀ x, value x (f x)) := by
  rw [Indexed.exact]
  constructor
  · rintro ⟨f,hi,hv⟩
    exact ⟨(idRange X).trans f,hi,hv⟩
  · rintro ⟨f,hi,hv⟩
    exact ⟨(idRange X).symm.trans f,hi,hv⟩

namespace Descriptor
open BendFormulaIdentity
variable {σ : Signature.{s,av,ae}} {G : Quiv.{v,e}} {U : Type z}

/-- The mathematical packet is interpreted on its admitted whole arity diagram.
Original.decode is the full raw-candidate correspondence, including isolated
vertices and both endpoints. Fiber keys are interpreted by fiber_index_exact. -/
-- [impl->req~formalcd-formula-identity~1]
structure Code (d : arityShape ⥤q semanticGraph.{z,w} U) where
  candidate : objects d .formula → Option (Original.Raw σ G)
  index : ∀ f (c : Original.Raw σ G),
    (d.map ArityEdge.args).toFamily.Index f → Option (ArrowData (σ.arity c.symbol))

def decode {d : arityShape ⥤q semanticGraph.{z,w} U} (D : Code (σ := σ) (G := G) d) :
    ArityDescriptor (σ := σ) (G := G) d where
  candidate f := (D.candidate f).map Original.decode
  index f c l := D.index f (Original.encode c) l

/-- No acceptance property is supplied by the descriptor. -/
def encode {d : arityShape ⥤q semanticGraph.{z,w} U} (D : ArityDescriptor (σ := σ) (G := G) d) :
    Code (σ := σ) (G := G) d where
  candidate f := (D.candidate f).map Original.encode
  index f c l := D.index f (Original.decode c) l

-- [proof->req~formalcd-formula-identity~1]
theorem decode_encode {d : arityShape ⥤q semanticGraph.{z,w} U} (D : ArityDescriptor (σ := σ) (G := G) d) :
    decode (encode D) = D := by
  cases D with
  | mk candidate index =>
    simp only [decode,encode]
    congr 1
    · funext f
      cases candidate f <;> simp [Original.decode_encode]

theorem index_roundtrip {d : arityShape ⥤q semanticGraph.{z,w} U}
    (D : Code (σ := σ) (G := G) d) (f : objects d .formula) (c : Original.Raw σ G)
    (l : (d.map ArityEdge.args).toFamily.Index f) :
    D.index f (Original.encode (Original.decode c)) l = D.index f c l := by
  rcases c with ⟨p,⟨vertices,edges⟩⟩
  rfl

-- [impl->req~formalcd-metamodel-disciplines~1]
structure At {d : arityShape ⥤q semanticGraph.{z,w} U}
    (C : ArityContext σ G U) (D : Code (σ := σ) (G := G) d) (f : objects d .formula) where
  candidate : Original.Raw σ G
  selected : D.candidate f = some candidate
  admitted : candidate.Valid
  indexed : Indexed id (D.index f candidate)
    (fun l e => ((d.map ArityEdge.args).target l.val).val = C.arrow ((Original.decode candidate).argument e))
  pred_nonempty : (d.map ArityEdge.pred).toFamily.Index f
  pred_values : ∀ l : (d.map ArityEdge.pred).toFamily.Index f,
    ((d.map ArityEdge.pred).target l.val).val = C.symbol candidate.symbol

-- [proof->req~formalcd-metamodel-disciplines~1]
theorem validAt_exact {d : arityShape ⥤q semanticGraph.{z,w} U}
    (C : ArityContext σ G U) (D : Code (σ := σ) (G := G) d) (f : objects d .formula) :
    Nonempty (At C D f) ↔ (decode D).ValidAt C f := by
  constructor
  · rintro ⟨⟨c,selected,admitted,indexed,pred,pred_values⟩⟩
    rcases c with ⟨p,⟨vertices,edges⟩⟩
    obtain ⟨eqv,indices,values⟩ := (direct_index_exact _ _).mp ⟨indexed⟩
    refine ⟨⟨p,vertices,edges⟩, ?_, (Original.incidence_exact _).mp admitted,
      ⟨eqv,indices,values⟩,⟨pred⟩,pred_values⟩
    simp [decode,selected,Original.decode]
  · rintro ⟨c,selected,admitted,⟨eqv,indices,values⟩,⟨pred⟩,pred_values⟩
    obtain ⟨raw,hraw,hc⟩ := Option.map_eq_some_iff.mp selected
    subst c
    have indices' : ∀ l, D.index f raw l = some (eqv l) := by
      simpa only [decode,Original.decode,Original.encode] using indices
    obtain ⟨indexed⟩ := (direct_index_exact (D.index f raw)
      (fun l e => ((d.map ArityEdge.args).target l.val).val = C.arrow ((Original.decode raw).argument e))).mpr ⟨eqv,indices',values⟩
    exact ⟨⟨raw,hraw,(Original.incidence_exact _).mpr admitted,indexed,pred,pred_values⟩⟩

-- [proof->req~formalcd-formula-identity~1]
theorem represented_formula {d : arityShape ⥤q semanticGraph.{z,w} U}
    {C : ArityContext σ G U} {D : Code (σ := σ) (G := G) d} {f : objects d .formula}
    (h : At C D f) : ∃ φ : Formula σ G,
      (decode D).candidate f = some (Metamodel.Candidate.ofFormula φ) :=
  Metamodel.represented_formula ((validAt_exact C D f).mp ⟨h⟩)

end Descriptor

/-- Live witnesses for the six semantic obligations on the same complete
interpreted diagram and its fixed optional descriptor. -/
-- [impl->req~formalcd-metamodel-disciplines~1]
structure Meaning {σ : Signature.{s,av,ae}} {G : Quiv.{v,e}} {U : Type z}
    (C : ArityContext σ G U) (d : arityShape ⥤q semanticGraph.{z,w} U)
    (D : Descriptor.Code (σ := σ) (G := G) d) where
  classes : objects d .class = Set.range C.vertex
  maps : objects d .map = Set.range C.arrow
  symbols : objects d .signature = Set.range C.symbol
  sources : ∀ e (l : (d.map ArityEdge.so).Link),
    ((d.map ArityEdge.so).source l).val = C.arrow e →
    ((d.map ArityEdge.so).target l).val = C.vertex e.1
  targets : ∀ e (l : (d.map ArityEdge.ta).Link),
    ((d.map ArityEdge.ta).source l).val = C.arrow e →
    ((d.map ArityEdge.ta).target l).val = C.vertex e.2.1
  formulas : ∀ f, Descriptor.At C D f

-- [proof->req~formalcd-metamodel-disciplines~1]
theorem meaning_exact {σ : Signature.{s,av,ae}} {G : Quiv.{v,e}} {U : Type z}
    (C : ArityContext σ G U) (d : arityShape ⥤q semanticGraph.{z,w} U)
    (D : Descriptor.Code (σ := σ) (G := G) d) :
    Nonempty (Meaning C d D) ↔ ArityDiscipline C d (Descriptor.decode D) := by
  constructor
  · rintro ⟨h⟩
    exact ⟨h.classes,h.maps,h.symbols,h.sources,h.targets,
      fun f => (Descriptor.validAt_exact C D f).mp ⟨h.formulas f⟩⟩
  · intro h
    exact ⟨⟨h.classes,h.maps,h.symbols,h.sources,h.targets,
      fun f => Classical.choice ((Descriptor.validAt_exact C D f).mpr (h.formulas f))⟩⟩

/-- Every ordinary descriptor is representable; neither admission nor indexing
validity was required to encode it. -/
-- [proof->req~formalcd-metamodel-disciplines~1]
theorem ordinary_meaning_exact {σ : Signature.{s,av,ae}} {G : Quiv.{v,e}} {U : Type z}
    (C : ArityContext σ G U) (d : arityShape ⥤q semanticGraph.{z,w} U)
    (D : ArityDescriptor (σ := σ) (G := G) d) :
    Nonempty (Meaning C d (Descriptor.encode D)) ↔ ArityDiscipline C d D := by
  rw [meaning_exact,Descriptor.decode_encode]

/-- Actual primitive meaning at the full decoded packet, with the context's
selected descriptor fixed. This makes no claim that arbitrary descriptor
selectors are invariant under changing a diagram by span isomorphism. -/
-- [proof->req~formalcd-metamodel-disciplines~1]
theorem packet_meaning_exact {σ : Signature.{s,av,ae}} {G : Quiv.{v,e}} {U : Type z}
    (C : ArityContext σ G U) (p : Packet.{z,w} U) (admitted : p.Admitted)
    (D : Descriptor.Code (σ := σ) (G := G) (p.decode admitted)) :
    Nonempty (Meaning C (p.decode admitted) D) ↔
      ArityDiscipline C (p.decode admitted) (Descriptor.decode D) := meaning_exact C _ D

-- [proof->req~formalcd-metamodel-disciplines~1]
theorem zero_arrow_not_total {σ : Signature.{s,av,ae}} {G : Quiv.{v,e}} {U : Type z}
    {d : arityShape ⥤q semanticGraph.{z,w} U} {C : ArityContext σ G U}
    {D : Descriptor.Code (σ := σ) (G := G) d} {f : objects d .formula}
    (h : Descriptor.At C D f) [IsEmpty (ArrowData (σ.arity h.candidate.symbol))] :
    ¬ Total (d.map ArityEdge.args) := by
  obtain ⟨eqv,_,_⟩ := (direct_index_exact _ _).mp ⟨h.indexed⟩
  intro total
  obtain ⟨l,hl⟩ := total f
  exact isEmptyElim (eqv ⟨l,hl⟩)

/-- Explicit presentation correspondence. Vertex extents are literally equal;
arrows carry bijections of original link identities and both ambient endpoints.
This does not identify arbitrary descriptor selectors on isomorphic diagrams. -/
-- [impl->req~formalcd-metamodel-disciplines~1]
structure Correspondence {U : Type z}
    (d : arityShape ⥤q semanticGraph.{z,w} U)
    (d' : arityShape ⥤q semanticGraph.{z,w'} U) where
  vertices : ∀ n, objects d n = objects d' n
  arrows : ∀ {a b} (e : a ⟶ b),
    Span.Iso (BendAmbientGraph.Arrow.ambient (d.map e))
      (BendAmbientGraph.Arrow.ambient (d'.map e))

namespace Correspondence
variable {U : Type z} {d : arityShape ⥤q semanticGraph.{z,w} U}
  {d' : arityShape ⥤q semanticGraph.{z,w'} U}

def object (C : Correspondence d d') (n : ArityNode) : objects d n ≃ objects d' n where
  toFun x := ⟨x.val,C.vertices n ▸ x.property⟩
  invFun x := ⟨x.val,(C.vertices n).symm ▸ x.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

def symm (C : Correspondence d d') : Correspondence d' d where
  vertices n := (C.vertices n).symm
  arrows e := (C.arrows e).symm

/-- Actual source fibers are transported by original link identity. -/
def fiber (C : Correspondence d d') {a b} (e : a ⟶ b)
    (x : objects d a) (y : objects d' a) (same : x.val = y.val) :
    (d.map e).toFamily.Index x ≃ (d'.map e).toFamily.Index y where
  toFun l := ⟨(C.arrows e).equiv l.val,
    Subtype.ext (((C.arrows e).source_eq l.val).trans ((congrArg Subtype.val l.property).trans same))⟩
  invFun l := ⟨(C.arrows e).equiv.symm l.val,
    Subtype.ext (((C.arrows e).symm.source_eq l.val).trans ((congrArg Subtype.val l.property).trans same.symm))⟩
  left_inv l := Subtype.ext ((C.arrows e).equiv.symm_apply_apply l.val)
  right_inv l := Subtype.ext ((C.arrows e).equiv.apply_symm_apply l.val)

theorem fiber_target (C : Correspondence d d') {a b} (e : a ⟶ b)
    (x : objects d a) (y : objects d' a) (same : x.val = y.val)
    (l : (d.map e).toFamily.Index x) :
    ((d'.map e).target ((C.fiber e x y same) l).val).val = ((d.map e).target l.val).val :=
  (C.arrows e).target_eq l.val

theorem fiber_target_back (C : Correspondence d d') {a b} (e : a ⟶ b)
    (x : objects d a) (y : objects d' a) (same : x.val = y.val)
    (l : (d'.map e).toFamily.Index y) :
    ((d.map e).target ((C.fiber e x y same).symm l).val).val = ((d'.map e).target l.val).val :=
  (C.arrows e).symm.target_eq l.val

/-- Transport exactly the selected original descriptor; no new candidate is
chosen, and only occurrence identities are reindexed. -/
def descriptor {σ : Signature.{s,av,ae}} {G : Quiv.{v,e}}
    (C : Correspondence d d') (D : ArityDescriptor (σ := σ) (G := G) d) :
    ArityDescriptor (σ := σ) (G := G) d' where
  candidate f := D.candidate ((C.object .formula).symm f)
  index f c l := D.index ((C.object .formula).symm f) c
    ((C.fiber ArityEdge.args ((C.object .formula).symm f) f rfl).symm l)

-- [proof->req~formalcd-formula-identity~1]
theorem selected_candidate {σ : Signature.{s,av,ae}} {G : Quiv.{v,e}}
    (C : Correspondence d d') (D : ArityDescriptor (σ := σ) (G := G) d)
    (f : objects d' .formula) :
    (C.descriptor D).candidate f = D.candidate ((C.object .formula).symm f) := rfl

theorem selected_index {σ : Signature.{s,av,ae}} {G : Quiv.{v,e}}
    (C : Correspondence d d') (D : ArityDescriptor (σ := σ) (G := G) d)
    (f : objects d' .formula) (c : Metamodel.Candidate σ G)
    (l : (d'.map ArityEdge.args).toFamily.Index f) :
    (C.descriptor D).index f c l = D.index ((C.object .formula).symm f) c
      ((C.fiber ArityEdge.args ((C.object .formula).symm f) f rfl).symm l) := rfl

-- [proof->req~formalcd-metamodel-disciplines~1]
theorem validAt_exact {σ : Signature.{s,av,ae}} {G : Quiv.{v,e}}
    (C : Correspondence d d') (context : ArityContext σ G U)
    (D : ArityDescriptor (σ := σ) (G := G) d) (f : objects d' .formula) :
    (C.descriptor D).ValidAt context f ↔ D.ValidAt context ((C.object .formula).symm f) := by
  let af := C.fiber ArityEdge.args ((C.object .formula).symm f) f rfl
  let pf := C.fiber ArityEdge.pred ((C.object .formula).symm f) f rfl
  constructor
  · rintro ⟨c,hc,hv,⟨eqv,hi,ha⟩,⟨pred⟩,hp⟩
    refine ⟨c,hc,hv,⟨af.trans eqv,?_,?_⟩,⟨pf.symm pred⟩,?_⟩
    · intro l
      have h := hi (af l)
      change D.index ((C.object .formula).symm f) c (af.symm (af l)) = some (eqv (af l)) at h
      rw [af.symm_apply_apply] at h
      exact h
    · intro l
      exact (C.fiber_target ArityEdge.args _ _ rfl l).symm.trans (ha (af l))
    · intro l
      exact (C.fiber_target ArityEdge.pred _ _ rfl l).symm.trans (hp (pf l))
  · rintro ⟨c,hc,hv,⟨eqv,hi,ha⟩,⟨pred⟩,hp⟩
    refine ⟨c,hc,hv,⟨af.symm.trans eqv,?_,?_⟩,⟨pf pred⟩,?_⟩
    · intro l
      exact hi (af.symm l)
    · intro l
      exact (C.fiber_target_back ArityEdge.args _ _ rfl l).symm.trans (ha (af.symm l))
    · intro l
      exact (C.fiber_target_back ArityEdge.pred _ _ rfl l).symm.trans (hp (pf.symm l))

-- [proof->req~formalcd-metamodel-disciplines~1]
theorem discipline_exact {σ : Signature.{s,av,ae}} {G : Quiv.{v,e}}
    (C : Correspondence d d') (context : ArityContext σ G U)
    (D : ArityDescriptor (σ := σ) (G := G) d) :
    ArityDiscipline context d' (C.descriptor D) ↔ ArityDiscipline context d D := by
  constructor
  · intro h
    refine ⟨(C.vertices .class).trans h.classes,(C.vertices .map).trans h.maps,
      (C.vertices .signature).trans h.symbols,?_,?_,?_⟩
    · intro e l source
      exact (C.arrows ArityEdge.so).target_eq l |>.symm.trans
        (h.sources e ((C.arrows ArityEdge.so).equiv l)
          (((C.arrows ArityEdge.so).source_eq l).trans source))
    · intro e l source
      exact (C.arrows ArityEdge.ta).target_eq l |>.symm.trans
        (h.targets e ((C.arrows ArityEdge.ta).equiv l)
          (((C.arrows ArityEdge.ta).source_eq l).trans source))
    · intro f
      have hf := (C.validAt_exact context D (C.object .formula f)).mp (h.formulas (C.object .formula f))
      simpa only [(C.object .formula).symm_apply_apply] using hf
  · intro h
    refine ⟨(C.vertices .class).symm.trans h.classes,(C.vertices .map).symm.trans h.maps,
      (C.vertices .signature).symm.trans h.symbols,?_,?_,?_⟩
    · intro e l source
      exact (C.arrows ArityEdge.so).symm.target_eq l |>.symm.trans
        (h.sources e ((C.arrows ArityEdge.so).equiv.symm l)
          (((C.arrows ArityEdge.so).symm.source_eq l).trans source))
    · intro e l source
      exact (C.arrows ArityEdge.ta).symm.target_eq l |>.symm.trans
        (h.targets e ((C.arrows ArityEdge.ta).equiv.symm l)
          (((C.arrows ArityEdge.ta).symm.source_eq l).trans source))
    · intro f
      exact (C.validAt_exact context D f).mpr (h.formulas ((C.object .formula).symm f))

/-- A native descriptor can represent exactly the descriptor selected on the
original diagram, even when an arbitrary selector is not isomorphism invariant. -/
-- [proof->req~formalcd-metamodel-disciplines~1]
theorem meaning_transported_exact {σ : Signature.{s,av,ae}} {G : Quiv.{v,e}}
    (C : Correspondence d d') (context : ArityContext σ G U)
    (D : ArityDescriptor (σ := σ) (G := G) d) :
    Nonempty (Meaning context d' (Descriptor.encode (C.descriptor D))) ↔
      ArityDiscipline context d D :=
  (ordinary_meaning_exact context d' (C.descriptor D)).trans (C.discipline_exact context D)

end Correspondence

namespace Packet
variable {U : Type z}

/-- Every ordinary full arity diagram has a packet with original links as keys.
No discipline validity is assumed by this representation. -/
def ofDiagram (d : arityShape ⥤q semanticGraph.{z,w} U) : Packet.{z,w} U where
  formulas := BendAmbientGraph.Vertex.ofSubset (d.obj .formula)
  symbols := BendAmbientGraph.Vertex.ofSubset (d.obj .signature)
  maps := BendAmbientGraph.Vertex.ofSubset (d.obj .map)
  classes := BendAmbientGraph.Vertex.ofSubset (d.obj .class)
  so := ⟨BendAmbientGraph.Arrow.ofSpan (d.map ArityEdge.so),rfl,rfl⟩
  ta := ⟨BendAmbientGraph.Arrow.ofSpan (d.map ArityEdge.ta),rfl,rfl⟩
  args := ⟨BendAmbientGraph.Arrow.ofSpan (d.map ArityEdge.args),rfl,rfl⟩
  pred := ⟨BendAmbientGraph.Arrow.ofSpan (d.map ArityEdge.pred),rfl,rfl⟩

theorem ofDiagram_admitted (d : arityShape ⥤q semanticGraph.{z,w} U) : (ofDiagram d).Admitted where
  vertices n := by cases n <;> exact BendAmbientGraph.Vertex.ofSubset_valid _
  arrows e := by cases e <;> exact BendAmbientGraph.Arrow.ofSpan_valid _

-- [proof->req~formalcd-metamodel-disciplines~1]
noncomputable def originalCorrespondence (d : arityShape ⥤q semanticGraph.{z,w} U) :
    Correspondence d ((ofDiagram d).decode (ofDiagram_admitted d)) where
  vertices n := by
    cases n <;> exact (BendAmbientGraph.Vertex.ofSubset_extent _).symm
  arrows e := by
    cases e <;> exact (BendAmbientGraph.Arrow.ofSpanIso _).symm

-- [proof->req~formalcd-metamodel-disciplines~1]
theorem original_context_exact {σ : Signature.{s,av,ae}} {G : Quiv.{v,e}}
    (context : ArityContext σ G U) (d : arityShape ⥤q semanticGraph.{z,w} U)
    (D : ArityDescriptor (σ := σ) (G := G) d) :
    Nonempty (Meaning context ((ofDiagram d).decode (ofDiagram_admitted d))
      (Descriptor.encode ((originalCorrespondence d).descriptor D))) ↔
      ArityDiscipline context d D :=
  (originalCorrespondence d).meaning_transported_exact context D

end Packet

end FormalCD.BendArityDiscipline
