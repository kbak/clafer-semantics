module

public import Clafer.Compile.GroupSemantics
public import Clafer.BendStructuralSemantics
public import DPGraph.BendMultiplicityBounds

/-!
# Group compilation, exact gluing, and group semantics correspondence

SoSyM §4.2.1, §6.2.2, §6.2.5, B.4 Definitions 8–10, Appendix 3, and the accepted
D6 group-inheritance rule (`docs/group-compilation.md`), mirroring
`bend/Clafer/compile_groups/{Support,Groups,Semantics}.bend`.

Proves mathematical correspondence between the Bend 2 formulations:
- unindexed-style reflexive super chains (`Support.SuperChain`, `Support.Ancestor`),
- concrete-context child inventories and arity bindings (`Support.Child`, `Support.child_to`/`of`),
- ambient-identity child-object union and bounds (`Support.ChildObjectsFiber`, `Support.ChildObjects`, `Support.Holds`),
- context membership, ambient diagram union, raw/extensional group meaning and batched-head-equality certificates (`Support.ContextMember`, `Support.ObjectsFiber`, `Support.Objects`, `Support.raw_meaning`, `Support.meaning`, `Semantics.Certificate`),
- augmented `Compile`, complete formula bank (without asserting Figure 23 total args on zero-arrow groups), injective referent gluing, complete effective defaults, exact glued declaration union, and glued model reflection (`Groups.complete_bank`, `Groups.CompleteDecomposition`, `Groups.glued_groups`, `Groups.glued_declarations_to`/`of`, `Groups.complete_defaults`, `Groups.glued_model_to`/`of`),
- batched child-typed satisfaction bridges, finite cardinality reduction, direct-only and empty-inventory specializations, and descended group models (`Semantics.BatchChildTyped`, `Semantics.raw_satisfies_to`/`of`, `Semantics.cert_satisfies_to`/`of`, `Semantics.finite_bounds_to`/`of`, `Semantics.direct_child_to`/`of`, `Semantics.empty_holds_to`/`of`, `Semantics.descend_groups`, `Semantics.descended_model_to`/`of`),

and the canonical Lean definitions in `Clafer.Semantics.Groups` and
`Clafer.Compile.{GroupSupport,Groups,GroupSemantics}`.
-/

@[expose] public noncomputable section

namespace Clafer.BendCompileGroups
open CategoryTheory DPGraph DPGraph.Predicates
open DPGraph.BendMorphism DPGraph.BendPredicateSignature DPGraph.BendMultiplicityBounds
open FormalCD FormalCD.BendName FormalCD.BendVocabulary
open Clafer.MCS Clafer.Semantics
open Clafer.BendShapeRoles Clafer.BendMCSFamilies Clafer.BendMCSLabels Clafer.BendMCSFormulas
open Clafer.BendCompileStructure Clafer.BendStructuralSemantics

/-! ## Section 1: Reflexive Super Ancestry (`Support.SuperChain`, `Support.Ancestor`) -/

/-- Super-hierarchy chain mirroring `Support.SuperChain` with left-to-right tail extension. -/
inductive SuperChain {C : Type} (f : MCS.Family C) (s : C) : C → Type where
  | chainEnd : SuperChain f s s
  | chainTail {b : C} (prev : SuperChain f s b) (nextNode : C)
      (edge : f.super b = some nextNode) : SuperChain f s nextNode

namespace SuperChain

def chainStart {C : Type} {f : MCS.Family C} {s e : C} (_ : SuperChain f s e) : C := s

def chainEndNode {C : Type} {f : MCS.Family C} {s e : C} (_ : SuperChain f s e) : C := e

/-- Structural append on the right chain, mirroring `Support.chain_append`. -/
def append {C : Type} {f : MCS.Family C} {a b c : C}
    (c₁ : SuperChain f a b) (c₂ : SuperChain f b c) : SuperChain f a c :=
  @SuperChain.rec C f b (fun x _ => SuperChain f a x) c₁
    (fun _ nxt edge ih => .chainTail ih nxt edge) c c₂

theorem toAncestor {C : Type} {f : MCS.Family C} {p s : C} :
    SuperChain f p s → Clafer.Semantics.Groups.Ancestor f p s
  | .chainEnd => .refl
  | .chainTail prev _ edge => (toAncestor prev).tail edge

theorem nonempty_iff {C : Type} (f : MCS.Family C) (p s : C) :
    Nonempty (SuperChain f p s) ↔ Clafer.Semantics.Groups.Ancestor f p s := by
  constructor
  · rintro ⟨ch⟩
    exact ch.toAncestor
  · intro h
    induction h with
    | refl => exact ⟨.chainEnd⟩
    | tail _ edge ih =>
      obtain ⟨ch⟩ := ih
      exact ⟨.chainTail ch _ edge⟩

end SuperChain

/-- Reflexive-transitive super-ancestry witness mirroring `Support.Ancestor`. -/
structure BendAncestor {C : Type} (f : MCS.Family C) (p s : C) : Type where
  startNode : C
  endNode : C
  chain : SuperChain f startNode endNode
  start_eq : startNode = p
  end_eq : endNode = s

namespace BendAncestor

def refl {C : Type} (f : MCS.Family C) (p : C) : BendAncestor f p p :=
  ⟨p, p, .chainEnd, rfl, rfl⟩

def tail {C : Type} {f : MCS.Family C} {p b s : C}
    (prev : BendAncestor f p b) (edge : f.super b = some s) : BendAncestor f p s :=
  ⟨prev.startNode, s, .chainTail prev.chain s (prev.end_eq.symm ▸ edge), prev.start_eq, rfl⟩

def single {C : Type} {f : MCS.Family C} {p s : C}
    (edge : f.super p = some s) : BendAncestor f p s :=
  (refl f p).tail edge

def trans {C : Type} {f : MCS.Family C} {a b c : C}
    (p₁ : BendAncestor f a b) (p₂ : BendAncestor f b c) : BendAncestor f a c :=
  have hjoin : p₁.endNode = p₂.startNode := p₁.end_eq.trans p₂.start_eq.symm
  ⟨p₁.startNode, p₂.endNode, p₁.chain.append (hjoin ▸ p₂.chain), p₁.start_eq, p₂.end_eq⟩

theorem toAncestor {C : Type} {f : MCS.Family C} {p s : C}
    (h : BendAncestor f p s) : Clafer.Semantics.Groups.Ancestor f p s := by
  rcases h with ⟨_, _, ch, rfl, rfl⟩
  exact ch.toAncestor

-- [proof->req~clafer-compile-groups~1]
theorem nonempty_iff {C : Type} (f : MCS.Family C) (p s : C) :
    Nonempty (BendAncestor f p s) ↔ Clafer.Semantics.Groups.Ancestor f p s := by
  constructor
  · rintro ⟨h⟩
    exact h.toAncestor
  · intro h
    obtain ⟨ch⟩ := (SuperChain.nonempty_iff f p s).mpr h
    exact ⟨⟨p, s, ch, rfl, rfl⟩⟩

end BendAncestor

theorem ancestor_reindex {C₁ C₂ : Type} (e : C₁ ≃ C₂) (f : MCS.Family C₁) (p s : C₁) :
    Clafer.Semantics.Groups.Ancestor (reindexFamily e f) (e p) (e s) ↔
      Clafer.Semantics.Groups.Ancestor f p s := by
  have hstep : ∀ a b : C₁, (reindexFamily e f).super (e a) = some (e b) ↔ f.super a = some b := by
    intro a b
    change (f.super (e.symm (e a))).map e = some (e b) ↔ f.super a = some b
    rw [e.symm_apply_apply]
    constructor
    · intro h
      rcases Option.map_eq_some_iff.mp h with ⟨q, hq, heq⟩
      cases e.injective heq
      exact hq
    · intro h
      simp [h]
  constructor
  · intro h
    have hgen : ∀ x y : C₂,
        Clafer.Semantics.Groups.Ancestor (reindexFamily e f) x y →
        Clafer.Semantics.Groups.Ancestor f (e.symm x) (e.symm y) := by
      intro x y hxy
      induction hxy with
      | refl => exact .refl
      | @tail b c _ hbc ih =>
        have hstep' : f.super (e.symm b) = some (e.symm c) := by
          rw [← hstep]
          simpa only [Equiv.apply_symm_apply] using hbc
        exact ih.tail hstep'
    simpa only [Equiv.symm_apply_apply] using hgen (e p) (e s) h
  · intro h
    induction h with
    | refl => exact .refl
    | tail _ hbc ih => exact ih.tail ((hstep _ _).mpr hbc)

/-! ## Section 2: Group Children, Arity & Full Binding (`Support.Child`, `Support.child_to`/`of`) -/

/-- Selected ancestor node mirroring `Support.Ancestors`. -/
structure BendAncestors {C : Type} (f : MCS.Family C) (p : C) : Type where
  val : C
  anc : BendAncestor f p val

-- [impl->req~clafer-compile-groups~1]
/-- Each inventory entry is a declaration head, never its reference target (`Support.Child`). -/
structure BendChild {C : Type} (f : MCS.Family C) (p : C) : Type where
  anc : BendAncestors f p
  decl : C
  parent_eq : f.parent decl = some anc.val

namespace BendChild

def toChild {C : Type} {f : MCS.Family C} {p : C} (k : BendChild f p) :
    Clafer.Compile.Groups.Child f p :=
  ⟨⟨k.anc.val, k.anc.anc.toAncestor⟩, ⟨k.decl, k.parent_eq⟩⟩

@[simp] theorem toChild_decl {C : Type} {f : MCS.Family C} {p : C} (k : BendChild f p) :
    k.toChild.2.val = k.decl := rfl

@[simp] theorem toChild_anc {C : Type} {f : MCS.Family C} {p : C} (k : BendChild f p) :
    k.toChild.1.val = k.anc.val := rfl

theorem exists_preimage {C : Type} {f : MCS.Family C} {p : C}
    (k : Clafer.Compile.Groups.Child f p) :
    ∃ b : BendChild f p, b.toChild = k := by
  obtain ⟨ha⟩ := (BendAncestor.nonempty_iff f p k.1.val).mpr k.1.property
  exact ⟨⟨⟨k.1.val, ha⟩, k.2.val, k.2.property⟩, rfl⟩

theorem isEmpty_iff {C : Type} (f : MCS.Family C) (p : C) :
    IsEmpty (BendChild f p) ↔ IsEmpty (Clafer.Compile.Groups.Child f p) := by
  constructor
  · intro h
    refine ⟨fun k => ?_⟩
    obtain ⟨b, _⟩ := exists_preimage k
    exact h.false b
  · intro h
    exact ⟨fun b => h.false b.toChild⟩

end BendChild

/-- Constructive forward witness mirroring `Support.child_to`. -/
def child_to {C : Type} {f : MCS.Family C} {p c : C}
    (ex : Σ k : BendChild f p, PLift (k.decl = c)) :
    Σ s : C, BendAncestor f p s × PLift (f.parent c = some s) := by
  rcases ex with ⟨k, ⟨rfl⟩⟩
  exact ⟨k.anc.val, k.anc.anc, ⟨k.parent_eq⟩⟩

/-- Constructive backward witness mirroring `Support.child_of`. -/
def child_of {C : Type} {f : MCS.Family C} {p c : C}
    (ex : Σ s : C, BendAncestor f p s × PLift (f.parent c = some s)) :
    Σ k : BendChild f p, PLift (k.decl = c) :=
  ⟨⟨⟨ex.1, ex.2.1⟩, c, ex.2.2.down⟩, ⟨rfl⟩⟩

-- [proof->req~clafer-compile-groups~1]
theorem bendChild_exists_iff {C : Type} (f : MCS.Family C) (p c : C) :
    (∃ k : BendChild f p, k.decl = c) ↔ (∃ k : Clafer.Compile.Groups.Child f p, k.2.val = c) := by
  constructor
  · rintro ⟨k, rfl⟩
    exact ⟨k.toChild, rfl⟩
  · rintro ⟨k, rfl⟩
    obtain ⟨b, hb⟩ := BendChild.exists_preimage k
    exact ⟨b, congrArg (fun x => x.2.val) hb⟩

-- [proof->req~clafer-compile-groups~1]
theorem child_to_of_iff {C : Type} (f : MCS.Family C) (p c : C) :
    (∃ k : BendChild f p, k.decl = c) ↔
      ∃ s, Clafer.Semantics.Groups.Ancestor f p s ∧ f.parent c = some s := by
  constructor
  · rintro ⟨k, hk⟩
    have res := child_to ⟨k, ⟨hk⟩⟩
    exact ⟨res.1, res.2.1.toAncestor, res.2.2.down⟩
  · rintro ⟨s, hs, hc⟩
    obtain ⟨ha⟩ := (BendAncestor.nonempty_iff f p s).mpr hs
    have res := child_of ⟨s, ha, ⟨hc⟩⟩
    exact ⟨res.1, res.2.down⟩

/-- Arity vertex set mirroring `Support.Vertex`. -/
abbrev BendVertex {C : Type} (f : MCS.Family C) (p : C) : Type :=
  BendAncestors f p ⊕ BendChild f p

/-- Arity edge set mirroring `Support.Edge`. -/
inductive BendEdge {C : Type} (f : MCS.Family C) (p : C) : Type where
  | head (child : BendChild f p)
  | inclusion (sub sup : BendAncestors f p) (super_eq : f.super sub.val = some sup.val)

def bendEdgeSource {C : Type} (f : MCS.Family C) (p : C) : BendEdge f p → BendVertex f p
  | .head c => .inl c.anc
  | .inclusion s _ _ => .inl s

def bendEdgeTarget {C : Type} (f : MCS.Family C) (p : C) : BendEdge f p → BendVertex f p
  | .head c => .inr c
  | .inclusion _ t _ => .inl t

def bendArityGraph {C : Type} (f : MCS.Family C) (p : C) : DPGraph.BendMorphism.Graph where
  Vertex := BendVertex f p
  Edge := BendEdge f p
  source := bendEdgeSource f p
  target := bendEdgeTarget f p

def bendContext {C : Type} (f : MCS.Family C) (p : C) : BendVertex f p :=
  .inl ⟨p, BendAncestor.refl f p⟩

def bendVertexTo {C : Type} (f : MCS.Family C) (p : C) :
    BendVertex f p → Clafer.Compile.Groups.Vertex f p
  | .inl s => .inl ⟨s.val, s.anc.toAncestor⟩
  | .inr c => .inr c.toChild

def bendBoundVertex {C : Type} (f : MCS.Family C) (p : C) : BendVertex f p → C
  | .inl s => s.val
  | .inr c => c.decl

@[simp] theorem bendBinding_context {C : Type} (f : MCS.Family C) (p : C) :
    bendBoundVertex f p (bendContext f p) = p := rfl

theorem bendBoundVertex_eq {C : Type} (f : MCS.Family C) (p : C) (v : BendVertex f p) :
    bendBoundVertex f p v = Clafer.Compile.Groups.boundVertex f (bendVertexTo f p v) := by
  cases v <;> rfl

/-! ## Section 3: Independent Effective Group Meaning (`Support.ChildObjectsFiber`, `Support.ChildObjects`, `Support.Holds`) -/

/-- Unit-endpoint span used by Bend's `Embedding.point` key-head bounds. -/
def pointSpan (H : Type) : Span Unit Unit :=
  ⟨H, fun _ => (), fun _ => ()⟩

def pointPresentation {H I : Type} (key : H → I) :
    DPGraph.BendSupport.Presentation (pointSpan H) I where
  key := key
  source_respects _ _ _ := rfl
  target_respects _ _ _ := rfl

-- [impl->req~clafer-compile-groups~1]
/-- Containment fiber witness mirroring `Support.ChildObjectsFiber`.
Multiple paths to the same ambient child object share their `obj : U` key and count once;
distinct bag-reference heads with equal target have distinct `obj : U` keys and count separately. -/
structure ChildObjectsFiber {C U : Type} (f : MCS.Family C)
    (s : Configuration C U) (p : C) (x : U) : Type where
  ancDecl : C
  ancPath : BendAncestor f p ancDecl
  childDecl : C
  parent_eq : f.parent childDecl = some ancDecl
  obj : U
  mem : s.contains childDecl x obj

/-- Ambient child-object membership mirroring `Support.ChildObjects`. -/
def BendChildObjects {C U : Type} (f : MCS.Family C)
    (s : Configuration C U) (p : C) (x y : U) : Prop :=
  ∃ w : ChildObjectsFiber f s p x, w.obj = y

-- [proof->req~clafer-compile-groups~1]
theorem bendChildObjects_iff {C U : Type} (f : MCS.Family C)
    (s : Configuration C U) (p : C) (x y : U) :
    BendChildObjects f s p x y ↔ Clafer.Semantics.Groups.ChildObjects f s p x y := by
  constructor
  · rintro ⟨w, rfl⟩
    exact ⟨w.ancDecl, w.ancPath.toAncestor, w.childDecl, w.parent_eq, w.mem⟩
  · rintro ⟨a, ha, c, hc, hmem⟩
    obtain ⟨pa⟩ := (BendAncestor.nonempty_iff f p a).mpr ha
    exact ⟨⟨a, pa, c, hc, y, hmem⟩, rfl⟩

def childObjectsHeadEquiv {C U : Type} (f : MCS.Family C)
    (s : Configuration C U) (p : C) (x : U) :
    Head (ChildObjectsFiber.obj (f := f) (s := s) (p := p) (x := x)) ≃
      {y : U // Clafer.Semantics.Groups.ChildObjects f s p x y} where
  toFun u := ⟨u.val, (bendChildObjects_iff f s p x u.val).mp u.property⟩
  invFun u := ⟨u.val, (bendChildObjects_iff f s p x u.val).mpr u.property⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := Subtype.ext rfl

-- [impl->req~clafer-compile-groups~1]
/-- Independent effective group satisfaction mirroring `Support.Holds` via key-head `Bounds`. -/
def BendHolds {C U : Type} (f : MCS.Family C) (s : Configuration C U) (p : C) : Prop :=
  ∀ x, x ∈ s.head p →
    Nonempty (Bounds (f.group p).effective.range
      (ChildObjectsFiber.obj (f := f) (s := s) (p := p) (x := x)))

-- [proof->req~clafer-compile-groups~1]
theorem bendHolds_iff {C U : Type} (f : MCS.Family C) (s : Configuration C U) (p : C) :
    BendHolds f s p ↔ Clafer.Semantics.Groups.Holds f s p := by
  unfold BendHolds Clafer.Semantics.Groups.Holds
  constructor
  · intro h x
    have hb := (bounds_exact _ _).mp (h x.val x.property)
    exact (inRange_iff _ (childObjectsHeadEquiv f s p x.val)).mp hb
  · intro h x hx
    apply (bounds_exact _ _).mpr
    exact (inRange_iff _ (childObjectsHeadEquiv f s p x)).mpr (h ⟨x, hx⟩)

/-! ## Section 4: Context Membership, Ambient Union, Raw/Extensional Meaning & Certificate -/

/-- Context-vertex membership witness mirroring `Support.ContextMember`. -/
def contextSet {C U : Type} (f : MCS.Family C) {p : C}
    (d : Clafer.Compile.Groups.arity f p ⥤q semanticGraph U) : Set U :=
  d.obj (Clafer.Compile.Groups.context f p)

-- [impl->req~clafer-compile-groups~1]
structure ContextMember {C U : Type} (f : MCS.Family C) {p : C}
    (d : Clafer.Compile.Groups.arity f p ⥤q semanticGraph U) (x : U) : Type where
  vtx : Set U
  vtx_eq : contextSet f d = vtx
  mem : x ∈ vtx

theorem contextMember_nonempty_iff {C U : Type} (f : MCS.Family C) {p : C}
    (d : Clafer.Compile.Groups.arity f p ⥤q semanticGraph U) (x : U) :
    Nonempty (ContextMember f d x) ↔ x ∈ contextSet f d := by
  constructor
  · rintro ⟨⟨vtx, hv, hm⟩⟩
    exact hv ▸ hm
  · intro hx
    exact ⟨⟨_, rfl, hx⟩⟩

-- [impl->req~clafer-compile-groups~1]
/-- Ambient diagram child-object witness mirroring `Support.ObjectsFiber`. -/
structure ObjectsFiber {C U : Type} (f : MCS.Family C) {p : C}
    (d : Clafer.Compile.Groups.arity f p ⥤q semanticGraph U) (x : U) : Type where
  child : BendChild f p
  obj : U
  link : (d.map (.head child.toChild)).Link
  source_eq : ((d.map (.head child.toChild)).source link).val = x
  target_eq : ((d.map (.head child.toChild)).target link).val = obj

/-- Ambient diagram union mirroring `Support.Objects`. -/
def BendObjects {C U : Type} (f : MCS.Family C) {p : C}
    (d : Clafer.Compile.Groups.arity f p ⥤q semanticGraph U) (x y : U) : Prop :=
  ∃ w : ObjectsFiber f d x, w.obj = y

-- [proof->req~clafer-compile-groups~1]
theorem bendObjects_iff {C U : Type} (f : MCS.Family C) {p : C}
    (d : Clafer.Compile.Groups.arity f p ⥤q semanticGraph U) (x y : U) :
    BendObjects f d x y ↔ Clafer.Compile.Groups.Objects f d x y := by
  constructor
  · rintro ⟨w, rfl⟩
    exact ⟨w.child.toChild, w.link, w.source_eq, w.target_eq⟩
  · rintro ⟨c, l, hs, ht⟩
    obtain ⟨b, hb⟩ := BendChild.exists_preimage c
    subst hb
    exact ⟨⟨b, y, l, hs, ht⟩, rfl⟩

def objectsHeadEquiv {C U : Type} (f : MCS.Family C) {p : C}
    (d : Clafer.Compile.Groups.arity f p ⥤q semanticGraph U) (x : U) :
    Head (ObjectsFiber.obj (f := f) (d := d) (x := x)) ≃
      {y : U // Clafer.Compile.Groups.Objects f d x y} where
  toFun u := ⟨u.val, (bendObjects_iff f d x u.val).mp u.property⟩
  invFun u := ⟨u.val, (bendObjects_iff f d x u.val).mpr u.property⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := Subtype.ext rfl

-- [impl->req~clafer-compile-groups~1]
/-- Raw group predicate meaning mirroring `Support.raw_meaning`. -/
def BendRawMeaning {C U : Type} (f : MCS.Family C) (p : Clafer.Compile.Groups.Id f)
    (d : Clafer.Compile.Groups.arity f p.val ⥤q semanticGraph U) : Prop :=
  ∀ x, ContextMember f d x →
    Nonempty (Bounds (f.group p.val).effective.range
      (ObjectsFiber.obj (f := f) (d := d) (x := x)))

-- [proof->req~clafer-compile-groups~1]
theorem bendRawMeaning_iff {C U : Type} (f : MCS.Family C) (p : Clafer.Compile.Groups.Id f)
    (d : Clafer.Compile.Groups.arity f p.val ⥤q semanticGraph U) :
    BendRawMeaning f p d ↔ Clafer.Compile.Groups.meaning f p d := by
  unfold BendRawMeaning Clafer.Compile.Groups.meaning
  constructor
  · intro h x
    have hb := (bounds_exact _ _).mp (h x.val ⟨_, rfl, x.property⟩)
    exact (inRange_iff _ (objectsHeadEquiv f d x.val)).mp hb
  · intro h x cm
    have hx : x ∈ contextSet f d :=
      (contextMember_nonempty_iff f d x).mp ⟨cm⟩
    apply (bounds_exact _ _).mpr
    exact (inRange_iff _ (objectsHeadEquiv f d x)).mpr (h ⟨x, hx⟩)

/-- Packed endpoint-and-span arrow record matching Bend's unindexed `Arrow.Code<U>`. -/
def arrowData {C U : Type} {f : MCS.Family C} {p : C}
    (d : Clafer.Compile.Groups.arity f p ⥤q semanticGraph U)
    {u v : Clafer.Compile.Groups.arity f p} (e : u ⟶ v) : Σ A B : Set U, Span A B :=
  ⟨d.obj u, d.obj v, d.map e⟩

def headArrowData {C U : Type} {f : MCS.Family C} {p : C}
    (d : Clafer.Compile.Groups.arity f p ⥤q semanticGraph U)
    (c : Clafer.Compile.Groups.Child f p) : Σ A B : Set U, Span A B :=
  arrowData d (.head c)

/-- Pointwise diagram equality mirroring `Graph.Same` on group arities. -/
def DiagramSame {C U : Type} {f : MCS.Family C} {p : C}
    (d₁ d₂ : Clafer.Compile.Groups.arity f p ⥤q semanticGraph U) : Prop :=
  (∀ v, d₁.obj v = d₂.obj v) ∧
  (∀ {u v} (e : u ⟶ v), arrowData d₁ e = arrowData d₂ e)

theorem diagramSame_iff_eq {C U : Type} {f : MCS.Family C} {p : C}
    (d₁ d₂ : Clafer.Compile.Groups.arity f p ⥤q semanticGraph U) :
    DiagramSame d₁ d₂ ↔ d₁ = d₂ := by
  constructor
  · rintro ⟨hobj, hmap⟩
    rcases d₁ with ⟨obj₁, map₁⟩
    rcases d₂ with ⟨obj₂, map₂⟩
    have heq_obj : obj₁ = obj₂ := funext hobj
    subst heq_obj
    congr 1
    funext u v e
    have he := hmap e
    dsimp [arrowData] at he
    exact eq_of_heq (Sigma.mk.inj (eq_of_heq (Sigma.mk.inj he).2)).2
  · rintro rfl
    exact ⟨fun _ => rfl, fun _ => rfl⟩

/-- Batched head-arrow equality protocol mirroring `Semantics.HeadSame`. -/
def HeadSame {C U : Type} {f : MCS.Family C} {p : C}
    (d₁ d₂ : Clafer.Compile.Groups.arity f p ⥤q semanticGraph U) : Prop :=
  d₁.obj (Clafer.Compile.Groups.context f p) = d₂.obj (Clafer.Compile.Groups.context f p) ∧
  ∀ (len : Nat) (cs : Table (BendChild f p) len) (i : Fin len),
    headArrowData d₁ (cs i).toChild = headArrowData d₂ (cs i).toChild

namespace HeadSame

theorem refl {C U : Type} {f : MCS.Family C} {p : C}
    (d : Clafer.Compile.Groups.arity f p ⥤q semanticGraph U) : HeadSame d d :=
  ⟨rfl, fun _ _ _ => rfl⟩

theorem symm {C U : Type} {f : MCS.Family C} {p : C}
    {d₁ d₂ : Clafer.Compile.Groups.arity f p ⥤q semanticGraph U}
    (h : HeadSame d₁ d₂) : HeadSame d₂ d₁ :=
  ⟨h.1.symm, fun len cs i => (h.2 len cs i).symm⟩

theorem trans {C U : Type} {f : MCS.Family C} {p : C}
    {d₁ d₂ d₃ : Clafer.Compile.Groups.arity f p ⥤q semanticGraph U}
    (h₁₂ : HeadSame d₁ d₂) (h₂₃ : HeadSame d₂ d₃) : HeadSame d₁ d₃ :=
  ⟨h₁₂.1.trans h₂₃.1, fun len cs i => (h₁₂.2 len cs i).trans (h₂₃.2 len cs i)⟩

theorem ofDiagramSame {C U : Type} {f : MCS.Family C} {p : C}
    {d₁ d₂ : Clafer.Compile.Groups.arity f p ⥤q semanticGraph U}
    (h : DiagramSame d₁ d₂) : HeadSame d₁ d₂ :=
  ⟨h.1 _, fun _ cs i => h.2 (.head (cs i).toChild)⟩

theorem atChild {C U : Type} {f : MCS.Family C} {p : C}
    {d₁ d₂ : Clafer.Compile.Groups.arity f p ⥤q semanticGraph U}
    (h : HeadSame d₁ d₂) (c : Clafer.Compile.Groups.Child f p) :
    headArrowData d₁ c = headArrowData d₂ c := by
  obtain ⟨b, hb⟩ := BendChild.exists_preimage c
  subst hb
  exact h.2 1 (fun _ => b) 0

end HeadSame

private def spanMem {U : Type} (s : Σ A B : Set U, Span A B) (x y : U) : Prop :=
  ∃ l : s.2.2.Link, (s.2.2.source l).val = x ∧ (s.2.2.target l).val = y

private theorem objects_eq_spanMem {C U : Type} (f : MCS.Family C) {p : C}
    (d : Clafer.Compile.Groups.arity f p ⥤q semanticGraph U) (x y : U) :
    Clafer.Compile.Groups.Objects f d x y ↔
      ∃ c : Clafer.Compile.Groups.Child f p, spanMem (headArrowData d c) x y :=
  Iff.rfl

theorem bendRawMeaning_transport {C U : Type} (f : MCS.Family C) (p : Clafer.Compile.Groups.Id f)
    {d₁ d₂ : Clafer.Compile.Groups.arity f p.val ⥤q semanticGraph U}
    (hs_ctx : HeadSame d₂ d₁) (hs_forth : HeadSame d₁ d₂) (_hs_back : HeadSame d₂ d₁)
    (raw : BendRawMeaning f p d₁) : BendRawMeaning f p d₂ := by
  rw [bendRawMeaning_iff] at raw ⊢
  intro x
  have hctx : contextSet f d₂ = contextSet f d₁ := hs_ctx.1
  have hx₁ : x.val ∈ contextSet f d₁ := hctx ▸ x.property
  have hobj : ∀ y : U, Clafer.Compile.Groups.Objects f d₁ x.val y ↔
      Clafer.Compile.Groups.Objects f d₂ x.val y := by
    intro y
    rw [objects_eq_spanMem, objects_eq_spanMem]
    exact exists_congr (fun c => by rw [hs_forth.atChild c])
  exact (inRange_iff _ (Equiv.subtypeEquivRight hobj)).mp (raw ⟨x.val, hx₁⟩)

-- [impl->req~clafer-compile-groups~1]
/-- Extensional witness closure mirroring `Support.meaning` (`Witness.Evidence`). -/
def BendMeaning {C U : Type} (f : MCS.Family C) (p : Clafer.Compile.Groups.Id f)
    (d : Clafer.Compile.Groups.arity f p.val ⥤q semanticGraph U) : Prop :=
  ∃ diagram, BendRawMeaning f p diagram ∧ DiagramSame diagram d

theorem bendMeaning_respects {C U : Type} (f : MCS.Family C) (p : Clafer.Compile.Groups.Id f)
    {d₁ d₂ : Clafer.Compile.Groups.arity f p.val ⥤q semanticGraph U}
    (same : DiagramSame d₁ d₂) (h : BendMeaning f p d₁) : BendMeaning f p d₂ := by
  obtain ⟨diag, hraw, hsd⟩ := h
  exact ⟨diag, hraw, (diagramSame_iff_eq _ _).mpr
    (((diagramSame_iff_eq _ _).mp hsd).trans ((diagramSame_iff_eq _ _).mp same))⟩

-- [proof->req~clafer-compile-groups~1]
theorem bendMeaning_iff {C U : Type} (f : MCS.Family C) (p : Clafer.Compile.Groups.Id f)
    (d : Clafer.Compile.Groups.arity f p.val ⥤q semanticGraph U) :
    BendMeaning f p d ↔ Clafer.Compile.Groups.meaning f p d := by
  constructor
  · rintro ⟨diag, hraw, hsame⟩
    have heq := (diagramSame_iff_eq _ _).mp hsame
    subst heq
    exact (bendRawMeaning_iff f p diag).mp hraw
  · intro hm
    exact ⟨d, (bendRawMeaning_iff f p d).mpr hm, (diagramSame_iff_eq _ _).mpr rfl⟩

-- [impl->req~clafer-compile-groups~1]
/-- Batch-capable head-equality resource certificate mirroring `Semantics.Certificate`. -/
structure BendCertificate {C U : Type} (f : MCS.Family C) (p : Clafer.Compile.Groups.Id f)
    (binding : Clafer.Compile.Groups.arity f p.val ⥤q semanticGraph U) where
  diagram : Clafer.Compile.Groups.arity f p.val ⥤q semanticGraph U
  primitive : BendRawMeaning f p diagram
  same : DiagramSame diagram binding
  head_ctx : HeadSame binding diagram
  head_forth : HeadSame diagram binding
  head_back : HeadSame binding diagram

namespace BendCertificate

def ofRaw {C U : Type} {f : MCS.Family C} {p : Clafer.Compile.Groups.Id f}
    {d : Clafer.Compile.Groups.arity f p.val ⥤q semanticGraph U}
    (raw : BendRawMeaning f p d) : BendCertificate f p d :=
  ⟨d, raw, (diagramSame_iff_eq _ _).mpr rfl, HeadSame.refl d, HeadSame.refl d, HeadSame.refl d⟩

theorem toMeaning {C U : Type} {f : MCS.Family C} {p : Clafer.Compile.Groups.Id f}
    {binding : Clafer.Compile.Groups.arity f p.val ⥤q semanticGraph U}
    (cert : BendCertificate f p binding) : BendMeaning f p binding :=
  ⟨cert.diagram, cert.primitive, cert.same⟩

theorem toRaw {C U : Type} {f : MCS.Family C} {p : Clafer.Compile.Groups.Id f}
    {binding : Clafer.Compile.Groups.arity f p.val ⥤q semanticGraph U}
    (cert : BendCertificate f p binding) : BendRawMeaning f p binding :=
  bendRawMeaning_transport f p cert.head_ctx cert.head_forth cert.head_back cert.primitive

def transport {C U : Type} {f : MCS.Family C} {p : Clafer.Compile.Groups.Id f}
    {b₁ b₂ : Clafer.Compile.Groups.arity f p.val ⥤q semanticGraph U}
    (same : DiagramSame b₁ b₂) (hs_ctx : HeadSame b₂ b₁)
    (hs_forth : HeadSame b₁ b₂) (hs_back : HeadSame b₂ b₁)
    (cert : BendCertificate f p b₁) : BendCertificate f p b₂ :=
  ⟨cert.diagram, cert.primitive,
    (diagramSame_iff_eq _ _).mpr
      (((diagramSame_iff_eq _ _).mp cert.same).trans ((diagramSame_iff_eq _ _).mp same)),
    hs_ctx.trans cert.head_ctx,
    cert.head_forth.trans hs_forth,
    hs_back.trans cert.head_back⟩

-- [proof->req~clafer-compile-groups~1]
theorem nonempty_iff {C U : Type} (f : MCS.Family C) (p : Clafer.Compile.Groups.Id f)
    (binding : Clafer.Compile.Groups.arity f p.val ⥤q semanticGraph U) :
    Nonempty (BendCertificate f p binding) ↔ Clafer.Compile.Groups.meaning f p binding := by
  constructor
  · rintro ⟨cert⟩
    exact (bendRawMeaning_iff f p binding).mp cert.toRaw
  · intro hm
    exact ⟨ofRaw ((bendRawMeaning_iff f p binding).mpr hm)⟩

end BendCertificate

/-! ## Section 5: Augmented Compile, Complete Bank, Defaults & Exact Gluing (`Groups.bend`) -/

section BendASTGluing
variable {a : BendResolvedSyntax.AST}

/-- Concrete group owner ID over `BendResolvedSyntax.AST`, mirroring `Groups.GroupId`. -/
abbrev GroupId (a : BendResolvedSyntax.AST) (rootFallback : Occ a) :=
  Clafer.Compile.Groups.Id (familyCode a rootFallback).decode

def groupIdEquiv (rootFallback : Occ a) (inp : BendCompileStructure.Input a) :
    GroupId a rootFallback ≃
      Clafer.Compile.Groups.Id (Clafer.Compile.family (BendCompileStructure.decodeInput inp)) where
  toFun p := ⟨occToDecode a p.val, by
    have hfam := familyCode_decode_eq rootFallback (BendCompileStructure.decodeInput inp)
    rw [← hfam]
    change (familyCode a rootFallback).decode.isAbstract ((occToDecode a).symm (occToDecode a p.val)) = false
    rw [(occToDecode a).symm_apply_apply]
    exact p.property⟩
  invFun p := ⟨(occToDecode a).symm p.val, by
    have hfam := familyCode_decode_eq rootFallback (BendCompileStructure.decodeInput inp)
    have h1 := congrFun (congrArg MCS.Family.isAbstract hfam) p.val
    exact h1.trans p.property⟩
  left_inv p := Subtype.ext ((occToDecode a).symm_apply_apply p.val)
  right_inv p := Subtype.ext ((occToDecode a).apply_symm_apply p.val)

def groupBoundEdge (a : BendResolvedSyntax.AST) (rootFallback : Occ a) (p : Occ a) :
    BendEdge (familyCode a rootFallback).decode p → MapId (familyCode a rootFallback)
  | .head c =>
      have hc : ((familyCode a rootFallback).rows c.decl).parent = some c.anc.val := c.parent_eq
      have hp : ((familyCode a rootFallback).recipe c.decl).parent = true := by
        change ((familyCode a rootFallback).rows c.decl).parent.isSome = true
        rw [hc]
        rfl
      .ordinary c.decl ⟨.head (enable _ hp)⟩
  | .inclusion s t h =>
      .inclusion s.val ⟨BendCompile.headSelectedFor (familyCode a rootFallback) s.val
        ((familyCode a rootFallback).rows s.val).super t.val h⟩

-- [impl->req~clafer-compile-groups~1]
/-- Full canonical-role binding for a group arity, mirroring `Support.binding_code`. -/
def groupBindingCode (a : BendResolvedSyntax.AST) (rootFallback : Occ a) (p : Occ a) :
    DPGraph.BendMorphism.Code
      (bendArityGraph (familyCode a rootFallback).decode p)
      (rolesCode a rootFallback).graph where
  vertex := bendBoundVertex (familyCode a rootFallback).decode p
  edge := groupBoundEdge a rootFallback p

-- [proof->req~clafer-compile-formulas~1]
theorem groupBinding_valid (a : BendResolvedSyntax.AST) (rootFallback : Occ a) (p : Occ a) :
    (groupBindingCode a rootFallback p).Valid := by
  constructor
  · intro e
    cases e with
    | head c =>
      have hc : ((familyCode a rootFallback).rows c.decl).parent = some c.anc.val := c.parent_eq
      change ((familyCode a rootFallback).rows c.decl).parent.getD c.decl = c.anc.val
      rw [hc]
      rfl
    | inclusion s t h =>
      have hs : ((familyCode a rootFallback).rows s.val).super = some t.val := h
      exact BendCompile.headSelectedFor_source (familyCode a rootFallback) s.val t.val
        ((familyCode a rootFallback).rows s.val).super hs
  · intro e
    cases e with
    | head c => rfl
    | inclusion s t h =>
      have hs : ((familyCode a rootFallback).rows s.val).super = some t.val := h
      exact BendCompile.headSelectedFor_target (familyCode a rootFallback) s.val t.val
        ((familyCode a rootFallback).rows s.val).super hs

def groupBank (a : BendResolvedSyntax.AST) (rootFallback : Occ a) :
    BendMCSFormulas.Bank (rolesCode a rootFallback)
      (GroupId a rootFallback) (GroupId a rootFallback)
      (fun p => bendArityGraph (familyCode a rootFallback).decode p.val) where
  code :=
    { owner := Subtype.val
      formula := fun p => ⟨p, groupBindingCode a rootFallback p.val⟩ }
  bindings p := groupBinding_valid a rootFallback p.val

abbrev GroupExtraSymbol (a : BendResolvedSyntax.AST) (rootFallback : Occ a) :=
  Sum (ConstraintId a) (GroupId a rootFallback)

def groupExtraArity (a : BendResolvedSyntax.AST) (rootFallback : Occ a) (att : Attachments a) :
    GroupExtraSymbol a rootFallback → DPGraph.BendMorphism.Graph
  | .inl q => BendCompile.extraArity att q
  | .inr p => bendArityGraph (familyCode a rootFallback).decode p.val

abbrev GroupSymbols (a : BendResolvedSyntax.AST) (rootFallback : Occ a) :=
  Sum Predicates.Symbol (GroupExtraSymbol a rootFallback)

abbrev groupVocabArity (a : BendResolvedSyntax.AST) (rootFallback : Occ a) (att : Attachments a) :
    GroupSymbols a rootFallback → DPGraph.BendMorphism.Graph :=
  FormalCD.BendVocabulary.extensionArity (groupExtraArity a rootFallback att)

def groupVocabularyCode (a : BendResolvedSyntax.AST) (rootFallback : Occ a) (att : Attachments a) :
    FormalCD.BendVocabulary.Description
      (GroupSymbols a rootFallback) (groupVocabArity a rootFallback att) :=
  FormalCD.BendVocabulary.extension (groupExtraArity a rootFallback att)

theorem groupVocabulary_valid (a : BendResolvedSyntax.AST) (rootFallback : Occ a)
    (att : Attachments a) : (groupVocabularyCode a rootFallback att).Valid :=
  FormalCD.BendVocabulary.extension_valid (groupExtraArity a rootFallback att)

def promote {G : DPGraph.BendMorphism.Graph} (a : BendResolvedSyntax.AST) (rootFallback : Occ a)
    (att : Attachments a) :
    FormulaCode (BendCompile.Symbols a) (BendCompile.vocabArity att) G →
      FormulaCode (GroupSymbols a rootFallback) (groupVocabArity a rootFallback att) G
  | ⟨.inl p, b⟩ => ⟨.inl p, b⟩
  | ⟨.inr q, b⟩ => ⟨.inr (.inl q), b⟩

theorem promote_valid {G : DPGraph.BendMorphism.Graph} (a : BendResolvedSyntax.AST)
    (rootFallback : Occ a) (att : Attachments a)
    {φ : FormulaCode (BendCompile.Symbols a) (BendCompile.vocabArity att) G}
    (hv : φ.Valid) : (promote a rootFallback att φ).Valid := by
  rcases φ with ⟨p | q, b⟩ <;> exact hv

theorem promote_embed {G : DPGraph.BendMorphism.Graph} (a : BendResolvedSyntax.AST)
    (rootFallback : Occ a) (att : Attachments a)
    (φ : FormulaCode Predicates.Symbol BendPredicateSignature.arity G) :
    promote a rootFallback att ((BendCompile.vocabularyCode att).embed φ) =
      (groupVocabularyCode a rootFallback att).embed φ := by
  cases φ; rfl

-- [impl->req~clafer-compile-groups~1]
def generatedGroup (a : BendResolvedSyntax.AST) (rootFallback : Occ a)
    (att : Attachments a) (p : GroupId a rootFallback) :
    FormulaCode (GroupSymbols a rootFallback) (groupVocabArity a rootFallback att)
      (rolesCode a rootFallback).graph :=
  ⟨.inr (.inr p), groupBindingCode a rootFallback p.val⟩

abbrev CompleteFormulaId (a : BendResolvedSyntax.AST) (rootFallback : Occ a) :=
  Sum (BendCompile.FormulaId a rootFallback) (GroupId a rootFallback)

-- [impl->req~clafer-compile-groups~1]
/-- Complete raw bank mirroring `Groups.complete_bank`. Deliberately does not assert
Figure 23 total args because empty-child concrete groups have zero arrows. -/
def completeBank (valid : BendInputValidity.WellFormed a.decode) (rootFallback : Occ a)
    (att : Attachments a) :
    BendMCSFormulas.Bank (rolesCode a rootFallback)
      (CompleteFormulaId a rootFallback)
      (GroupSymbols a rootFallback) (groupVocabArity a rootFallback att) where
  code :=
    { owner := fun
        | .inl q => BendCompile.formulaOwner q
        | .inr p => p.val
      formula := fun
        | .inl q => promote a rootFallback att (BendCompile.formulaAt valid rootFallback att q)
        | .inr p => generatedGroup a rootFallback att p }
  bindings
    | .inl q => promote_valid a rootFallback att (BendCompile.formulaAt_valid valid rootFallback att q)
    | .inr p => groupBinding_valid a rootFallback p.val

/-- Augmented Compile result retaining the original structural MCS (`Groups.Augmented`). -/
structure Augmented (rootFallback : Occ a) (inp : BendCompileStructure.Input a) where
  structural : BendMCSFormulas.Model (labelsCode a rootFallback)
    (BendCompile.formulasBank inp.astValid rootFallback inp.attachments)
  additional : BendMCSFormulas.Bank (rolesCode a rootFallback)
    (GroupId a rootFallback) (GroupId a rootFallback)
    (fun p => bendArityGraph (familyCode a rootFallback).decode p.val)
  complete : BendMCSFormulas.Bank (rolesCode a rootFallback)
    (CompleteFormulaId a rootFallback)
    (GroupSymbols a rootFallback) (groupVocabArity a rootFallback inp.attachments)

-- [impl->req~clafer-compile-groups~1]
def compileAugmented (rootFallback : Occ a) (inp : BendCompileStructure.Input a) :
    Augmented rootFallback inp :=
  ⟨BendCompile.compile rootFallback inp,
   groupBank a rootFallback,
   completeBank inp.astValid rootFallback inp.attachments⟩

-- [proof->req~clafer-compile-groups~1]
@[simp] theorem forget_augmented (rootFallback : Occ a) (inp : BendCompileStructure.Input a) :
    (compileAugmented rootFallback inp).structural = BendCompile.compile rootFallback inp := rfl

/-- Exact disjoint union characterization mirroring `Groups.CompleteDecomposition`. -/
def CompleteDecomposition (valid : BendInputValidity.WellFormed a.decode)
    (rootFallback : Occ a) (att : Attachments a)
    (φ : FormulaCode (GroupSymbols a rootFallback) (groupVocabArity a rootFallback att)
      (rolesCode a rootFallback).graph) : Prop :=
  (∃ q : BendCompile.FormulaId a rootFallback,
    FormulaCode.Same
      (promote a rootFallback att (BendCompile.formulaAt valid rootFallback att q)) φ) ∨
  (∃ p : GroupId a rootFallback,
    FormulaCode.Same (generatedGroup a rootFallback att p) φ)

-- [proof->req~clafer-compile-groups~1]
theorem complete_declarations_to (valid : BendInputValidity.WellFormed a.decode)
    (rootFallback : Occ a) (att : Attachments a)
    (φ : FormulaCode (GroupSymbols a rootFallback) (groupVocabArity a rootFallback att)
      (rolesCode a rootFallback).graph)
    (mem : (completeBank valid rootFallback att).code.Member φ) :
    CompleteDecomposition valid rootFallback att φ := by
  obtain ⟨fid, hEq⟩ := (BendMCSFormulas.Code.member_exact _ _).mp ⟨mem⟩
  cases fid with
  | inl q => exact Or.inl ⟨q, (FormulaCode.same_exact _ _).mpr hEq⟩
  | inr p => exact Or.inr ⟨p, (FormulaCode.same_exact _ _).mpr hEq⟩

-- [proof->req~clafer-compile-groups~1]
theorem complete_declarations_of (valid : BendInputValidity.WellFormed a.decode)
    (rootFallback : Occ a) (att : Attachments a)
    (φ : FormulaCode (GroupSymbols a rootFallback) (groupVocabArity a rootFallback att)
      (rolesCode a rootFallback).graph)
    (dec : CompleteDecomposition valid rootFallback att φ) :
    Nonempty ((completeBank valid rootFallback att).code.Member φ) := by
  rw [BendMCSFormulas.Code.member_exact]
  rcases dec with ⟨q, hsame⟩ | ⟨p, hsame⟩
  · exact ⟨.inl q, (FormulaCode.same_exact _ _).mp hsame⟩
  · exact ⟨.inr p, (FormulaCode.same_exact _ _).mp hsame⟩

theorem complete_declarations_iff (valid : BendInputValidity.WellFormed a.decode)
    (rootFallback : Occ a) (att : Attachments a)
    (φ : FormulaCode (GroupSymbols a rootFallback) (groupVocabArity a rootFallback att)
      (rolesCode a rootFallback).graph) :
    Nonempty ((completeBank valid rootFallback att).code.Member φ) ↔
      CompleteDecomposition valid rootFallback att φ :=
  ⟨fun ⟨m⟩ => complete_declarations_to valid rootFallback att φ m,
   complete_declarations_of valid rootFallback att φ⟩

-- [proof->req~clafer-compile-groups~1]
theorem group_declared (valid : BendInputValidity.WellFormed a.decode)
    (rootFallback : Occ a) (att : Attachments a) (p : GroupId a rootFallback) :
    Nonempty ((completeBank valid rootFallback att).code.Member
      (generatedGroup a rootFallback att p)) :=
  ⟨(completeBank valid rootFallback att).code.contains (.inr p)⟩

@[simp] theorem group_owner (valid : BendInputValidity.WellFormed a.decode)
    (rootFallback : Occ a) (att : Attachments a) (p : GroupId a rootFallback) :
    (completeBank valid rootFallback att).code.owner (.inr p) = p.val := rfl

@[simp] theorem group_context (a : BendResolvedSyntax.AST) (rootFallback : Occ a)
    (att : Attachments a) (p : GroupId a rootFallback) :
    (generatedGroup a rootFallback att p).binding.vertex
      (bendContext (familyCode a rootFallback).decode p.val) = p.val := rfl

-- [proof->req~clafer-gluing-formalcd~1]
/-- Complete effective defaults retained in `completeBank`, mirroring `Groups.complete_defaults`. -/
theorem complete_defaults (valid : BendInputValidity.WellFormed a.decode)
    (rootFallback : Occ a) (att : Attachments a) :
    BendMCSDescent.SourceDefaults (rolesCode a rootFallback)
      (groupVocabularyCode a rootFallback att)
      (completeBank valid rootFallback att) where
  inclusion m hm := by
    rw [BendMCSFormulas.Code.member_exact]
    cases m with
    | inclusion c slot =>
      refine ⟨.inl (.inl (.inclusion c slot)), ?_⟩
      apply (FormulaCode.same_exact _ _).mp
      refine ⟨rfl, ?_, ?_⟩
      · intro v; cases v <;> rfl
      · intro e; cases e; rfl
    | ordinary c map =>
      simp only [BendMCSFamilies.mode, Clafer.Roles.mode] at hm
      split at hm <;> cases hm
  ordinary m hm := by
    rw [BendMCSFormulas.Code.member_exact]
    cases m with
    | inclusion c slot => cases hm
    | ordinary c map =>
      refine ⟨.inl (.inl (.setValued c map hm)), ?_⟩
      apply (FormulaCode.same_exact _ _).mp
      refine ⟨rfl, ?_, ?_⟩
      · intro v; cases v <;> rfl
      · intro e; cases e; rfl

-- [proof->req~clafer-gluing-formalcd~1]
theorem complete_defaults_decoded (valid : BendInputValidity.WellFormed a.decode)
    (rootFallback : Occ a) (att : Attachments a) :
    MCS.Gluing.Defaults
      (W := (groupVocabularyCode a rootFallback att).toVocabulary
        (groupVocabulary_valid a rootFallback att))
      (rolesCode a rootFallback).decode
      (completeBank valid rootFallback att).decode :=
  (BendMCSDescent.defaults_exact (rolesCode a rootFallback)
    (groupVocabularyCode a rootFallback att)
    (groupVocabulary_valid a rootFallback att)
    (completeBank valid rootFallback att)).mp
    (complete_defaults valid rootFallback att)

/-- Injective referent presentation mirroring `Groups.group_image_code`. -/
def groupImageCode (a : BendResolvedSyntax.AST) (rootFallback : Occ a) :
    BendMCSGluing.Code (familyCode a rootFallback)
      (Occ a) DeclId (MapId (familyCode a rootFallback))
      (Occ a) (MapId (familyCode a rootFallback)) where
  classes := ⟨id, sourceId a, id⟩
  maps := ⟨id, id, id⟩

theorem groupClassesValid (valid : BendInputValidity.WellFormed a.decode) (rootFallback : Occ a) :
    DPGraph.BendReferentImage.Image.Valid
      (labelsCode a rootFallback).class_referent (groupImageCode a rootFallback).classes where
  factor _ := rfl
  injective := sourceId_injective valid
  section_law _ := rfl

theorem groupMapsValid (a : BendResolvedSyntax.AST) (rootFallback : Occ a) :
    DPGraph.BendReferentImage.Image.Valid
      (labelsCode a rootFallback).map_referent (groupImageCode a rootFallback).maps where
  factor _ := rfl
  injective _ _ h := h
  section_law _ := rfl

def groupAnnotations (rootFallback : Occ a) (inp : BendCompileStructure.Input a) :
    Occ a → Option BendMCSOrigins.Id :=
  BendMCSOrigins.annotations (BendCompile.compileValid rootFallback inp)

theorem groupCompatible (rootFallback : Occ a) (inp : BendCompileStructure.Input a) :
    BendMCSDescent.Compatible (rolesCode a rootFallback) (labelsCode a rootFallback)
      (groupAnnotations rootFallback inp) where
  incidence :=
    { source := fun _ _ h => by cases h; rfl
      target := fun _ _ h => by cases h; rfl }
  metadata :=
    { class_name := fun _ _ h => by cases sourceId_injective inp.astValid h; rfl
      map_name := fun _ _ h => by cases h; rfl
      predefined := fun _ _ h => by cases sourceId_injective inp.astValid h; rfl
      mode := fun _ _ h => by cases h; rfl }

theorem groupNaming (rootFallback : Occ a) (inp : BendCompileStructure.Input a) :
    BendMCSDescent.Naming (rolesCode a rootFallback) (labelsCode a rootFallback)
      BendMCSOrigins.registry (groupAnnotations rootFallback inp) :=
  BendMCSOrigins.naming_of_valid (BendCompile.compileValid rootFallback inp)

def groupLabel (a : BendResolvedSyntax.AST) (rootFallback : Occ a) :
    DPGraph.BendMorphism.Code (rolesCode a rootFallback).graph
      (BendMCSGluing.graph (rolesCode a rootFallback) (groupImageCode a rootFallback)) :=
  BendMCSGluing.label (rolesCode a rootFallback) (groupImageCode a rootFallback)

def groupLabelMap (rootFallback : Occ a) (inp : BendCompileStructure.Input a) :
    DPGraph.BendMorphism.Map (rolesCode a rootFallback).graph
      (BendMCSGluing.graph (rolesCode a rootFallback) (groupImageCode a rootFallback)) :=
  BendMCSGluing.labelMap (rolesCode a rootFallback) (labelsCode a rootFallback)
    (groupImageCode a rootFallback) (groupClassesValid inp.astValid rootFallback)
    (groupMapsValid a rootFallback) (groupCompatible rootFallback inp).incidence

def groupUnlabel (a : BendResolvedSyntax.AST) (rootFallback : Occ a) :
    DPGraph.BendMorphism.Code
      (BendMCSGluing.graph (rolesCode a rootFallback) (groupImageCode a rootFallback))
      (rolesCode a rootFallback).graph where
  vertex := id
  edge := id

theorem group_label_unlabel (a : BendResolvedSyntax.AST) (rootFallback : Occ a) :
    (groupLabel a rootFallback).comp (groupUnlabel a rootFallback) =
      DPGraph.BendMorphism.Code.id (rolesCode a rootFallback).graph := rfl

def gluedBankCode (valid : BendInputValidity.WellFormed a.decode)
    (rootFallback : Occ a) (att : Attachments a) :
    BendMCSFormulas.Code (Occ a) (CompleteFormulaId a rootFallback)
      (GroupSymbols a rootFallback) (groupVocabArity a rootFallback att)
      (BendMCSGluing.graph (rolesCode a rootFallback) (groupImageCode a rootFallback)) :=
  BendMCSGluing.Translate.code (completeBank valid rootFallback att).code
    (groupLabel a rootFallback)

-- [impl->req~clafer-compile-groups~1]
/-- Glued FormalCD over the complete augmented bank, mirroring `Groups.glued_groups`. -/
def gluedGroups (rootFallback : Occ a) (inp : BendCompileStructure.Input a) :
    FormalCD.BendStructure.CD
      ((groupVocabularyCode a rootFallback inp.attachments).toVocabulary
        (groupVocabulary_valid a rootFallback inp.attachments))
      BendMCSOrigins.registry :=
  BendMCSDescent.cd (rolesCode a rootFallback) (labelsCode a rootFallback)
    BendMCSOrigins.registry (groupAnnotations rootFallback inp)
    (groupImageCode a rootFallback)
    (groupVocabularyCode a rootFallback inp.attachments)
    (groupVocabulary_valid a rootFallback inp.attachments)
    (completeBank inp.astValid rootFallback inp.attachments)
    (groupClassesValid inp.astValid rootFallback)
    (groupMapsValid a rootFallback)
    (groupCompatible rootFallback inp)
    (groupNaming rootFallback inp)
    (complete_defaults inp.astValid rootFallback inp.attachments)

/-- Exact translated declaration decomposition mirroring `Groups.glued_declarations_to`/`of`. -/
def GluedDecomposition (valid : BendInputValidity.WellFormed a.decode)
    (rootFallback : Occ a) (att : Attachments a)
    (φ : FormulaCode (GroupSymbols a rootFallback) (groupVocabArity a rootFallback att)
      (BendMCSGluing.graph (rolesCode a rootFallback) (groupImageCode a rootFallback))) : Prop :=
  (∃ q : BendCompile.FormulaId a rootFallback,
    FormulaCode.Same
      ((promote a rootFallback att (BendCompile.formulaAt valid rootFallback att q)).translate
        (groupLabel a rootFallback)) φ) ∨
  (∃ p : GroupId a rootFallback,
    FormulaCode.Same
      ((generatedGroup a rootFallback att p).translate (groupLabel a rootFallback)) φ)

-- [proof->req~clafer-gluing-declarations~1]
theorem glued_declarations_to (valid : BendInputValidity.WellFormed a.decode)
    (rootFallback : Occ a) (att : Attachments a)
    (φ : FormulaCode (GroupSymbols a rootFallback) (groupVocabArity a rootFallback att)
      (BendMCSGluing.graph (rolesCode a rootFallback) (groupImageCode a rootFallback)))
    (mem : (gluedBankCode valid rootFallback att).Member φ) :
    GluedDecomposition valid rootFallback att φ := by
  obtain ⟨orig, hmem, hsame⟩ :=
    (BendMCSGluing.Translate.member_exact (completeBank valid rootFallback att).code
      (groupLabel a rootFallback) φ).mp ⟨mem⟩
  rcases (complete_declarations_iff valid rootFallback att orig).mp hmem with ⟨q, hq⟩ | ⟨p, hp⟩
  · left
    refine ⟨q, (FormulaCode.same_exact _ _).mpr ?_⟩
    exact (congrArg (fun f => f.translate (groupLabel a rootFallback))
      ((FormulaCode.same_exact _ _).mp hq)).trans ((FormulaCode.same_exact _ _).mp hsame)
  · right
    refine ⟨p, (FormulaCode.same_exact _ _).mpr ?_⟩
    exact (congrArg (fun f => f.translate (groupLabel a rootFallback))
      ((FormulaCode.same_exact _ _).mp hp)).trans ((FormulaCode.same_exact _ _).mp hsame)

-- [proof->req~clafer-gluing-declarations~1]
theorem glued_declarations_of (valid : BendInputValidity.WellFormed a.decode)
    (rootFallback : Occ a) (att : Attachments a)
    (φ : FormulaCode (GroupSymbols a rootFallback) (groupVocabArity a rootFallback att)
      (BendMCSGluing.graph (rolesCode a rootFallback) (groupImageCode a rootFallback)))
    (dec : GluedDecomposition valid rootFallback att φ) :
    Nonempty ((gluedBankCode valid rootFallback att).Member φ) := by
  unfold gluedBankCode
  rw [BendMCSGluing.Translate.member_exact]
  rcases dec with ⟨q, hq⟩ | ⟨p, hp⟩
  · exact ⟨promote a rootFallback att (BendCompile.formulaAt valid rootFallback att q),
      ⟨(completeBank valid rootFallback att).code.contains (.inl q)⟩, hq⟩
  · exact ⟨generatedGroup a rootFallback att p,
      ⟨(completeBank valid rootFallback att).code.contains (.inr p)⟩, hp⟩

-- [proof->req~clafer-gluing-declarations~1]
theorem glued_declarations_iff (valid : BendInputValidity.WellFormed a.decode)
    (rootFallback : Occ a) (att : Attachments a)
    (φ : FormulaCode (GroupSymbols a rootFallback) (groupVocabArity a rootFallback att)
      (BendMCSGluing.graph (rolesCode a rootFallback) (groupImageCode a rootFallback))) :
    Nonempty ((gluedBankCode valid rootFallback att).Member φ) ↔
      GluedDecomposition valid rootFallback att φ :=
  ⟨fun ⟨m⟩ => glued_declarations_to valid rootFallback att φ m,
   glued_declarations_of valid rootFallback att φ⟩

-- [proof->req~clafer-gluing-formalcd~1]
theorem gluedGroups_class_exact (rootFallback : Occ a) (inp : BendCompileStructure.Input a)
    (v : Occ a) :
    (BendMCSDescent.ordinaryRaw (rolesCode a rootFallback) (labelsCode a rootFallback)
      BendMCSOrigins.registry (groupAnnotations rootFallback inp)
      (groupVocabularyCode a rootFallback inp.attachments)
      (groupVocabulary_valid a rootFallback inp.attachments)
      (completeBank inp.astValid rootFallback inp.attachments)
      (groupCompatible rootFallback inp)).className
        (BendMCSGluing.classEquiv (labelsCode a rootFallback) (groupImageCode a rootFallback)
          (groupClassesValid inp.astValid rootFallback) v) =
      FormalCD.BendName.decode ((gluedGroups rootFallback inp).raw.className v) :=
  BendMCSDescent.raw_class_exact _ _ _ _ _ _ _ _ _ _ _ v

-- [proof->req~clafer-gluing-formalcd~1]
theorem gluedGroups_predefined_exact (rootFallback : Occ a) (inp : BendCompileStructure.Input a)
    (v : Occ a) :
    (BendMCSDescent.ordinaryRaw (rolesCode a rootFallback) (labelsCode a rootFallback)
      BendMCSOrigins.registry (groupAnnotations rootFallback inp)
      (groupVocabularyCode a rootFallback inp.attachments)
      (groupVocabulary_valid a rootFallback inp.attachments)
      (completeBank inp.astValid rootFallback inp.attachments)
      (groupCompatible rootFallback inp)).predefined
        (BendMCSGluing.classEquiv (labelsCode a rootFallback) (groupImageCode a rootFallback)
          (groupClassesValid inp.astValid rootFallback) v) =
      (gluedGroups rootFallback inp).raw.predefined v :=
  BendMCSDescent.raw_predefined_exact _ _ _ _ _ _ _ _ _ _ _ v

-- [proof->req~clafer-gluing-declarations~1]
theorem gluedGroups_declared_exact (rootFallback : Occ a) (inp : BendCompileStructure.Input a)
    (query : FormulaCode.Certified (GroupSymbols a rootFallback)
      (groupVocabArity a rootFallback inp.attachments)
      (BendMCSGluing.graph (rolesCode a rootFallback) (groupImageCode a rootFallback))) :
    FormulaCode.toFormula query ∈ (gluedGroups rootFallback inp).raw.object.declarations ↔
      BendMCSGluing.resultFormulaEquiv (rolesCode a rootFallback) (labelsCode a rootFallback)
        (groupImageCode a rootFallback) (groupClassesValid inp.astValid rootFallback)
        (groupMapsValid a rootFallback) (groupCompatible rootFallback inp).incidence query ∈
        (BendMCSDescent.ordinaryRaw (rolesCode a rootFallback) (labelsCode a rootFallback)
          BendMCSOrigins.registry (groupAnnotations rootFallback inp)
          (groupVocabularyCode a rootFallback inp.attachments)
          (groupVocabulary_valid a rootFallback inp.attachments)
          (completeBank inp.astValid rootFallback inp.attachments)
          (groupCompatible rootFallback inp)).toDPGraph.declarations :=
  BendMCSDescent.raw_declared_exact _ _ _ _ _ _ _ _ _ _ _ query

-- [proof->req~clafer-compile-groups~1]
-- [proof->req~clafer-gluing-declarations~1]
theorem glued_model_iff_bend (rootFallback : Occ a) (inp : BendCompileStructure.Input a)
    {Ω : Quiv}
    (I : DPGraph.Interpretation
      (DPGraph.BendMorphism.signatureOf (groupVocabArity a rootFallback inp.attachments)) Ω)
    (m : (gluedGroups rootFallback inp).raw.object.carrier ⥤q Ω) :
    I.IsModel (gluedGroups rootFallback inp).raw.object m ↔
      (∀ q : BendCompile.FormulaId a rootFallback,
        I.Satisfies ((groupLabelMap rootFallback inp).toPrefunctor.comp m)
          (FormulaCode.toFormula ⟨promote a rootFallback inp.attachments
              (BendCompile.formulaAt inp.astValid rootFallback inp.attachments q),
            promote_valid a rootFallback inp.attachments
              (BendCompile.formulaAt_valid inp.astValid rootFallback inp.attachments q)⟩)) ∧
      (∀ p : GroupId a rootFallback,
        I.Satisfies ((groupLabelMap rootFallback inp).toPrefunctor.comp m)
          (FormulaCode.toFormula ⟨generatedGroup a rootFallback inp.attachments p,
            groupBinding_valid a rootFallback p.val⟩)) := by
  constructor
  · intro hm
    constructor
    · intro q
      exact (I.satisfies_translate _ _ _).mp (hm _ ⟨.inl q, rfl⟩)
    · intro p
      exact (I.satisfies_translate _ _ _).mp (hm _ ⟨.inr p, rfl⟩)
  · rintro ⟨ho, hg⟩ φ ⟨fid, rfl⟩
    apply (I.satisfies_translate _ _ _).mpr
    cases fid with
    | inl q => exact ho q
    | inr p => exact hg p

end BendASTGluing

/-! ## Section 5B: Canonical `Clafer.Compile.Groups` Correspondence Wrappers -/

section CanonicalCompileGroups
variable {a : Clafer.AST} (i : Clafer.Compile.Input a)

/-- Complete declaration decomposition matching `Clafer.Compile.complete_declarations`. -/
def CanonicalCompleteDecomposition
    (φ : DPGraph.Formula (Clafer.Compile.groupVocabulary i).signature (Clafer.Compile.roles i).graph) :
    Prop :=
  (∃ q, Clafer.Compile.promote i (Clafer.Compile.formula i q) = φ) ∨
  (∃ p, Clafer.Compile.generatedGroup i p = φ)

-- [proof->req~clafer-compile-groups~1]
theorem canonical_complete_declarations_iff
    (φ : DPGraph.Formula (Clafer.Compile.groupVocabulary i).signature (Clafer.Compile.roles i).graph) :
    φ ∈ (Clafer.Compile.compileAugmented i).complete.diagram.declarations ↔
      CanonicalCompleteDecomposition i φ :=
  Clafer.Compile.complete_declarations i φ

/-- Glued declaration decomposition matching `Clafer.Compile.glued_declarations`. -/
def CanonicalGluedDecomposition
    (φ : DPGraph.Formula (Clafer.Compile.groupVocabulary i).signature (Clafer.Compile.gluedGroups i).carrier) :
    Prop :=
  (∃ q, (Clafer.Compile.promote i (Clafer.Compile.formula i q)).translate (Clafer.Compile.groupLabel i) = φ) ∨
  (∃ p, (Clafer.Compile.generatedGroup i p).translate (Clafer.Compile.groupLabel i) = φ)

-- [proof->req~clafer-gluing-declarations~1]
theorem canonical_glued_declarations_iff
    (φ : DPGraph.Formula (Clafer.Compile.groupVocabulary i).signature (Clafer.Compile.gluedGroups i).carrier) :
    φ ∈ (Clafer.Compile.gluedGroups i).declarations ↔ CanonicalGluedDecomposition i φ :=
  Clafer.Compile.glued_declarations i φ

-- [proof->req~clafer-gluing-formalcd~1]
theorem canonical_complete_defaults :
    MCS.Gluing.Defaults (Clafer.Compile.roles i) (Clafer.Compile.completeBank i) :=
  Clafer.Compile.complete_defaults i

-- [proof->req~clafer-compile-groups~1]
theorem canonical_original_satisfaction_to {U : Type}
    (authored : DPGraph.Interpretation (Clafer.Constraints.signature i.constraint) (semanticGraph U))
    (m : (Clafer.Compile.roles i).graph ⥤q semanticGraph U)
    (φ : DPGraph.Formula (Clafer.Compile.vocabulary i).signature (Clafer.Compile.roles i).graph) :
    (Clafer.Compile.groupInterpretation i U authored).Satisfies m (Clafer.Compile.promote i φ) →
      (FormalCD.Vocabulary.extendInterpretation (DPGraph.Predicates.interpretation U) authored).Satisfies m φ :=
  (Clafer.Compile.original_satisfaction i authored m φ).mp

-- [proof->req~clafer-compile-groups~1]
theorem canonical_original_satisfaction_of {U : Type}
    (authored : DPGraph.Interpretation (Clafer.Constraints.signature i.constraint) (semanticGraph U))
    (m : (Clafer.Compile.roles i).graph ⥤q semanticGraph U)
    (φ : DPGraph.Formula (Clafer.Compile.vocabulary i).signature (Clafer.Compile.roles i).graph) :
    (FormalCD.Vocabulary.extendInterpretation (DPGraph.Predicates.interpretation U) authored).Satisfies m φ →
      (Clafer.Compile.groupInterpretation i U authored).Satisfies m (Clafer.Compile.promote i φ) :=
  (Clafer.Compile.original_satisfaction i authored m φ).mpr

-- [proof->req~clafer-compile-groups~1]
-- [proof->req~clafer-gluing-declarations~1]
/-- Affine two-copy forward reflection mirroring `Groups.glued_model_to`. -/
theorem glued_model_to {Ω : Quiv}
    (I : DPGraph.Interpretation (Clafer.Compile.groupVocabulary i).signature Ω)
    (m : (Clafer.Compile.gluedGroups i).carrier ⥤q Ω)
    (hms : Copies 2 (I.IsModel (Clafer.Compile.gluedGroups i).toDPGraph m)) :
    (∀ q, I.Satisfies ((Clafer.Compile.groupLabel i).comp m)
      (Clafer.Compile.promote i (Clafer.Compile.formula i q))) ∧
    (∀ p, I.Satisfies ((Clafer.Compile.groupLabel i).comp m)
      (Clafer.Compile.generatedGroup i p)) :=
  (Clafer.Compile.glued_model_iff i I m).mp (copies_head hms)

-- [proof->req~clafer-compile-groups~1]
-- [proof->req~clafer-gluing-declarations~1]
/-- Backward assembly mirroring `Groups.glued_model_of`. -/
theorem glued_model_of {Ω : Quiv}
    (I : DPGraph.Interpretation (Clafer.Compile.groupVocabulary i).signature Ω)
    (m : (Clafer.Compile.gluedGroups i).carrier ⥤q Ω)
    (ho : ∀ q, I.Satisfies ((Clafer.Compile.groupLabel i).comp m)
      (Clafer.Compile.promote i (Clafer.Compile.formula i q)))
    (hg : ∀ p, I.Satisfies ((Clafer.Compile.groupLabel i).comp m)
      (Clafer.Compile.generatedGroup i p)) :
    I.IsModel (Clafer.Compile.gluedGroups i).toDPGraph m :=
  (Clafer.Compile.glued_model_iff i I m).mpr ⟨ho, hg⟩

end CanonicalCompileGroups

/-! ## Section 6: Group Semantics, Finite/Direct/Empty Specializations & Descended Model (`Semantics.bend`) -/

-- [impl->req~clafer-compile-groups~1]
/-- Batched child-typedness witness mirroring `Semantics.BatchChildTyped`. -/
def BatchChildTyped {C U : Type} (f : MCS.Family C) (s : Configuration C U) (p : C) : Prop :=
  ∀ (x : U) (len : Nat) (ws : Table (ChildObjectsFiber f s p x) len) (i : Fin len),
    x ∈ s.head (ws i).ancDecl ∧ (ws i).obj ∈ s.head (ws i).childDecl

theorem batchChildTyped_iff {C U : Type} (f : MCS.Family C) (s : Configuration C U) (p : C) :
    BatchChildTyped f s p ↔
      ∀ (x : U) (w : ChildObjectsFiber f s p x),
        x ∈ s.head w.ancDecl ∧ w.obj ∈ s.head w.childDecl := by
  constructor
  · intro h x w
    exact h x 1 (fun _ => w) 0
  · intro h x _ ws i
    exact h x (ws i)

theorem batchChildTyped_of_typed {n : Nat} {U : Type} (m : EffectiveCore n)
    (s : Configuration (Fin n) U) (typed : s.Typed m) (p : Fin n) :
    BatchChildTyped m.family s p := by
  rw [batchChildTyped_iff]
  intro x w
  obtain ⟨hy, p₀, hp₀, hx₀⟩ := typed.1 w.childDecl x w.obj w.mem
  have hp_eq : p₀ = w.ancDecl := Option.some.inj (hp₀.symm.trans w.parent_eq)
  subst hp_eq
  exact ⟨hx₀, hy⟩

theorem headArrow_to_contains {n : Nat} {U : Type} (m : EffectiveCore n)
    (s : Configuration (Fin n) U) {p c : Fin n}
    (present : (m.family.shape c).hasParent = true) (x y : U)
    (e : m.family.canonicalRoles.Arrow p c)
    (he : e.val = .ordinary c ⟨.head, present⟩)
    (l : ((s.interpret m).map e).Link)
    (hs : (((s.interpret m).map e).source l).val = x)
    (ht : (((s.interpret m).map e).target l).val = y) :
    s.contains c x y := by
  rcases e with ⟨e, hsrc, htgt⟩
  change e = _ at he
  subst e
  cases hsrc
  rcases l with ⟨⟨a, b⟩, h⟩
  have ha : a.val = x := hs
  have hb : b.val = y := ht
  rw [← ha, ← hb]
  exact h

def headArrow_of_contains {n : Nat} {U : Type} (m : EffectiveCore n)
    (s : Configuration (Fin n) U) {p c : Fin n}
    (present : (m.family.shape c).hasParent = true) (x y : U)
    (e : m.family.canonicalRoles.Arrow p c)
    (he : e.val = .ordinary c ⟨.head, present⟩)
    (hp : m.family.parent c = some p)
    (hx : x ∈ s.head p) (hy : y ∈ s.head c) (h : s.contains c x y) :
    { l : ((s.interpret m).map e).Link //
      (((s.interpret m).map e).source l).val = x ∧
      (((s.interpret m).map e).target l).val = y } := by
  rcases e with ⟨e, hsrc, htgt⟩
  change e = _ at he
  subst e
  cases hsrc
  exact ⟨⟨(⟨x, by simpa [hp] using hx⟩, ⟨y, hy⟩), h⟩, rfl, rfl⟩

/-- Forward fiber transport without typedness, mirroring `Semantics.objects_fiber_to_child_fiber`. -/
def objectsFiberToChildFiber {n : Nat} {U : Type} (m : EffectiveCore n)
    (s : Configuration (Fin n) U) (p : Fin n) (x : U)
    (w : ObjectsFiber m.family ((Clafer.Compile.Groups.binding m.family p).comp (s.interpret m)) x) :
    ChildObjectsFiber m.family s p x where
  ancDecl := w.child.anc.val
  ancPath := w.child.anc.anc
  childDecl := w.child.decl
  parent_eq := w.child.parent_eq
  obj := w.obj
  mem := headArrow_to_contains m s (by simp [Family.shape, w.child.parent_eq]) x w.obj
    (Clafer.Compile.Groups.headArrow m.family w.child.toChild) rfl w.link w.source_eq w.target_eq

/-- Backward fiber transport under `BatchChildTyped`, mirroring `Semantics.child_fiber_to_objects_fiber_heads`. -/
def childFiberToObjectsFiber {n : Nat} {U : Type} (m : EffectiveCore n)
    (s : Configuration (Fin n) U) (p : Fin n) (x : U)
    (bct : BatchChildTyped m.family s p)
    (w : ChildObjectsFiber m.family s p x) :
    ObjectsFiber m.family ((Clafer.Compile.Groups.binding m.family p).comp (s.interpret m)) x :=
  let hxy := (batchChildTyped_iff m.family s p).mp bct x w
  let ch : BendChild m.family p := ⟨⟨w.ancDecl, w.ancPath⟩, w.childDecl, w.parent_eq⟩
  let lk := headArrow_of_contains m s (by simp [Family.shape, ch, w.parent_eq]) x w.obj
    (Clafer.Compile.Groups.headArrow m.family ch.toChild) rfl w.parent_eq hxy.1 hxy.2 w.mem
  ⟨ch, w.obj, lk.val, lk.property.1, lk.property.2⟩

theorem objects_interpret_bend_to {n : Nat} {U : Type} (m : EffectiveCore n)
    (s : Configuration (Fin n) U) (p : Fin n) (x y : U)
    (h : BendObjects m.family ((Clafer.Compile.Groups.binding m.family p).comp (s.interpret m)) x y) :
    BendChildObjects m.family s p x y := by
  obtain ⟨w, rfl⟩ := h
  exact ⟨objectsFiberToChildFiber m s p x w, rfl⟩

theorem objects_interpret_bend_of {n : Nat} {U : Type} (m : EffectiveCore n)
    (s : Configuration (Fin n) U) (p : Fin n) (bct : BatchChildTyped m.family s p) (x y : U)
    (h : BendChildObjects m.family s p x y) :
    BendObjects m.family ((Clafer.Compile.Groups.binding m.family p).comp (s.interpret m)) x y := by
  obtain ⟨w, rfl⟩ := h
  exact ⟨childFiberToObjectsFiber m s p x bct w, rfl⟩

theorem objects_interpret_bend_iff {n : Nat} {U : Type} (m : EffectiveCore n)
    (s : Configuration (Fin n) U) (p : Fin n) (bct : BatchChildTyped m.family s p) (x y : U) :
    BendObjects m.family ((Clafer.Compile.Groups.binding m.family p).comp (s.interpret m)) x y ↔
      BendChildObjects m.family s p x y :=
  ⟨objects_interpret_bend_to m s p x y, objects_interpret_bend_of m s p bct x y⟩

-- [proof->req~clafer-compile-groups~1]
/-- Raw satisfaction forward bridge mirroring `Semantics.raw_satisfies_to`. -/
theorem raw_satisfies_to {n : Nat} {U : Type} (m : EffectiveCore n)
    (s : Configuration (Fin n) U) (p : Clafer.Compile.Groups.Id m.family)
    (bct : BatchChildTyped m.family s p.val)
    (raw : BendRawMeaning m.family p
      ((Clafer.Compile.Groups.binding m.family p.val).comp (s.interpret m))) :
    BendHolds m.family s p.val := by
  rw [bendHolds_iff]
  rw [bendRawMeaning_iff] at raw
  intro x
  have hobj : ∀ y : U,
      Clafer.Compile.Groups.Objects m.family
        ((Clafer.Compile.Groups.binding m.family p.val).comp (s.interpret m)) x.val y ↔
      Clafer.Semantics.Groups.ChildObjects m.family s p.val x.val y := by
    intro y
    rw [← bendObjects_iff, ← bendChildObjects_iff]
    exact objects_interpret_bend_iff m s p.val bct x.val y
  exact (inRange_iff _ (Equiv.subtypeEquivRight hobj)).mp (raw ⟨x.val, x.property⟩)

-- [proof->req~clafer-compile-groups~1]
/-- Raw satisfaction backward bridge mirroring `Semantics.raw_satisfies_of`. -/
theorem raw_satisfies_of {n : Nat} {U : Type} (m : EffectiveCore n)
    (s : Configuration (Fin n) U) (p : Clafer.Compile.Groups.Id m.family)
    (bct : BatchChildTyped m.family s p.val)
    (holds : BendHolds m.family s p.val) :
    BendRawMeaning m.family p
      ((Clafer.Compile.Groups.binding m.family p.val).comp (s.interpret m)) := by
  rw [bendRawMeaning_iff]
  rw [bendHolds_iff] at holds
  intro x
  have hobj : ∀ y : U,
      Clafer.Compile.Groups.Objects m.family
        ((Clafer.Compile.Groups.binding m.family p.val).comp (s.interpret m)) x.val y ↔
      Clafer.Semantics.Groups.ChildObjects m.family s p.val x.val y := by
    intro y
    rw [← bendObjects_iff, ← bendChildObjects_iff]
    exact objects_interpret_bend_iff m s p.val bct x.val y
  exact (inRange_iff _ (Equiv.subtypeEquivRight hobj)).mpr (holds ⟨x.val, x.property⟩)

-- [proof->req~clafer-compile-groups~1]
theorem raw_satisfies_iff {n : Nat} {U : Type} (m : EffectiveCore n)
    (s : Configuration (Fin n) U) (p : Clafer.Compile.Groups.Id m.family)
    (bct : BatchChildTyped m.family s p.val) :
    BendRawMeaning m.family p
      ((Clafer.Compile.Groups.binding m.family p.val).comp (s.interpret m)) ↔
      BendHolds m.family s p.val :=
  ⟨raw_satisfies_to m s p bct, raw_satisfies_of m s p bct⟩

-- [proof->req~clafer-compile-groups~1]
/-- Certificate satisfaction forward bridge mirroring `Semantics.cert_satisfies_to`. -/
theorem cert_satisfies_to {n : Nat} {U : Type} (m : EffectiveCore n)
    (s : Configuration (Fin n) U) (p : Clafer.Compile.Groups.Id m.family)
    (bct : BatchChildTyped m.family s p.val)
    (cert : BendCertificate m.family p
      ((Clafer.Compile.Groups.binding m.family p.val).comp (s.interpret m))) :
    BendHolds m.family s p.val :=
  raw_satisfies_to m s p bct cert.toRaw

-- [proof->req~clafer-compile-groups~1]
/-- Certificate satisfaction backward bridge mirroring `Semantics.cert_satisfies_of`. -/
def cert_satisfies_of {n : Nat} {U : Type} (m : EffectiveCore n)
    (s : Configuration (Fin n) U) (p : Clafer.Compile.Groups.Id m.family)
    (bct : BatchChildTyped m.family s p.val)
    (holds : BendHolds m.family s p.val) :
    BendCertificate m.family p
      ((Clafer.Compile.Groups.binding m.family p.val).comp (s.interpret m)) :=
  BendCertificate.ofRaw (raw_satisfies_of m s p bct holds)

-- [proof->req~clafer-compile-groups~1]
theorem cert_satisfies_iff {n : Nat} {U : Type} (m : EffectiveCore n)
    (s : Configuration (Fin n) U) (p : Clafer.Compile.Groups.Id m.family)
    (bct : BatchChildTyped m.family s p.val) :
    Nonempty (BendCertificate m.family p
      ((Clafer.Compile.Groups.binding m.family p.val).comp (s.interpret m))) ↔
      BendHolds m.family s p.val :=
  ⟨fun ⟨cert⟩ => cert_satisfies_to m s p bct cert,
   fun h => ⟨cert_satisfies_of m s p bct h⟩⟩

-- [proof->req~clafer-compile-groups~1]
theorem satisfies_correspondence {n : Nat} {U : Type} (m : EffectiveCore n)
    (s : Configuration (Fin n) U) (typed : s.Typed m) (p : Clafer.Compile.Groups.Id m.family) :
    Nonempty (BendCertificate m.family p
      ((Clafer.Compile.Groups.binding m.family p.val).comp (s.interpret m))) ↔
      (Clafer.Compile.Groups.interpretation m.family U).Satisfies
        (s.interpret m) (Clafer.Compile.Groups.formula m.family p) :=
  (cert_satisfies_iff m s p (batchChildTyped_of_typed m s typed p.val)).trans
    ((bendHolds_iff m.family s p.val).trans
      (Clafer.Compile.Groups.satisfies_iff m s typed p).symm)

/-! ### Finite Bounds Specialization (`Semantics.finite_bounds_to`/`of`) -/

/-- Batched key-head isomorphism from `ChildObjectsFiber` to `Index k`, mirroring
the `BatchedIso.Iso` witnesses in `Semantics.finite_bounds_to`/`of`. -/
abbrev ChildFiberFinIso {n : Nat} {U : Type} (m : EffectiveCore n)
    (s : Configuration (Fin n) U) (p : Fin n) (x : U) (k : Nat) :=
  BatchIso
    (pointPresentation (ChildObjectsFiber.obj (f := m.family) (s := s) (p := p) (x := x)))
    (pointPresentation (id : Index k → Index k))

theorem bounds_index_iff_count (r : Range) (k : Nat) :
    Nonempty (Bounds r (id : Index k → Index k)) ↔ CountInRange r k := by
  rw [bounds_exact, inRange_iff r (indexHead k), inRange_card]
  simp

-- [proof->req~clafer-compile-groups~1]
theorem finite_bounds_to {n : Nat} {U : Type} (m : EffectiveCore n)
    (s : Configuration (Fin n) U) (p : Fin n)
    (holds : BendHolds m.family s p) (x : U) (k : Nat)
    (e₁ e₂ : ChildFiberFinIso m s p x k) (hx : x ∈ s.head p) :
    CountInRange (m.family.group p).effective.range k := by
  obtain ⟨b⟩ := holds x hx
  exact (bounds_index_iff_count _ k).mp ⟨isoBounds e₁ e₂ b⟩

-- [proof->req~clafer-compile-groups~1]
theorem finite_bounds_of {n : Nat} {U : Type} (m : EffectiveCore n)
    (s : Configuration (Fin n) U) (p : Fin n)
    (cnts : ∀ x, x ∈ s.head p →
      ∃ k : Nat, Nonempty (ChildFiberFinIso m s p x k) ∧
        Nonempty (ChildFiberFinIso m s p x k) ∧
        CountInRange (m.family.group p).effective.range k) :
    BendHolds m.family s p := by
  intro x hx
  obtain ⟨k, ⟨e₁⟩, ⟨e₂⟩, hcnt⟩ := cnts x hx
  obtain ⟨b⟩ := (bounds_index_iff_count _ k).mpr hcnt
  exact ⟨isoBounds e₁.symm e₂.symm b⟩

-- [proof->req~clafer-compile-groups~1]
theorem finite_bounds_correspondence {n : Nat} {U : Type} (m : EffectiveCore n)
    (s : Configuration (Fin n) U) (p : Fin n)
    [∀ x : s.head p, Fintype {y : U // Clafer.Semantics.Groups.ChildObjects m.family s p x.val y}] :
    BendHolds m.family s p ↔
      ∀ x : s.head p, CountInRange (m.family.group p).effective.range
        (Fintype.card {y : U // Clafer.Semantics.Groups.ChildObjects m.family s p x.val y}) :=
  (bendHolds_iff m.family s p).trans (Clafer.Compile.Groups.finite_bounds m s p)

/-! ### Direct-Only Children Specialization (`Semantics.direct_child_to`/`of`) -/

-- [proof->req~clafer-compile-groups~1]
theorem direct_child_to {n : Nat} {U : Type} (m : EffectiveCore n)
    (s : Configuration (Fin n) U) (p : Fin n)
    (noInherited : ∀ a, Nonempty (BendAncestor m.family p a) → a ≠ p →
      ∀ c, m.family.parent c ≠ some a)
    (x y : U) (ch : BendChildObjects m.family s p x y) :
    s.Child m p x y := by
  obtain ⟨w, rfl⟩ := ch
  have hap : w.ancDecl = p := by
    by_contra hne
    exact noInherited w.ancDecl ⟨w.ancPath⟩ hne w.childDecl w.parent_eq
  exact ⟨w.childDecl, w.parent_eq.trans (congrArg some hap), w.mem⟩

-- [proof->req~clafer-compile-groups~1]
theorem direct_child_of {n : Nat} {U : Type} (m : EffectiveCore n)
    (s : Configuration (Fin n) U) (p : Fin n) (x y : U) (dc : s.Child m p x y) :
    BendChildObjects m.family s p x y := by
  obtain ⟨c, hc, hmem⟩ := dc
  exact ⟨⟨p, BendAncestor.refl m.family p, c, hc, y, hmem⟩, rfl⟩

-- [proof->req~clafer-compile-groups~1]
theorem direct_child_correspondence {n : Nat} {U : Type} (m : EffectiveCore n)
    (s : Configuration (Fin n) U) (p : Fin n)
    (noInherited : ∀ a, Clafer.Semantics.Groups.Ancestor m.family p a → a ≠ p →
      ∀ c, m.family.parent c ≠ some a)
    (x y : U) :
    BendChildObjects m.family s p x y ↔ s.Child m p x y :=
  (bendChildObjects_iff m.family s p x y).trans
    (Clafer.Compile.Groups.direct_child_iff m s p noInherited x y)

/-! ### Empty-Inventory Specialization (`Semantics.empty_holds_to`/`of`) -/

theorem empty_children_bend {n : Nat} {U : Type} (m : EffectiveCore n)
    (s : Configuration (Fin n) U) (p : Fin n)
    (isEmpty : IsEmpty (BendChild m.family p)) (x y : U) :
    ¬ BendChildObjects m.family s p x y := by
  rintro ⟨w, _⟩
  exact isEmpty.false ⟨⟨w.ancDecl, w.ancPath⟩, w.childDecl, w.parent_eq⟩

/-- Batched zero-element isomorphism mirroring `Semantics.empty_batched_iso`. -/
def emptyBatchedIso {n : Nat} {U : Type} (m : EffectiveCore n)
    (s : Configuration (Fin n) U) (p : Fin n) (x : U)
    (isEmpty : IsEmpty (BendChild m.family p)) :
    ChildFiberFinIso m s p x 0 where
  relation _ _ := True
  forth len xs := by
    cases len with
    | zero => exact ⟨Fin.elim0, fun i => Fin.elim0 i⟩
    | succ q =>
      have w := xs 0
      exact (isEmpty.false ⟨⟨w.ancDecl, w.ancPath⟩, w.childDecl, w.parent_eq⟩).elim
  back len ys := by
    cases len with
    | zero => exact ⟨Fin.elim0, fun i => Fin.elim0 i⟩
    | succ q => exact nomatch ys 0
  source_eq _ _ _ := rfl
  target_eq _ _ _ := rfl
  same_out _ _ y₁ _ _ _ _ := nomatch y₁
  same_in _ _ y₁ _ _ _ _ := nomatch y₁

-- [proof->req~clafer-compile-groups~1]
theorem empty_holds_to {n : Nat} {U : Type} (m : EffectiveCore n)
    (s : Configuration (Fin n) U) (p : Fin n)
    (isEmpty : Copies 2 (IsEmpty (BendChild m.family p)))
    (holds : BendHolds m.family s p) :
    ∀ x, x ∈ s.head p → CountInRange (m.family.group p).effective.range 0 :=
  fun x hx =>
    finite_bounds_to m s p holds x 0
      (emptyBatchedIso m s p x isEmpty.1)
      (emptyBatchedIso m s p x isEmpty.2.1) hx

-- [proof->req~clafer-compile-groups~1]
theorem empty_holds_of {n : Nat} {U : Type} (m : EffectiveCore n)
    (s : Configuration (Fin n) U) (p : Fin n)
    (isEmpty : Copies 2 (IsEmpty (BendChild m.family p)))
    (cnts : ∀ x, x ∈ s.head p → CountInRange (m.family.group p).effective.range 0) :
    BendHolds m.family s p :=
  finite_bounds_of m s p fun x hx =>
    ⟨0, ⟨emptyBatchedIso m s p x isEmpty.1⟩,
     ⟨emptyBatchedIso m s p x isEmpty.2.1⟩, cnts x hx⟩

-- [proof->req~clafer-compile-groups~1]
theorem empty_holds_correspondence {n : Nat} {U : Type} (m : EffectiveCore n)
    (s : Configuration (Fin n) U) (p : Fin n)
    (isEmpty : IsEmpty (BendChild m.family p)) :
    BendHolds m.family s p ↔
      ∀ _x : s.head p, CountInRange (m.family.group p).effective.range 0 :=
  (bendHolds_iff m.family s p).trans
    (Clafer.Compile.Groups.empty_holds_iff m s p ((BendChild.isEmpty_iff m.family p).mp isEmpty))

/-! ### AST Group Descent & Descended Model Correspondence (`Semantics.descend_groups`, `Semantics.descended_model_to`/`of`) -/

section DescendedModel
variable {a : Clafer.AST} (i : Clafer.Compile.Input a) {U : Type}
variable (authored : DPGraph.Interpretation (Clafer.Constraints.signature i.constraint) (semanticGraph U))

-- [impl->req~clafer-compile-groups~1]
/-- Descended glued-group interpretation mirroring `Semantics.descend_groups`. -/
def descendGroupsBend (s : Configuration a.Occurrence U) :
    (Clafer.Compile.gluedGroups i).carrier ⥤q semanticGraph U :=
  Clafer.Compile.descendGroups i s

theorem descend_groups_reduct_correspondence (s : Configuration a.Occurrence U) :
    (Clafer.Compile.groupLabel i).comp (descendGroupsBend i s) =
      s.interpret (EffectiveCore.erase i) :=
  Clafer.Compile.descendGroups_reduct i s

-- [proof->req~clafer-compile-groups~1]
theorem generated_group_cert_to (s : Configuration a.Occurrence U)
    (p : Clafer.Compile.Groups.Id (Clafer.Compile.family i))
    (bct : BatchChildTyped (Clafer.Compile.family i) s p.val)
    (cert : BendCertificate (Clafer.Compile.family i) p
      ((Clafer.Compile.Groups.binding (Clafer.Compile.family i) p.val).comp
        (s.interpret (EffectiveCore.erase i)))) :
    BendHolds (Clafer.Compile.family i) s p.val :=
  cert_satisfies_to (EffectiveCore.erase i) s p bct cert

-- [proof->req~clafer-compile-groups~1]
theorem generated_group_of_bend (s : Configuration a.Occurrence U)
    (p : Clafer.Compile.Groups.Id (Clafer.Compile.family i))
    (bct : BatchChildTyped (Clafer.Compile.family i) s p.val)
    (holds : BendHolds (Clafer.Compile.family i) s p.val) :
    (Clafer.Compile.groupInterpretation i U authored).Satisfies
      (s.interpret (EffectiveCore.erase i)) (Clafer.Compile.generatedGroup i p) :=
  (bendRawMeaning_iff (Clafer.Compile.family i) p _).mp
    (raw_satisfies_of (EffectiveCore.erase i) s p bct holds)

-- [proof->req~clafer-compile-groups~1]
theorem glued_group_of_bend (s : Configuration a.Occurrence U)
    (m : (Clafer.Compile.gluedGroups i).carrier ⥤q semanticGraph U)
    (realizes : (Clafer.Compile.groupLabel i).comp m = s.interpret (EffectiveCore.erase i))
    (p : Clafer.Compile.Groups.Id (Clafer.Compile.family i))
    (bct : BatchChildTyped (Clafer.Compile.family i) s p.val)
    (holds : BendHolds (Clafer.Compile.family i) s p.val) :
    (Clafer.Compile.groupInterpretation i U authored).Satisfies m
      ((Clafer.Compile.generatedGroup i p).translate (Clafer.Compile.groupLabel i)) := by
  erw [DPGraph.Interpretation.satisfies_translate, realizes]
  exact generated_group_of_bend i authored s p bct holds

-- [proof->req~clafer-compile-groups~1]
theorem descended_group_of_bend (s : Configuration a.Occurrence U)
    (p : Clafer.Compile.Groups.Id (Clafer.Compile.family i))
    (bct : BatchChildTyped (Clafer.Compile.family i) s p.val)
    (holds : BendHolds (Clafer.Compile.family i) s p.val) :
    (Clafer.Compile.groupInterpretation i U authored).Satisfies (descendGroupsBend i s)
      ((Clafer.Compile.generatedGroup i p).translate (Clafer.Compile.groupLabel i)) :=
  glued_group_of_bend i authored s (descendGroupsBend i s)
    (descend_groups_reduct_correspondence i s) p bct holds

-- [proof->req~clafer-gluing-declarations~1]
-- [proof->req~clafer-compile-groups~1]
/-- Forward descended-model decomposition mirroring `Semantics.descended_model_to`. -/
theorem descended_model_to (s : Configuration a.Occurrence U)
    (hms : Copies 2 ((Clafer.Compile.groupInterpretation i U authored).IsModel
      (Clafer.Compile.gluedGroups i).toDPGraph (descendGroupsBend i s))) :
    (∀ q, (Clafer.Compile.groupInterpretation i U authored).Satisfies
      (s.interpret (EffectiveCore.erase i))
      (Clafer.Compile.promote i (Clafer.Compile.formula i q))) ∧
    (∀ p : Clafer.Compile.Groups.Id (Clafer.Compile.family i),
      (Clafer.Compile.groupInterpretation i U authored).Satisfies
        (s.interpret (EffectiveCore.erase i))
        (Clafer.Compile.generatedGroup i p)) := by
  have h := glued_model_to i (Clafer.Compile.groupInterpretation i U authored)
    (descendGroupsBend i s) hms
  rw [descend_groups_reduct_correspondence] at h
  exact h

-- [proof->req~clafer-gluing-declarations~1]
-- [proof->req~clafer-compile-groups~1]
/-- Backward descended-model assembly mirroring `Semantics.descended_model_of`
under per-group `BatchChildTyped` and `BendHolds`. -/
theorem descended_model_of (s : Configuration a.Occurrence U)
    (sat_orig : ∀ q, (Clafer.Compile.groupInterpretation i U authored).Satisfies
      (s.interpret (EffectiveCore.erase i))
      (Clafer.Compile.promote i (Clafer.Compile.formula i q)))
    (bcts : ∀ p : Clafer.Compile.Groups.Id (Clafer.Compile.family i),
      BatchChildTyped (Clafer.Compile.family i) s p.val)
    (holds_grp : ∀ p : Clafer.Compile.Groups.Id (Clafer.Compile.family i),
      BendHolds (Clafer.Compile.family i) s p.val) :
    (Clafer.Compile.groupInterpretation i U authored).IsModel
      (Clafer.Compile.gluedGroups i).toDPGraph (descendGroupsBend i s) := by
  apply glued_model_of i (Clafer.Compile.groupInterpretation i U authored) (descendGroupsBend i s)
  · intro q
    rw [descend_groups_reduct_correspondence]
    exact sat_orig q
  · intro p
    rw [descend_groups_reduct_correspondence]
    exact generated_group_of_bend i authored s p (bcts p) (holds_grp p)

-- [proof->req~clafer-gluing-declarations~1]
-- [proof->req~clafer-compile-groups~1]
theorem descended_model_correspondence (s : Configuration a.Occurrence U)
    (typed : s.Typed (EffectiveCore.erase i)) :
    (Clafer.Compile.groupInterpretation i U authored).IsModel
      (Clafer.Compile.gluedGroups i).toDPGraph (descendGroupsBend i s) ↔
      (∀ q, (Clafer.Compile.groupInterpretation i U authored).Satisfies
        (s.interpret (EffectiveCore.erase i))
        (Clafer.Compile.promote i (Clafer.Compile.formula i q))) ∧
      (∀ p : Clafer.Compile.Groups.Id (Clafer.Compile.family i),
        BendHolds (Clafer.Compile.family i) s p.val) := by
  erw [descendGroupsBend, Clafer.Compile.descended_model_iff i authored s typed]
  exact and_congr Iff.rfl (forall_congr' (fun p => (bendHolds_iff _ _ _).symm))

end DescendedModel

end Clafer.BendCompileGroups
