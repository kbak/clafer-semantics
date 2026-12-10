import Base
import ./Core.bend as Core
import ./Views.bend as Views
import ./Local.bend as Local
import ./Compatibility.bend as Compatibility
import ./Source.bend as Source
import ./Candidate.bend as Candidate
import ./Fixture.bend as Fixture
import ./Comparison.bend as Comparison
import ../structural_semantics/Core.bend as EffCore
import ../structural_semantics/Structural.bend as Structural
import ../structural_semantics/Interpret.bend as Interpret
import ../structural_semantics/Bridge.bend as Bridge
import ../compile_groups/Support.bend as GroupSupport
import ../syntax/Data.bend as Syntax
import ../syntax/Defaults.bend as Defaults
import ../syntax/Traversal.bend as Traversal
import ../validity/Occurrence.bend as Occurrence
import ../mcs_family/Family.bend as Family
import ../../DPGraph/ambient/Vertex.bend as Vertex
import ../../DPGraph/admitted/Pair.bend as Pair
import ../../DPGraph/interpretation/Dispatch.bend as Dispatch
import ../../DPGraph/multiplicity/Range.bend as Range
import ../../DPGraph/signature/Index.bend as Index
import ../../DPGraph/signature/Vocabulary.bend as Builtin
import ../../DPGraph/span/Span.bend as Raw
import ../../DPGraph/support/Core.bend as Key

# SoSyM §5.3.4–5, §5.5, §6.2.4–5 and Appendix 6 (D2/D4/D6):
# selected inherited realization core, contextual field views and restricted
# spans, local-bank model correspondence, guarded compatibility, single-site
# candidate gate, and executable observation agreement.

# ============================================================================
# Section 1: Selected Inherited Realization Core (Core.bend)
# ============================================================================

# [proof->req~clafer-inherited-realization~1]
law forget_ast:
  for +ast: Traversal.AST
  for +rf: Occurrence.At(ast)
  ({Core.eff(EffCore.entry_count(ast),Core.of_ast(ast,rf)) == EffCore.erase_code(ast,rf) :
    EffCore.Core<EffCore.entry_count(ast)>})

# [proof->req~clafer-inherited-realization~1]
law explicit_abstract_of_ast_at:
  for +ast: Traversal.AST
  for +rf: Occurrence.At(ast)
  for +c: Occurrence.At(ast)
  ({Core.explicit_abstract_at(EffCore.entry_count(ast),Core.of_ast(ast,rf),c) ==
    Syntax.authored_abstract(Occurrence.declaration(ast,c)) : Bool})

# [proof->req~clafer-inherited-realization~1]
law abstracts_generic_to:
  for +n: Nat
  for -U: Data
  for +m: Core.Core<n>
  for +s: Structural.Configuration<n,U>
  for abs: Core.Abstracts(n,U,m,s)
  (Core.AbstractsGeneric(n,U,m,s))

# [proof->req~clafer-inherited-realization~1]
law abstracts_generic_of:
  for +n: Nat
  for -U: Data
  for +m: Core.Core<n>
  for +s: Structural.Configuration<n,U>
  for gen: Core.AbstractsGeneric(n,U,m,s)
  (Core.Abstracts(n,U,m,s))

# [proof->req~clafer-inherited-realization~1]
law explicit_leaf_empty:
  for +n: Nat
  for -U: Data
  for +m: Core.Core<n>
  for +s: Structural.Configuration<n,U>
  for abs: Core.Abstracts(n,U,m,s)
  for +d: Index.At(n)
  for +hd: {Core.explicit_abstract_at(n,m,d) == True{} : Bool}
  for leaf: @+c: Index.At(n) -> {EffCore.row_super(n,Core.eff(n,m),c) == Some{d} : Maybe<&2,Index.At(n)>} -> Empty
  for +x: U
  for hx: Structural.InHead(n,U,s,d,x)
  (Empty)

# [proof->req~clafer-inherited-realization~1]
law ancestor_subset:
  for +n: Nat
  for -U: Data
  for +m: Core.Core<n>
  for +s: Structural.Configuration<n,U>
  for +q: Index.At(n)
  for +p: Index.At(n)
  for +path: GroupSupport.Ancestor<Index.At(n),EffCore.core_family(n,Core.eff(n,m)),q,p>
  for inhs: Structural.Copies(Core.ancestor_steps(n,m,q,p,path),Structural.Inherits(n,U,Core.eff(n,m),s))
  for +x: U
  for hx: Structural.InHead(n,U,s,q,x)
  (Structural.InHead(n,U,s,p,x))

# [proof->req~clafer-inherited-realization~1]
law reaches:
  for +n: Nat
  for -U: Data
  for +m: Core.Core<n>
  for +wf: EffCore.WellFormed<n,Core.eff(n,m)>
  for selected: Core.Selected(n,m)
  for +s: Structural.Configuration<n,U>
  for rooted: Structural.Rooted(n,U,Core.eff(n,m),s)
  for cov_tab: Core.ExplicitCoverTable(n,U,m,s)
  for ptab: Structural.ParentStepTable(n,U,Core.eff(n,m),s)
  for +x: U
  (Structural.Reaches<n,U,s,x>)

# ============================================================================
# Section 2: Contextual Field Views & Restricted Spans (Views.bend)
# ============================================================================

# [proof->req~clafer-inherited-realization~1]
law view_subset:
  for +n: Nat
  for -U: Data
  for -s: Structural.Configuration<n,U>
  for -f: Index.At(n)
  for -q: Index.At(n)
  for -x: U
  for v: Views.View<n,U,s,f,q,x>
  (Structural.InHead(n,U,s,f,x))

# [proof->req~clafer-inherited-realization~1]
law view_mono:
  for +n: Nat
  for -U: Data
  for +s: Structural.Configuration<n,U>
  for +f: Index.At(n)
  for +q: Index.At(n)
  for +p: Index.At(n)
  for h: @+y: U -> Structural.InHead(n,U,s,q,y) -> Structural.InHead(n,U,s,p,y)
  for -x: U
  for v: Views.View<n,U,s,f,q,x>
  (Views.View<n,U,s,f,p,x>)

# [proof->req~clafer-inherited-realization~1]
law same_parent_fiber_to:
  for +n: Nat
  for -U: Data
  for -s: Structural.Configuration<n,U>
  for -f: Index.At(n)
  for -q: Index.At(n)
  for -p: Index.At(n)
  for -x: U
  for -y: U
  for hp: Structural.InHead(n,U,s,p,x)
  for c: Views.Contains<n,U,s,f,q,x,y>
  (Views.Contains<n,U,s,f,p,x,y>)

# [proof->req~clafer-inherited-realization~1]
law same_parent_fiber_of:
  for +n: Nat
  for -U: Data
  for -s: Structural.Configuration<n,U>
  for -f: Index.At(n)
  for -q: Index.At(n)
  for -p: Index.At(n)
  for -x: U
  for -y: U
  for hq: Structural.InHead(n,U,s,q,x)
  for c: Views.Contains<n,U,s,f,p,x,y>
  (Views.Contains<n,U,s,f,q,x,y>)

# [proof->req~clafer-inherited-realization~1]
law disjoint_views:
  for +n: Nat
  for -U: Data
  for +m: Core.Core<n>
  for +s: Structural.Configuration<n,U>
  for parents: Structural.Parents(n,U,Core.eff(n,m),s)
  for +f: Index.At(n)
  for +p: Index.At(n)
  for +q: Index.At(n)
  for +r: Index.At(n)
  for +hf: {EffCore.row_parent(n,Core.eff(n,m),f) == Some{p} : Maybe<&2,Index.At(n)>}
  for disj: @+u: U -> Structural.InHead(n,U,s,q,u) -> Structural.InHead(n,U,s,r,u) -> Empty
  for +x: U
  for vq: Views.View<n,U,s,f,q,x>
  for vr: Views.View<n,U,s,f,r,x>
  (Empty)

# [proof->req~clafer-inherited-realization~1]
law view_cover:
  for +n: Nat
  for -U: Data
  for +m: Core.Core<n>
  for +s: Structural.Configuration<n,U>
  for typed: Structural.Typed(n,U,Core.eff(n,m),s)
  for parents: Structural.Parents(n,U,Core.eff(n,m),s)
  for +f: Index.At(n)
  for +p: Index.At(n)
  for +hf: {EffCore.row_parent(n,Core.eff(n,m),f) == Some{p} : Maybe<&2,Index.At(n)>}
  for -I: Data
  for -contexts: I -> Index.At(n)
  for cover: @+u: U -> Structural.InHead(n,U,s,p,u) -> (&j: I -> Structural.InHead(n,U,s,contexts(j),u))
  for +x: U
  for +hx: Structural.InHead(n,U,s,f,x)
  (&j: I -> Views.View<n,U,s,f,contexts(j),x>)

# [proof->req~clafer-inherited-realization~1]
law abstract_parent_cover:
  for +n: Nat
  for -U: Data
  for +m: Core.Core<n>
  for +s: Structural.Configuration<n,U>
  for typed: Structural.Typed(n,U,Core.eff(n,m),s)
  for parents: Structural.Parents(n,U,Core.eff(n,m),s)
  for abs: Core.Abstracts(n,U,m,s)
  for +f: Index.At(n)
  for +p: Index.At(n)
  for +hf: {EffCore.row_parent(n,Core.eff(n,m),f) == Some{p} : Maybe<&2,Index.At(n)>}
  for +hp: {Core.explicit_abstract_at(n,m,p) == True{} : Bool}
  for +x: U
  for +hx: Structural.InHead(n,U,s,f,x)
  (&q: Index.At(n) -> ({EffCore.row_super(n,Core.eff(n,m),q) == Some{p} : Maybe<&2,Index.At(n)>} & Views.View<n,U,s,f,q,x>))

# [proof->req~clafer-inherited-realization~1]
law constraint_on_subtype:
  for +n: Nat
  for -U: Data
  for +m: Core.Core<n>
  for +s: Structural.Configuration<n,U>
  for +q: Index.At(n)
  for +p: Index.At(n)
  for +path: GroupSupport.Ancestor<Index.At(n),EffCore.core_family(n,Core.eff(n,m)),q,p>
  for inhs: Structural.Copies(Core.ancestor_steps(n,m,q,p,path),Structural.Inherits(n,U,Core.eff(n,m),s))
  for -body: U -> Type
  for h: @+x: U -> Structural.InHead(n,U,s,p,x) -> body(x)
  for +x: U
  for hx: Structural.InHead(n,U,s,q,x)
  (body(x))

# [proof->req~clafer-inherited-realization~1]
law constraint_on_view:
  for +n: Nat
  for -U: Data
  for +s: Structural.Configuration<n,U>
  for +f: Index.At(n)
  for +q: Index.At(n)
  for -body: U -> Type
  for h: @+x: U -> Structural.InHead(n,U,s,f,x) -> body(x)
  for +x: U
  for hx: Views.View<n,U,s,f,q,x>
  (body(x))

# [proof->req~clafer-inherited-realization~1]
law context_parents:
  for +n: Nat
  for -U: Data
  for +m: Core.Core<n>
  for +s: Structural.Configuration<n,U>
  for parents: Structural.Parents(n,U,Core.eff(n,m),s)
  for +f: Index.At(n)
  for +p: Index.At(n)
  for +q: Index.At(n)
  for +hf: {EffCore.row_parent(n,Core.eff(n,m),f) == Some{p} : Maybe<&2,Index.At(n)>}
  for +x: U
  for hx: Views.View<n,U,s,f,q,x>
  (&y: U -> (Views.Contains<n,U,s,f,q,y,x> & (@+z: U -> Views.Contains<n,U,s,f,q,z,x> -> {z == y : U})))

# [proof->req~clafer-inherited-realization~1]
law context_references:
  for +n: Nat
  for -U: Data
  for +m: Core.Core<n>
  for +s: Structural.Configuration<n,U>
  for refs: Structural.References(n,U,Core.eff(n,m),s)
  for +f: Index.At(n)
  for +t: Index.At(n)
  for +q: Index.At(n)
  for +hf: {EffCore.row_target(n,Core.eff(n,m),f) == Some{t} : Maybe<&2,Index.At(n)>}
  for +x: U
  for +hx: Views.View<n,U,s,f,q,x>
  (&y: U -> (Views.Deref<n,U,s,f,q,x,y> & (@+z: U -> Views.Deref<n,U,s,f,q,x,z> -> {z == y : U})))

# [proof->req~clafer-inherited-realization~1]
law context_multiplicity:
  for +n: Nat
  for -U: Data
  for +m: Core.Core<n>
  for +s: Structural.Configuration<n,U>
  for mult: Structural.Multiplicities(n,U,Core.eff(n,m),s)
  for +f: Index.At(n)
  for +p: Index.At(n)
  for +q: Index.At(n)
  for +hf: {EffCore.row_parent(n,Core.eff(n,m),f) == Some{p} : Maybe<&2,Index.At(n)>}
  for +path: GroupSupport.Ancestor<Index.At(n),EffCore.core_family(n,Core.eff(n,m)),q,p>
  for inhs: Structural.Copies(Core.ancestor_steps(n,m,q,p,path),Structural.Inherits(n,U,Core.eff(n,m),s))
  for +x: U
  for +hx: Structural.InHead(n,U,s,q,x)
  (Range.InRange(Views.ViewContainsFiber<n,U,s,f,q,x>,U,
    Views.view_contains_fiber_key(n,U,s,f,q,x),EffCore.row_mult(n,Core.eff(n,m),f)))

# [proof->req~clafer-inherited-realization~1]
law deref_agrees:
  for +n: Nat
  for -U: Data
  for +m: Core.Core<n>
  for +s: Structural.Configuration<n,U>
  for refs: Structural.References(n,U,Core.eff(n,m),s)
  for +f: Index.At(n)
  for +q: Index.At(n)
  for +t: Index.At(n)
  for +hf: {EffCore.row_target(n,Core.eff(n,m),f) == Some{t} : Maybe<&2,Index.At(n)>}
  for +x: U
  for +y: U
  for +z: U
  for hv: Views.Deref<n,U,s,f,q,x,y>
  for hz: Structural.InDeref(n,U,s,f,x,z)
  ({y == z : U})

# [proof->req~clafer-inherited-realization~1]
law owner_agrees:
  for +n: Nat
  for -U: Data
  for +m: Core.Core<n>
  for +s: Structural.Configuration<n,U>
  for parents: Structural.Parents(n,U,Core.eff(n,m),s)
  for +f: Index.At(n)
  for +p: Index.At(n)
  for +hf: {EffCore.row_parent(n,Core.eff(n,m),f) == Some{p} : Maybe<&2,Index.At(n)>}
  for +x: U
  for +y: U
  for +z: U
  for hx: Structural.InHead(n,U,s,f,x)
  for hy: Structural.InContains(n,U,s,f,y,x)
  for hz: Structural.InContains(n,U,s,f,z,x)
  ({y == z : U})

# [proof->req~clafer-inherited-realization~1]
law child_view_to:
  for +n: Nat
  for -U: Data
  for +m: Core.Core<n>
  for +s: Structural.Configuration<n,U>
  for +q: Index.At(n)
  for +x: U
  for +y: U
  for hx: Structural.InHead(n,U,s,q,x)
  for ch: GroupSupport.ChildObjects(n,U,EffCore.core_family(n,Core.eff(n,m)),s,q,x,y)
  (&a: Index.At(n) ->
    (GroupSupport.Ancestor<Index.At(n),EffCore.core_family(n,Core.eff(n,m)),q,a> &
     (&f: Index.At(n) ->
       ({EffCore.row_parent(n,Core.eff(n,m),f) == Some{a} : Maybe<&2,Index.At(n)>} &
        Views.Contains<n,U,s,f,q,x,y>))))

# [proof->req~clafer-inherited-realization~1]
law child_view_of:
  for +n: Nat
  for -U: Data
  for +m: Core.Core<n>
  for +s: Structural.Configuration<n,U>
  for +q: Index.At(n)
  for +x: U
  for +y: U
  for ex: &a: Index.At(n) ->
    (GroupSupport.Ancestor<Index.At(n),EffCore.core_family(n,Core.eff(n,m)),q,a> &
     (&f: Index.At(n) ->
       ({EffCore.row_parent(n,Core.eff(n,m),f) == Some{a} : Maybe<&2,Index.At(n)>} &
        Views.Contains<n,U,s,f,q,x,y>)))
  (GroupSupport.ChildObjects(n,U,EffCore.core_family(n,Core.eff(n,m)),s,q,x,y))

# [proof->req~clafer-inherited-realization~1]
law view_inverse:
  for +n: Nat
  for -U: Data
  for +m: Core.Core<n>
  for +s: Structural.Configuration<n,U>
  for +f: Index.At(n)
  for +q: Index.At(n)
  (Dispatch.inverse(U,Views.view_inverse_packet(n,U,m,s,f,q)))

# [proof->req~clafer-inherited-realization~1]
law view_commutes:
  for +n: Nat
  for -U: Data
  for +m: Core.Core<n>
  for +s: Structural.Configuration<n,U>
  for +f: Index.At(n)
  for +q: Index.At(n)
  (Dispatch.commutation(U,Views.view_triangle_packet(n,U,m,s,f,q)))

# [proof->req~clafer-inherited-realization~1]
law head_links_injective:
  for +n: Nat
  for -U: Data
  for +m: Core.Core<n>
  for +s: Structural.Configuration<n,U>
  for +f: Index.At(n)
  for +q: Index.At(n)
  for +l1: Views.HeadViewLink<n,U,m,s,f,q>
  for +l2: Views.HeadViewLink<n,U,m,s,f,q>
  for same: Key.Same(
    Interpret.RestrictedLink<U,
      Structural.head_at(n,U,s,Interpret.parent_or_self(n,Core.eff(n,m),f)),
      Structural.head_at(n,U,s,f),Structural.contains_at(n,U,s,f)>,
    Pair.LinkPair<
      Vertex.Carrier(U,Structural.head_at(n,U,s,Interpret.parent_or_self(n,Core.eff(n,m),f))),
      Vertex.Carrier(U,Structural.head_at(n,U,s,f))>,
    Interpret.rel_key(U,
      Structural.head_at(n,U,s,Interpret.parent_or_self(n,Core.eff(n,m),f)),
      Structural.head_at(n,U,s,f),Structural.contains_at(n,U,s,f)),
    Views.head_view_link(n,U,m,s,f,q,l1),Views.head_view_link(n,U,m,s,f,q,l2))
  (Key.Same(Views.HeadViewLink<n,U,m,s,f,q>,
    Pair.LinkPair<
      Vertex.Carrier(U,Structural.head_at(n,U,s,Interpret.parent_or_self(n,Core.eff(n,m),f))),
      Vertex.Carrier(U,Structural.head_at(n,U,s,f))>,
    Views.head_view_key(n,U,m,s,f,q),l1,l2))

# [proof->req~clafer-inherited-realization~1]
law deref_links_injective:
  for +n: Nat
  for -U: Data
  for +m: Core.Core<n>
  for +s: Structural.Configuration<n,U>
  for +f: Index.At(n)
  for +q: Index.At(n)
  for +l1: Views.DerefViewLink<n,U,m,s,f,q>
  for +l2: Views.DerefViewLink<n,U,m,s,f,q>
  for same: Key.Same(
    Interpret.RestrictedLink<U,
      Structural.head_at(n,U,s,f),
      Structural.head_at(n,U,s,Interpret.target_or_self(n,Core.eff(n,m),f)),
      Structural.deref_at(n,U,s,f)>,
    Pair.LinkPair<
      Vertex.Carrier(U,Structural.head_at(n,U,s,f)),
      Vertex.Carrier(U,Structural.head_at(n,U,s,Interpret.target_or_self(n,Core.eff(n,m),f)))>,
    Interpret.rel_key(U,
      Structural.head_at(n,U,s,f),
      Structural.head_at(n,U,s,Interpret.target_or_self(n,Core.eff(n,m),f)),
      Structural.deref_at(n,U,s,f)),
    Views.deref_view_link(n,U,m,s,f,q,l1),Views.deref_view_link(n,U,m,s,f,q,l2))
  (Key.Same(Views.DerefViewLink<n,U,m,s,f,q>,
    Pair.LinkPair<
      Vertex.Carrier(U,Structural.head_at(n,U,s,f)),
      Vertex.Carrier(U,Structural.head_at(n,U,s,Interpret.target_or_self(n,Core.eff(n,m),f)))>,
    Views.deref_view_key(n,U,m,s,f,q),l1,l2))

# [proof->req~clafer-inherited-realization~1]
law target_links_injective:
  for +n: Nat
  for -U: Data
  for +m: Core.Core<n>
  for +s: Structural.Configuration<n,U>
  for +f: Index.At(n)
  for +q: Index.At(n)
  for +p1: Views.TargetViewLink(n,U,m,s,f,q)
  for +p2: Views.TargetViewLink(n,U,m,s,f,q)
  for same: Key.Same(Views.TargetOrigLink(n,U,m,s,f),Views.TargetKeyId(n,U,m,s,f),
    Views.target_orig_key(n,U,m,s,f),
    Views.target_view_link(n,U,m,s,f,q,p1),Views.target_view_link(n,U,m,s,f,q,p2))
  (Key.Same(Views.TargetViewLink(n,U,m,s,f,q),Views.TargetKeyId(n,U,m,s,f),
    Views.target_view_key(n,U,m,s,f,q),p1,p2))

# [proof->req~clafer-inherited-realization~1]
law head_view_relation_to:
  for +n: Nat
  for -U: Data
  for +m: Core.Core<n>
  for +s: Structural.Configuration<n,U>
  for +f: Index.At(n)
  for +q: Index.At(n)
  for +p_c: Vertex.Carrier(U,Structural.head_at(n,U,s,q))
  for +pu: U
  for +op: Interpret.CarrierOwned(U,Structural.head_at(n,U,s,q),p_c,pu)
  for +x_c: Vertex.Carrier(U,Views.view_vertex(n,U,s,f,q))
  for red: Raw.Red(Vertex.Carrier(U,Structural.head_at(n,U,s,q)),
    Vertex.Carrier(U,Views.view_vertex(n,U,s,f,q)),
    Views.HeadViewLink<n,U,m,s,f,q>,Views.head_view_span(n,U,m,s,f,q),p_c,x_c)
  (Structural.InContains(n,U,s,f,pu,Views.view_carrier_val(n,U,s,f,q,x_c)))

# [proof->req~clafer-inherited-realization~1]
law head_view_relation_of:
  for +n: Nat
  for -U: Data
  for +m: Core.Core<n>
  for +s: Structural.Configuration<n,U>
  for typed: Structural.Typed(n,U,Core.eff(n,m),s)
  for +f: Index.At(n)
  for +q: Index.At(n)
  for +p_c: Vertex.Carrier(U,Structural.head_at(n,U,s,q))
  for +pu: U
  for +op: Interpret.CarrierOwned(U,Structural.head_at(n,U,s,q),p_c,pu)
  for +x_c: Vertex.Carrier(U,Views.view_vertex(n,U,s,f,q))
  for +hcont: Structural.InContains(n,U,s,f,pu,Views.view_carrier_val(n,U,s,f,q,x_c))
  (Raw.Red(Vertex.Carrier(U,Structural.head_at(n,U,s,q)),
    Vertex.Carrier(U,Views.view_vertex(n,U,s,f,q)),
    Views.HeadViewLink<n,U,m,s,f,q>,Views.head_view_span(n,U,m,s,f,q),p_c,x_c))

# [proof->req~clafer-inherited-realization~1]
law deref_view_relation_to:
  for +n: Nat
  for -U: Data
  for +m: Core.Core<n>
  for +s: Structural.Configuration<n,U>
  for +f: Index.At(n)
  for +q: Index.At(n)
  for +x_c: Vertex.Carrier(U,Views.view_vertex(n,U,s,f,q))
  for +t_c: Vertex.Carrier(U,Structural.head_at(n,U,s,Interpret.target_or_self(n,Core.eff(n,m),f)))
  for +tu: U
  for +ot: Interpret.CarrierOwned(U,Structural.head_at(n,U,s,Interpret.target_or_self(n,Core.eff(n,m),f)),t_c,tu)
  for red: Raw.Red(Vertex.Carrier(U,Views.view_vertex(n,U,s,f,q)),
    Vertex.Carrier(U,Structural.head_at(n,U,s,Interpret.target_or_self(n,Core.eff(n,m),f))),
    Views.DerefViewLink<n,U,m,s,f,q>,Views.deref_view_span(n,U,m,s,f,q),x_c,t_c)
  (Structural.InDeref(n,U,s,f,Views.view_carrier_val(n,U,s,f,q,x_c),tu))

# [proof->req~clafer-inherited-realization~1]
law deref_view_relation_of:
  for +n: Nat
  for -U: Data
  for +m: Core.Core<n>
  for +s: Structural.Configuration<n,U>
  for +f: Index.At(n)
  for +q: Index.At(n)
  for +x_c: Vertex.Carrier(U,Views.view_vertex(n,U,s,f,q))
  for +t_c: Vertex.Carrier(U,Structural.head_at(n,U,s,Interpret.target_or_self(n,Core.eff(n,m),f)))
  for +tu: U
  for +ot: Interpret.CarrierOwned(U,Structural.head_at(n,U,s,Interpret.target_or_self(n,Core.eff(n,m),f)),t_c,tu)
  for +hderef: Structural.InDeref(n,U,s,f,Views.view_carrier_val(n,U,s,f,q,x_c),tu)
  (Raw.Red(Vertex.Carrier(U,Views.view_vertex(n,U,s,f,q)),
    Vertex.Carrier(U,Structural.head_at(n,U,s,Interpret.target_or_self(n,Core.eff(n,m),f))),
    Views.DerefViewLink<n,U,m,s,f,q>,Views.deref_view_span(n,U,m,s,f,q),x_c,t_c))

# ============================================================================
# Section 3: Local-Bank Model Correspondence (Local.bend)
# ============================================================================

# [proof->req~clafer-inherited-realization~1]
law local_model:
  for +n: Nat
  for -U: Data
  for +m: Core.Core<n>
  for +s: Structural.Configuration<n,U>
  for selected: Core.Selected(n,m)
  for typeds: Structural.Copies(3n,Structural.Typed(n,U,Core.eff(n,m),s))
  for adms: Structural.Copies(13n,Structural.Admitted(n,U,s))
  for locs: Structural.Copies(4n,Bridge.LocalConditions(n,U,Core.eff(n,m),s))
  for bch: Interpret.BatchContainsHeads(n,U,s)
  for bdt1: Interpret.BatchDerefTargets(n,U,Core.eff(n,m),s)
  for bdt2: Interpret.BatchDerefTargets(n,U,Core.eff(n,m),s)
  (Bridge.LocalIsModel(n,U,Core.eff(n,m),Interpret.interpret_code(n,U,Core.eff(n,m),s)))

# [proof->req~clafer-inherited-realization~1]
law local_model_to:
  for +n: Nat
  for -U: Data
  for +m: Core.Core<n>
  for +s: Structural.Configuration<n,U>
  for selected: Core.Selected(n,m)
  for typeds_main: Structural.Copies(5n,Structural.Typed(n,U,Core.eff(n,m),s))
  for typeds_p: Structural.Copies(12n,Structural.Typed(n,U,Core.eff(n,m),s))
  for typeds_r: Structural.Copies(12n,Structural.Typed(n,U,Core.eff(n,m),s))
  for adms: Structural.Copies(8n,Structural.Admitted(n,U,s))
  for bch: Interpret.BatchContainsHeads(n,U,s)
  for models_main: Structural.Copies(5n,Bridge.LocalIsModel(n,U,Core.eff(n,m),Interpret.interpret_code(n,U,Core.eff(n,m),s)))
  for models_p: Structural.Copies(6n,Bridge.LocalIsModel(n,U,Core.eff(n,m),Interpret.interpret_code(n,U,Core.eff(n,m),s)))
  for models_r: Structural.Copies(6n,Bridge.LocalIsModel(n,U,Core.eff(n,m),Interpret.interpret_code(n,U,Core.eff(n,m),s)))
  (Bridge.LocalConditions(n,U,Core.eff(n,m),s))

# ============================================================================
# Section 4: Guarded Supported Compatibility (Compatibility.bend)
# ============================================================================

# [proof->req~clafer-inherited-realization~1]
law strict_ancestor_abstract:
  for +n: Nat
  for +eff: EffCore.Core<n>
  for +sup: EffCore.Supported<n,eff>
  for +p: Index.At(n)
  for +a: Index.At(n)
  for path: GroupSupport.Ancestor<Index.At(n),EffCore.core_family(n,eff),p,a>
  for hne: {a == p : Index.At(n)} -> Empty
  ({EffCore.row_abstract(n,eff,a) == True{} : Bool})

# [proof->req~clafer-inherited-realization~1]
law guarded_flags:
  for +n: Nat
  for +m: Core.Core<n>
  for selected: Core.Selected(n,m)
  for +sup: EffCore.Supported<n,Core.eff(n,m)>
  for +d: Index.At(n)
  ({Core.explicit_abstract_at(n,m,d) == EffCore.row_abstract(n,Core.eff(n,m),d) : Bool})

# [proof->req~clafer-inherited-realization~1]
law guarded_groups_to:
  for +n: Nat
  for -U: Data
  for +m: Core.Core<n>
  for +s: Structural.Configuration<n,U>
  for +sup: EffCore.Supported<n,Core.eff(n,m)>
  for flags: @+d: Index.At(n) -> {Core.explicit_abstract_at(n,m,d) == EffCore.row_abstract(n,Core.eff(n,m),d) : Bool}
  for bounds: @+d: Index.At(n) ->
    {EffCore.group_at(n,Core.eff(n,m),d) ==
     Defaults.group_range(Syntax.effective_group(Family.group(Index.At(n),EffCore.row_at(n,Core.eff(n,m),d)))) :
     Builtin.Range}
  for grps: Core.Groups(n,U,m,s)
  (Structural.Groups(n,U,Core.eff(n,m),s))

# [proof->req~clafer-inherited-realization~1]
law guarded_groups_of:
  for +n: Nat
  for -U: Data
  for +m: Core.Core<n>
  for +s: Structural.Configuration<n,U>
  for +sup: EffCore.Supported<n,Core.eff(n,m)>
  for flags: @+d: Index.At(n) -> {Core.explicit_abstract_at(n,m,d) == EffCore.row_abstract(n,Core.eff(n,m),d) : Bool}
  for bounds: @+d: Index.At(n) ->
    {EffCore.group_at(n,Core.eff(n,m),d) ==
     Defaults.group_range(Syntax.effective_group(Family.group(Index.At(n),EffCore.row_at(n,Core.eff(n,m),d)))) :
     Builtin.Range}
  for grps: Structural.Groups(n,U,Core.eff(n,m),s)
  (Core.Groups(n,U,m,s))

# [proof->req~clafer-inherited-realization~1]
law guarded_compatibility_to:
  for +n: Nat
  for -U: Data
  for +m: Core.Core<n>
  for +s: Structural.Configuration<n,U>
  for +sup: EffCore.Supported<n,Core.eff(n,m)>
  for flags: @+d: Index.At(n) -> {Core.explicit_abstract_at(n,m,d) == EffCore.row_abstract(n,Core.eff(n,m),d) : Bool}
  for bounds: @+d: Index.At(n) ->
    {EffCore.group_at(n,Core.eff(n,m),d) ==
     Defaults.group_range(Syntax.effective_group(Family.group(Index.At(n),EffCore.row_at(n,Core.eff(n,m),d)))) :
     Builtin.Range}
  for sat: Core.Satisfies<n,U,m,s>
  (Structural.StructuralSatisfies<n,U,Core.eff(n,m),s>)

# [proof->req~clafer-inherited-realization~1]
law guarded_compatibility_of:
  for +n: Nat
  for -U: Data
  for +m: Core.Core<n>
  for +s: Structural.Configuration<n,U>
  for +sup: EffCore.Supported<n,Core.eff(n,m)>
  for flags: @+d: Index.At(n) -> {Core.explicit_abstract_at(n,m,d) == EffCore.row_abstract(n,Core.eff(n,m),d) : Bool}
  for bounds: @+d: Index.At(n) ->
    {EffCore.group_at(n,Core.eff(n,m),d) ==
     Defaults.group_range(Syntax.effective_group(Family.group(Index.At(n),EffCore.row_at(n,Core.eff(n,m),d)))) :
     Builtin.Range}
  for sat: Structural.StructuralSatisfies<n,U,Core.eff(n,m),s>
  (Core.Satisfies<n,U,m,s>)

# [proof->req~clafer-inherited-realization~1]
law supported_input_compatibility_to:
  for +ast: Traversal.AST
  for +rf: Occurrence.At(ast)
  for -U: Data
  for +s: Structural.Configuration<EffCore.entry_count(ast),U>
  for selected: Core.Selected(EffCore.entry_count(ast),Core.of_ast(ast,rf))
  for +sup: EffCore.Supported<EffCore.entry_count(ast),EffCore.erase_code(ast,rf)>
  for sat: Core.Satisfies<EffCore.entry_count(ast),U,Core.of_ast(ast,rf),s>
  (Structural.StructuralSatisfies<EffCore.entry_count(ast),U,EffCore.erase_code(ast,rf),s>)

# [proof->req~clafer-inherited-realization~1]
law supported_input_compatibility_of:
  for +ast: Traversal.AST
  for +rf: Occurrence.At(ast)
  for -U: Data
  for +s: Structural.Configuration<EffCore.entry_count(ast),U>
  for selected: Core.Selected(EffCore.entry_count(ast),Core.of_ast(ast,rf))
  for +sup: EffCore.Supported<EffCore.entry_count(ast),EffCore.erase_code(ast,rf)>
  for sat: Structural.StructuralSatisfies<EffCore.entry_count(ast),U,EffCore.erase_code(ast,rf),s>
  (Core.Satisfies<EffCore.entry_count(ast),U,Core.of_ast(ast,rf),s>)

# ============================================================================
# Section 5: Single-Site Candidate Gate & Executable Observations
# ============================================================================

# [proof->req~clafer-inherited-realization~1]
law candidate_selected_local_and_abstracts:
  (Bridge.LocalConditions(5n,Index.At(4n),Source.core(),Candidate.selected_config()) &
   Core.Abstracts(5n,Index.At(4n),Fixture.main_core(),Candidate.selected_config()))

# [proof->req~clafer-inherited-realization~1]
law candidate_selected_exact:
  (Core.Satisfies<5n,Index.At(4n),Fixture.main_core(),Candidate.selected_config()>)

# [itest->req~clafer-effective-core~1]
law observations:
  ({Comparison.main() == [1n,1n,1n,1n,1n,1n,0n,0n,1n,0n,1n,1n] : List<&2,Nat>})
