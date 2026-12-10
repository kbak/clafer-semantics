import Base
import ./Support.bend as Support
import ./Groups.bend as Groups
import ../structural_semantics/Core.bend as Core
import ../structural_semantics/Structural.bend as Structural
import ../structural_semantics/AbstractMultiplicity.bend as AbstractMultiplicity
import ../structural_semantics/Interpret.bend as Interpret
import ../structural_semantics/Bridge.bend as Bridge
import ../structural_semantics/Normalization.bend as Normalization
import ../compile_structure/Lookup.bend as Lookup
import ../compile_structure/Input.bend as CompileInput
import ../compile_structure/Family.bend as CompileFamily
import ../compile_structure/Labels.bend as CompileLabels
import ../compile_basic/Compile.bend as Compile
import ../syntax/Context.bend as Context
import ../syntax/Data.bend as Syntax
import ../syntax/Defaults.bend as Defaults
import ../syntax/Traversal.bend as Traversal
import ../validity/Occurrence.bend as Occurrence
import ../shape/Roles.bend as ShapeRoles
import ../shape/Slots.bend as Slots
import ../mcs_family/Reference.bend as FamilyRef
import ../mcs_family/Family.bend as Family
import ../mcs_family/Occurrence.bend as FamOcc
import ../mcs_family/Roles.bend as Roles
import ../mcs_formulas/Code.bend as BankCode
import ../mcs_gluing/Code.bend as Gluing
import ../../FormalCD/vocabulary/Extension.bend as Extension
import ../../FormalCD/vocabulary/Formula.bend as Formula
import ../../FormalCD/disciplines/FormulaSatisfaction.bend as FormulaSatisfaction
import ../../DPGraph/ambient/Vertex.bend as Vertex
import ../../DPGraph/ambient/Arrow.bend as Arrow
import ../../DPGraph/admitted/Pair.bend as Pair
import ../../DPGraph/admitted/Span.bend as Ends
import ../../DPGraph/interpretation/Concrete.bend as Concrete
import ../../DPGraph/interpretation/Packet.bend as Packet
import ../../DPGraph/interpretation/Witness.bend as Witness
import ../../DPGraph/isomorphism/Iso.bend as Iso
import ../../DPGraph/multiplicity/Batch.bend as Batch
import ../../DPGraph/multiplicity/BatchedIso.bend as BatchedIso
import ../../DPGraph/multiplicity/Embedding.bend as Embedding
import ../../DPGraph/multiplicity/Finite.bend as Finite
import ../../DPGraph/multiplicity/Range.bend as Range
import ../../DPGraph/restriction/Model.bend as Model
import ../../DPGraph/semantic/Diagram.bend as Diagram
import ../../DPGraph/semantic/Fixture.bend as Logic
import ../../DPGraph/semantic/Function.bend as Fn
import ../../DPGraph/semantic/Graph.bend as Graph
import ../../DPGraph/semantic/Semantics.bend as Semantics
import ../../DPGraph/signature/Index.bend as Index
import ../../DPGraph/signature/Vocabulary.bend as Builtin
import ../../DPGraph/span/Span.bend as Raw
import ../../DPGraph/support/Core.bend as Key

# SoSyM §4.2.1, §6.2.2, §6.2.5 and Appendix 3 / B.4 (Clafer.Compile.GroupSemantics):
# Group generation correspondence over Structural.Configuration<n,U>, finite
# cardinality reduction, direct-only and empty-inventory specializations,
# descended group models, and bidirectional satisfaction/model bridges.

# ============================================================================
# Section 1: Head Relation & Objects <-> ChildObjects over Core.Core<n>
# ============================================================================

def cast_pair_mem(-U: Data, -rel: Vertex.Code<Pair.LinkPair<U,U>>,
    -x1: U, -y1: U, -x2: U, -y2: U,
    ex: {x1 == x2 : U}, ey: {y1 == y2 : U},
    mem: Structural.Member<Pair.LinkPair<U,U>,rel,Pair.LinkPair{x1,y1}>) ->
    Structural.Member<Pair.LinkPair<U,U>,rel,Pair.LinkPair{x2,y2}>:
  %ex : Structural.Member<Pair.LinkPair<U,U>,rel,Pair.LinkPair{_,y2}>
  %ey : Structural.Member<Pair.LinkPair<U,U>,rel,Pair.LinkPair{x1,_}>
  mem

def cast_ambient_arrow_mem(-U: Data, -a1: Arrow.Code<U>, -a2: Arrow.Code<U>,
    -x: U, -y: U, ea: {a1 == a2 : Arrow.Code<U>},
    mem: Structural.Member<Pair.LinkPair<U,U>,Normalization.ambient_vertex(U,a1),Pair.LinkPair{x,y}>) ->
    Structural.Member<Pair.LinkPair<U,U>,Normalization.ambient_vertex(U,a2),Pair.LinkPair{x,y}>:
  %ea : Structural.Member<Pair.LinkPair<U,U>,Normalization.ambient_vertex(U,_),Pair.LinkPair{x,y}>
  mem

def al_lu(-U: Data, -arrow: Arrow.Code<U>, al: Normalization.AmbientLink<U,arrow>) -> U:
  match al:
    case Normalization.AmbientLink{lk,l0,r0,lu0,ru0,se0,te0,lo0,ro0}: lu0

def al_ru(-U: Data, -arrow: Arrow.Code<U>, al: Normalization.AmbientLink<U,arrow>) -> U:
  match al:
    case Normalization.AmbientLink{lk,l0,r0,lu0,ru0,se0,te0,lo0,ro0}: ru0

def al_lo(-U: Data, -arrow: Arrow.Code<U>, +al: Normalization.AmbientLink<U,arrow>) ->
    Interpret.CarrierOwned(U,Arrow.source(U,arrow),Normalization.al_left(U,arrow,al),al_lu(U,arrow,al)):
  match al:
    case Normalization.AmbientLink{lk,l0,r0,lu0,ru0,se0,te0,lo0,ro0}: lo0

def al_ro(-U: Data, -arrow: Arrow.Code<U>, +al: Normalization.AmbientLink<U,arrow>) ->
    Interpret.CarrierOwned(U,Arrow.target(U,arrow),Normalization.al_right(U,arrow,al),al_ru(U,arrow,al)):
  match al:
    case Normalization.AmbientLink{lk,l0,r0,lu0,ru0,se0,te0,lo0,ro0}: ro0

def al_pair_eq(-U: Data, -arrow: Arrow.Code<U>, +al: Normalization.AmbientLink<U,arrow>) ->
    {Pair.LinkPair{al_lu(U,arrow,al),al_ru(U,arrow,al)} == Normalization.ambient_pair(U,arrow,al) : Pair.LinkPair<U,U>}:
  match al:
    case Normalization.AmbientLink{lk,l0,r0,lu0,ru0,se0,te0,lo0,ro0}: {==}

def ambient_mem_owned_pair(-U: Data, +arrow: Arrow.Code<U>, +x: U, +y: U,
    +mem: Structural.Member<Pair.LinkPair<U,U>,Normalization.ambient_vertex(U,arrow),Pair.LinkPair{x,y}>) ->
    {Normalization.ambient_pair(U,arrow,
       Vertex.unbox(Normalization.AmbientLink<U,arrow>,
         Structural.member_elem(Pair.LinkPair<U,U>,Normalization.ambient_vertex(U,arrow),Pair.LinkPair{x,y},mem))) ==
     Pair.LinkPair{x,y} : Pair.LinkPair<U,U>}:
  Structural.member_owned(Pair.LinkPair<U,U>,Normalization.ambient_vertex(U,arrow),Pair.LinkPair{x,y},mem)

def head_arrow_mem_to_contains(+n: Nat, -U: Data, +m: Core.Core<n>, +s: Structural.Configuration<n,U>,
    +c: Index.At(n), +x: U, +y: U,
    +mem: Structural.Member<Pair.LinkPair<U,U>,
      Normalization.ambient_vertex(U,Interpret.head_arrow(n,U,m,s,c)),Pair.LinkPair{x,y}>) ->
    Structural.InContains(n,U,s,c,x,y):
  +src: Vertex.Code<U> = Structural.head_at(n,U,s,Interpret.parent_or_self(n,m,c))
  +dst: Vertex.Code<U> = Structural.head_at(n,U,s,c)
  +rel: Vertex.Code<Pair.LinkPair<U,U>> = Structural.contains_at(n,U,s,c)
  +arr: Arrow.Code<U> = Interpret.head_arrow(n,U,m,s,c)
  +bal: Vertex.Box<Normalization.AmbientLink<U,arr>> =
    Structural.member_elem(Pair.LinkPair<U,U>,Normalization.ambient_vertex(U,arr),Pair.LinkPair{x,y},mem)
  +al: Normalization.AmbientLink<U,arr> = Vertex.unbox(Normalization.AmbientLink<U,arr>,bal)
  +hpair_raw: {Normalization.ambient_pair(U,arr,al) == Pair.LinkPair{x,y} : Pair.LinkPair<U,U>} =
    ambient_mem_owned_pair(U,arr,x,y,mem)
  +lu: U = al_lu(U,arr,al)
  +ru: U = al_ru(U,arr,al)
  +hpair_eq: {Pair.LinkPair{lu,ru} == Pair.LinkPair{x,y} : Pair.LinkPair<U,U>} =
    Equal.trans(Pair.LinkPair<U,U>,Pair.LinkPair{lu,ru},Normalization.ambient_pair(U,arr,al),Pair.LinkPair{x,y},
      al_pair_eq(U,arr,al),hpair_raw)
  +brl: Vertex.Box<Interpret.RestrictedLink<U,src,dst,rel>> = Normalization.al_link(U,arr,al)
  +rl: Interpret.RestrictedLink<U,src,dst,rel> = Vertex.unbox(Interpret.RestrictedLink<U,src,dst,rel>,brl)
  +l: Vertex.Carrier(U,src) = Normalization.al_left(U,arr,al)
  +r: Vertex.Carrier(U,dst) = Normalization.al_right(U,arr,al)
  +a: Vertex.Carrier(U,src) = Interpret.rlink_left(U,src,dst,rel,rl)
  +b: Vertex.Carrier(U,dst) = Interpret.rlink_right(U,src,dst,rel,rl)
  +au: U = Normalization.rlink_au(U,src,dst,rel,rl)
  +bu: U = Normalization.rlink_bu(U,src,dst,rel,rl)
  +elu_x: {lu == x : U} =
    Equal.cong(Pair.LinkPair<U,U>,U,Pair.left(U,U),Pair.LinkPair{lu,ru},Pair.LinkPair{x,y},hpair_eq)
  +eru_y: {ru == y : U} =
    Equal.cong(Pair.LinkPair<U,U>,U,Pair.right(U,U),Pair.LinkPair{lu,ru},Pair.LinkPair{x,y},hpair_eq)
  +eau_lu: {au == lu : U} =
    Interpret.owned_same_u(U,src,a,l,au,lu,
      Equal.sym(Vertex.Carrier(U,src),l,a,Normalization.al_src_eq(U,arr,al)),
      Normalization.rlink_oa(U,src,dst,rel,rl),
      al_lo(U,arr,al))
  +ebu_ru: {bu == ru : U} =
    Interpret.owned_same_u(U,dst,b,r,bu,ru,
      Equal.sym(Vertex.Carrier(U,dst),r,b,Normalization.al_tgt_eq(U,arr,al)),
      Normalization.rlink_ob(U,src,dst,rel,rl),
      al_ro(U,arr,al))
  cast_pair_mem(U,rel,au,bu,x,y,
    Equal.trans(U,au,lu,x,eau_lu,elu_x),
    Equal.trans(U,bu,ru,y,ebu_ru,eru_y),
    Normalization.rlink_ir(U,src,dst,rel,rl))

def head_relation_to(+n: Nat, -U: Data, +m: Core.Core<n>, +s: Structural.Configuration<n,U>,
    +c: Index.At(n), +present: Slots.Enabled(FamilyRef.present(Index.At(n),Core.row_parent(n,m,c))),
    +x: U, +y: U,
    +e: FamOcc.MapId<Index.At(n),Core.core_family(n,m)>,
    +he: {e == FamOcc.Ordinary{c,Family.MapBox{Slots.HeadMap{present}}} : FamOcc.MapId<Index.At(n),Core.core_family(n,m)>},
    mem: Structural.Member<Pair.LinkPair<U,U>,
      Normalization.ambient_vertex(U,Interpret.interpret_edge(n,U,m,s,e)),Pair.LinkPair{x,y}>) ->
    Structural.InContains(n,U,s,c,x,y):
  head_arrow_mem_to_contains(n,U,m,s,c,x,y,
    cast_ambient_arrow_mem(U,
      Interpret.interpret_edge(n,U,m,s,e),
      Interpret.head_arrow(n,U,m,s,c),x,y,
      Equal.cong(FamOcc.MapId<Index.At(n),Core.core_family(n,m)>,Arrow.Code<U>,
        Interpret.interpret_edge(n,U,m,s),
        e,FamOcc.Ordinary{c,Family.MapBox{Slots.HeadMap{present}}},he),
      mem))

def parent_or_self_of_some(-C: Data, +c: C, +p: C, -opt: Maybe<&2,C>,
    hp: {opt == Some{p} : Maybe<&2,C>}) -> {FamilyRef.get(C,opt,c) == p : C}:
  Equal.cong(Maybe<&2,C>,C,o => FamilyRef.get(C,o,c),opt,Some{p},hp)

def cast_in_head(+n: Nat, -U: Data, +s: Structural.Configuration<n,U>,
    -d1: Index.At(n), -d2: Index.At(n), -u: U,
    ed: {d1 == d2 : Index.At(n)}, h: Structural.InHead(n,U,s,d1,u)) ->
    Structural.InHead(n,U,s,d2,u):
  %ed : Structural.InHead(n,U,s,_,u)
  h

def head_arrow_mem_of_parent_head(+n: Nat, -U: Data, +m: Core.Core<n>, +s: Structural.Configuration<n,U>,
    +c: Index.At(n), +x: U, +y: U,
    hx_ps: Structural.InHead(n,U,s,Interpret.parent_or_self(n,m,c),x),
    hy: Structural.InHead(n,U,s,c,y),
    hcont: Structural.InContains(n,U,s,c,x,y)) ->
    Structural.Member<Pair.LinkPair<U,U>,
      Normalization.ambient_vertex(U,Interpret.head_arrow(n,U,m,s,c)),Pair.LinkPair{x,y}>:
  match hx_ps:
    case Structural.Member{a,oa}:
      match hy:
        case Structural.Member{b,ob}:
          +src: Vertex.Code<U> = Structural.head_at(n,U,s,Interpret.parent_or_self(n,m,c))
          +dst: Vertex.Code<U> = Structural.head_at(n,U,s,c)
          +a: Vertex.Carrier(U,src) = a
          +b: Vertex.Carrier(U,dst) = b
          +coa: Interpret.CarrierOwned(U,src,a,x) = Interpret.owned_from_ambient(U,src,a,x,oa)
          +cob: Interpret.CarrierOwned(U,dst,b,y) = Interpret.owned_from_ambient(U,dst,b,y,ob)
          +rl: Interpret.RestrictedLink<U,src,dst,Structural.contains_at(n,U,s,c)> =
            Interpret.RestrictedLink{a,b,x,y,coa,cob,hcont}
          Structural.Member{
            Vertex.Box{Normalization.AmbientLink{Vertex.Box{rl},a,b,x,y,{==},{==},coa,cob}},
            {==}
          }

def head_arrow_mem_of_heads(+n: Nat, -U: Data, +m: Core.Core<n>, +s: Structural.Configuration<n,U>,
    +c: Index.At(n), +p: Index.At(n),
    +hp: {Core.row_parent(n,m,c) == Some{p} : Maybe<&2,Index.At(n)>},
    +x: U, +y: U,
    hx: Structural.InHead(n,U,s,p,x),
    hy: Structural.InHead(n,U,s,c,y),
    hcont: Structural.InContains(n,U,s,c,x,y)) ->
    Structural.Member<Pair.LinkPair<U,U>,
      Normalization.ambient_vertex(U,Interpret.head_arrow(n,U,m,s,c)),Pair.LinkPair{x,y}>:
  head_arrow_mem_of_parent_head(n,U,m,s,c,x,y,
    cast_in_head(n,U,s,p,Interpret.parent_or_self(n,m,c),x,
      Equal.sym(Index.At(n),Interpret.parent_or_self(n,m,c),p,
        parent_or_self_of_some(Index.At(n),c,p,Core.row_parent(n,m,c),hp)),hx),
    hy,hcont)

def head_relation_of_typed_res(+n: Nat, -U: Data, +m: Core.Core<n>, +s: Structural.Configuration<n,U>,
    +c: Index.At(n), +present: Slots.Enabled(FamilyRef.present(Index.At(n),Core.row_parent(n,m,c))),
    +x: U, +y: U,
    +e: FamOcc.MapId<Index.At(n),Core.core_family(n,m)>,
    +he: {e == FamOcc.Ordinary{c,Family.MapBox{Slots.HeadMap{present}}} : FamOcc.MapId<Index.At(n),Core.core_family(n,m)>},
    +hcont: Structural.InContains(n,U,s,c,x,y),
    tres: Structural.InHead(n,U,s,c,y) &
      (&p: Index.At(n) -> ({Core.row_parent(n,m,c) == Some{p} : Maybe<&2,Index.At(n)>} & Structural.InHead(n,U,s,p,x)))) ->
    Structural.Member<Pair.LinkPair<U,U>,
      Normalization.ambient_vertex(U,Interpret.interpret_edge(n,U,m,s,e)),Pair.LinkPair{x,y}>:
  match tres:
    case (hy,(p,(hp,hx))):
      cast_ambient_arrow_mem(U,
        Interpret.head_arrow(n,U,m,s,c),
        Interpret.interpret_edge(n,U,m,s,e),x,y,
        Equal.sym(Arrow.Code<U>,
          Interpret.interpret_edge(n,U,m,s,e),
          Interpret.head_arrow(n,U,m,s,c),
          Equal.cong(FamOcc.MapId<Index.At(n),Core.core_family(n,m)>,Arrow.Code<U>,
            Interpret.interpret_edge(n,U,m,s),
            e,FamOcc.Ordinary{c,Family.MapBox{Slots.HeadMap{present}}},he)),
        head_arrow_mem_of_heads(n,U,m,s,c,p,hp,x,y,hx,hy,hcont))

def head_relation_of(+n: Nat, -U: Data, +m: Core.Core<n>, +s: Structural.Configuration<n,U>,
    typed: Structural.Typed(n,U,m,s),
    +c: Index.At(n), +present: Slots.Enabled(FamilyRef.present(Index.At(n),Core.row_parent(n,m,c))),
    +x: U, +y: U,
    +e: FamOcc.MapId<Index.At(n),Core.core_family(n,m)>,
    +he: {e == FamOcc.Ordinary{c,Family.MapBox{Slots.HeadMap{present}}} : FamOcc.MapId<Index.At(n),Core.core_family(n,m)>},
    +hcont: Structural.InContains(n,U,s,c,x,y)) ->
    Structural.Member<Pair.LinkPair<U,U>,
      Normalization.ambient_vertex(U,Interpret.interpret_edge(n,U,m,s,e)),Pair.LinkPair{x,y}>:
  match typed:
    case (ct,dt):
      head_relation_of_typed_res(n,U,m,s,c,present,x,y,e,he,hcont,ct(c,x,y,hcont))

def core_group_diagram(+n: Nat, -U: Data, +m: Core.Core<n>, +s: Structural.Configuration<n,U>,
    +p: Index.At(n)) ->
    Graph.Code<Support.Vertex(Index.At(n),Core.core_family(n,m),p),
      Support.Edge<Index.At(n),Core.core_family(n,m),p>,
      Vertex.Code<U>,Arrow.Code<U>>:
  Graph.compose(
    Support.Vertex(Index.At(n),Core.core_family(n,m),p),
    Support.Edge<Index.At(n),Core.core_family(n,m),p>,
    Index.At(n),
    FamOcc.MapId<Index.At(n),Core.core_family(n,m)>,
    Vertex.Code<U>,Arrow.Code<U>,
    Support.binding_code(Index.At(n),Core.core_family(n,m),p),
    Interpret.interpret_code(n,U,m,s))

def core_group_head_edge_eq(+n: Nat, -U: Data, +m: Core.Core<n>, +s: Structural.Configuration<n,U>,
    +p: Index.At(n), +ch: Support.Child<Index.At(n),Core.core_family(n,m),p>) ->
    {Interpret.interpret_edge(n,U,m,s,
       Support.bound_edge(Index.At(n),Core.core_family(n,m),p,Support.HeadEdge{ch})) ==
     Interpret.head_arrow(n,U,m,s,Support.child_decl(Index.At(n),Core.core_family(n,m),p,ch)) : Arrow.Code<U>}:
  match ch:
    case Support.ChildNode{anc,c,pe}:
      {==}

def child_anc_to_witness(+n: Nat, -U: Data, +fam: Family.Code<Index.At(n)>,
    +s: Structural.Configuration<n,U>, +p: Index.At(n), +x: U,
    +anc: Support.Ancestors<Index.At(n),fam,p>, +c: Index.At(n),
    +pe: Family.ParentAt(Index.At(n),fam,c,Some{Support.anc_val(Index.At(n),fam,p,anc)}),
    +y: U, hcont: Structural.InContains(n,U,s,c,x,y)) ->
    Support.ChildObjectsFiber<n,U,fam,s,p,x>:
  match anc:
    case Support.AncNode{a,ha}:
      Support.ChildObjectWitness{a,ha,c,pe,y,hcont}

def child_anc_to_witness_key(+n: Nat, -U: Data, +fam: Family.Code<Index.At(n)>,
    +s: Structural.Configuration<n,U>, +p: Index.At(n), +x: U,
    +anc: Support.Ancestors<Index.At(n),fam,p>, +c: Index.At(n),
    +pe: Family.ParentAt(Index.At(n),fam,c,Some{Support.anc_val(Index.At(n),fam,p,anc)}),
    +y: U, +hcont: Structural.InContains(n,U,s,c,x,y)) ->
    {Support.child_objects_obj(n,U,fam,s,p,x,child_anc_to_witness(n,U,fam,s,p,x,anc,c,pe,y,hcont)) == y : U}:
  match anc:
    case Support.AncNode{a,ha}:
      {==}

def child_node_to_witness(+n: Nat, -U: Data, +fam: Family.Code<Index.At(n)>,
    +s: Structural.Configuration<n,U>, +p: Index.At(n), +x: U,
    +ch: Support.Child<Index.At(n),fam,p>, +y: U,
    hcont: Structural.InContains(n,U,s,Support.child_decl(Index.At(n),fam,p,ch),x,y)) ->
    Support.ChildObjectsFiber<n,U,fam,s,p,x>:
  match ch:
    case Support.ChildNode{anc,c,pe}:
      child_anc_to_witness(n,U,fam,s,p,x,anc,c,pe,y,hcont)

def child_node_to_witness_key(+n: Nat, -U: Data, +fam: Family.Code<Index.At(n)>,
    +s: Structural.Configuration<n,U>, +p: Index.At(n), +x: U,
    +ch: Support.Child<Index.At(n),fam,p>, +y: U,
    +hcont: Structural.InContains(n,U,s,Support.child_decl(Index.At(n),fam,p,ch),x,y)) ->
    {Support.child_objects_obj(n,U,fam,s,p,x,child_node_to_witness(n,U,fam,s,p,x,ch,y,hcont)) == y : U}:
  match ch:
    case Support.ChildNode{anc,c,pe}:
      child_anc_to_witness_key(n,U,fam,s,p,x,anc,c,pe,y,hcont)

def fn_at_same_out(-A: Data, -B: Data, +code: Fn.Code<A,B>, +x: A, +y1: B, +y2: B,
    h1: Support.FnAtData(A,B,code,x,y1),
    h2: Support.FnAtData(A,B,code,x,y2)) -> {y1 == y2 : B}:
  match code:
    case Fn.Code{f}:
      Equal.trans(B,y1,f(x),y2,h1,Equal.sym(B,y2,f(x),h2))

def objects_fiber_to_child_fiber_gen(+n: Nat, -U: Data, +m: Core.Core<n>, +s: Structural.Configuration<n,U>,
    +fam: Family.Code<Index.At(n)>, +p: Index.At(n),
    +d: Graph.Code<Support.Vertex(Index.At(n),fam,p),Support.Edge<Index.At(n),fam,p>,Vertex.Code<U>,Arrow.Code<U>>,
    head_eq: @+ch: Support.Child<Index.At(n),fam,p> ->
      Support.FnAtData(Support.Edge<Index.At(n),fam,p>,Arrow.Code<U>,
        Graph.edge_code(Support.Vertex(Index.At(n),fam,p),Support.Edge<Index.At(n),fam,p>,Vertex.Code<U>,Arrow.Code<U>,d),
        Support.HeadEdge{ch},
        Interpret.head_arrow(n,U,m,s,Support.child_decl(Index.At(n),fam,p,ch))),
    +x: U,
    w: Support.ObjectsFiber<Index.At(n),U,fam,p,d,x>) ->
    Support.ChildObjectsFiber<n,U,fam,s,p,x>:
  match w:
    case Support.ObjectsWitness{ch,y,arr,arr_at,mem}:
      +ch: Support.Child<Index.At(n),fam,p> = ch
      +c: Index.At(n) = Support.child_decl(Index.At(n),fam,p,ch)
      +y: U = y
      +arr: Arrow.Code<U> = arr
      +ea: {arr == Interpret.head_arrow(n,U,m,s,c) : Arrow.Code<U>} =
        fn_at_same_out(Support.Edge<Index.At(n),fam,p>,Arrow.Code<U>,
          Graph.edge_code(Support.Vertex(Index.At(n),fam,p),Support.Edge<Index.At(n),fam,p>,Vertex.Code<U>,Arrow.Code<U>,d),
          Support.HeadEdge{ch},arr,Interpret.head_arrow(n,U,m,s,c),
          arr_at,head_eq(ch))
      child_node_to_witness(n,U,fam,s,p,x,ch,y,
        head_arrow_mem_to_contains(n,U,m,s,c,x,y,
          cast_ambient_arrow_mem(U,arr,Interpret.head_arrow(n,U,m,s,c),x,y,ea,mem)))

def objects_fiber_to_child_fiber_gen_key(+n: Nat, -U: Data, +m: Core.Core<n>, +s: Structural.Configuration<n,U>,
    +fam: Family.Code<Index.At(n)>, +p: Index.At(n),
    +d: Graph.Code<Support.Vertex(Index.At(n),fam,p),Support.Edge<Index.At(n),fam,p>,Vertex.Code<U>,Arrow.Code<U>>,
    head_eq: @+ch: Support.Child<Index.At(n),fam,p> ->
      Support.FnAtData(Support.Edge<Index.At(n),fam,p>,Arrow.Code<U>,
        Graph.edge_code(Support.Vertex(Index.At(n),fam,p),Support.Edge<Index.At(n),fam,p>,Vertex.Code<U>,Arrow.Code<U>,d),
        Support.HeadEdge{ch},
        Interpret.head_arrow(n,U,m,s,Support.child_decl(Index.At(n),fam,p,ch))),
    +x: U,
    +w: Support.ObjectsFiber<Index.At(n),U,fam,p,d,x>) ->
    {Support.child_objects_obj(n,U,fam,s,p,x,
       objects_fiber_to_child_fiber_gen(n,U,m,s,fam,p,d,head_eq,x,w)) ==
     Support.objects_fiber_obj(Index.At(n),U,fam,p,d,x,w) : U}:
  match w:
    case Support.ObjectsWitness{ch,y,arr,arr_at,mem}:
      +ch: Support.Child<Index.At(n),fam,p> = ch
      +c: Index.At(n) = Support.child_decl(Index.At(n),fam,p,ch)
      +y: U = y
      +arr: Arrow.Code<U> = arr
      +ea: {arr == Interpret.head_arrow(n,U,m,s,c) : Arrow.Code<U>} =
        fn_at_same_out(Support.Edge<Index.At(n),fam,p>,Arrow.Code<U>,
          Graph.edge_code(Support.Vertex(Index.At(n),fam,p),Support.Edge<Index.At(n),fam,p>,Vertex.Code<U>,Arrow.Code<U>,d),
          Support.HeadEdge{ch},arr,Interpret.head_arrow(n,U,m,s,c),
          arr_at,head_eq(ch))
      child_node_to_witness_key(n,U,fam,s,p,x,ch,y,
        head_arrow_mem_to_contains(n,U,m,s,c,x,y,
          cast_ambient_arrow_mem(U,arr,Interpret.head_arrow(n,U,m,s,c),x,y,ea,mem)))

def core_group_head_fn_at(+n: Nat, -U: Data, +m: Core.Core<n>, +s: Structural.Configuration<n,U>,
    +p: Index.At(n), +ch: Support.Child<Index.At(n),Core.core_family(n,m),p>) ->
    Support.FnAtData(Support.Edge<Index.At(n),Core.core_family(n,m),p>,Arrow.Code<U>,
      Graph.edge_code(Support.Vertex(Index.At(n),Core.core_family(n,m),p),
        Support.Edge<Index.At(n),Core.core_family(n,m),p>,
        Vertex.Code<U>,Arrow.Code<U>,
        core_group_diagram(n,U,m,s,p)),
      Support.HeadEdge{ch},
      Interpret.head_arrow(n,U,m,s,Support.child_decl(Index.At(n),Core.core_family(n,m),p,ch))):
  Equal.sym(Arrow.Code<U>,
    Interpret.interpret_edge(n,U,m,s,Support.bound_edge(Index.At(n),Core.core_family(n,m),p,Support.HeadEdge{ch})),
    Interpret.head_arrow(n,U,m,s,Support.child_decl(Index.At(n),Core.core_family(n,m),p,ch)),
    core_group_head_edge_eq(n,U,m,s,p,ch))

def objects_fiber_to_child_fiber(+n: Nat, -U: Data, +m: Core.Core<n>, +s: Structural.Configuration<n,U>,
    +p: Index.At(n), +x: U,
    +w: Support.ObjectsFiber<Index.At(n),U,Core.core_family(n,m),p,core_group_diagram(n,U,m,s,p),x>) ->
    Support.ChildObjectsFiber<n,U,Core.core_family(n,m),s,p,x>:
  objects_fiber_to_child_fiber_gen(n,U,m,s,Core.core_family(n,m),p,
    core_group_diagram(n,U,m,s,p),
    ch => core_group_head_fn_at(n,U,m,s,p,ch),
    x,w)

def objects_fiber_to_child_fiber_key(+n: Nat, -U: Data, +m: Core.Core<n>, +s: Structural.Configuration<n,U>,
    +p: Index.At(n), +x: U,
    +w: Support.ObjectsFiber<Index.At(n),U,Core.core_family(n,m),p,core_group_diagram(n,U,m,s,p),x>) ->
    {Support.child_objects_obj(n,U,Core.core_family(n,m),s,p,x,
       objects_fiber_to_child_fiber(n,U,m,s,p,x,w)) ==
     Support.objects_fiber_obj(Index.At(n),U,Core.core_family(n,m),p,core_group_diagram(n,U,m,s,p),x,w) : U}:
  objects_fiber_to_child_fiber_gen_key(n,U,m,s,Core.core_family(n,m),p,
    core_group_diagram(n,U,m,s,p),
    ch => core_group_head_fn_at(n,U,m,s,p,ch),
    x,w)

def objects_interpret_to(+n: Nat, -U: Data, +m: Core.Core<n>, +s: Structural.Configuration<n,U>,
    +p: Index.At(n), +x: U, +y: U,
    obj: Support.Objects(Index.At(n),U,Core.core_family(n,m),p,core_group_diagram(n,U,m,s,p),x,y)) ->
    Support.ChildObjects(n,U,Core.core_family(n,m),s,p,x,y):
  match obj:
    case (w,hw):
      +w: Support.ObjectsFiber<Index.At(n),U,Core.core_family(n,m),p,core_group_diagram(n,U,m,s,p),x> = w
      (objects_fiber_to_child_fiber(n,U,m,s,p,x,w),
       Equal.trans(U,
         Support.child_objects_obj(n,U,Core.core_family(n,m),s,p,x,objects_fiber_to_child_fiber(n,U,m,s,p,x,w)),
         Support.objects_fiber_obj(Index.At(n),U,Core.core_family(n,m),p,core_group_diagram(n,U,m,s,p),x,w),
         y,
         objects_fiber_to_child_fiber_key(n,U,m,s,p,x,w),
         hw))

def some_idx_inj(-n: Nat, +a: Index.At(n), +b: Index.At(n),
    h: {Some{a} == Some{b} : Maybe<&2,Index.At(n)>}) -> {a == b : Index.At(n)}:
  Equal.cong(Maybe<&2,Index.At(n)>,Index.At(n),o => FamilyRef.get(Index.At(n),o,a),Some{a},Some{b},h)

def child_witness_anc(-n: Nat, -U: Data, -fam: Family.Code<Index.At(n)>,
    -s: Structural.Configuration<n,U>, -p: Index.At(n), -x: U,
    w: Support.ChildObjectsFiber<n,U,fam,s,p,x>) -> Index.At(n):
  match w:
    case Support.ChildObjectWitness{a,ha,c,pe,y,hcont}: a

def child_witness_decl(-n: Nat, -U: Data, -fam: Family.Code<Index.At(n)>,
    -s: Structural.Configuration<n,U>, -p: Index.At(n), -x: U,
    w: Support.ChildObjectsFiber<n,U,fam,s,p,x>) -> Index.At(n):
  match w:
    case Support.ChildObjectWitness{a,ha,c,pe,y,hcont}: c

def child_fiber_to_objects_fiber_heads(+n: Nat, -U: Data, +m: Core.Core<n>, +s: Structural.Configuration<n,U>,
    +p: Index.At(n), +x: U,
    +w: Support.ChildObjectsFiber<n,U,Core.core_family(n,m),s,p,x>,
    hx_a: Structural.InHead(n,U,s,child_witness_anc(n,U,Core.core_family(n,m),s,p,x,w),x),
    hy_c: Structural.InHead(n,U,s,child_witness_decl(n,U,Core.core_family(n,m),s,p,x,w),
      Support.child_objects_obj(n,U,Core.core_family(n,m),s,p,x,w))) ->
    Support.ObjectsFiber<Index.At(n),U,Core.core_family(n,m),p,core_group_diagram(n,U,m,s,p),x>:
  match w:
    case Support.ChildObjectWitness{a,ha,c,pe,y,hcont}:
      +c: Index.At(n) = c
      Support.ObjectsWitness{
        Support.ChildNode{Support.AncNode{a,ha},c,pe},
        y,
        Interpret.head_arrow(n,U,m,s,c),
        {==},
        head_arrow_mem_of_heads(n,U,m,s,c,a,pe,x,y,hx_a,hy_c,hcont)
      }

def child_fiber_heads_of_typed_res(+n: Nat, -U: Data, +m: Core.Core<n>, +s: Structural.Configuration<n,U>,
    +a: Index.At(n), +c: Index.At(n),
    +pe: {Core.row_parent(n,m,c) == Some{a} : Maybe<&2,Index.At(n)>},
    +x: U, +y: U,
    tres: Structural.InHead(n,U,s,c,y) &
      (&p0: Index.At(n) -> ({Core.row_parent(n,m,c) == Some{p0} : Maybe<&2,Index.At(n)>} & Structural.InHead(n,U,s,p0,x)))) ->
    Pair.LinkPair<Structural.InHead(n,U,s,a,x),Structural.InHead(n,U,s,c,y)>:
  match tres:
    case (hy,(p0,(hp0,hx0))):
      +p0: Index.At(n) = p0
      +ep: {p0 == a : Index.At(n)} =
        some_idx_inj(n,p0,a,
          Equal.trans(Maybe<&2,Index.At(n)>,Some{p0},Core.row_parent(n,m,c),Some{a},
            Equal.sym(Maybe<&2,Index.At(n)>,Core.row_parent(n,m,c),Some{p0},hp0),pe))
      Pair.LinkPair{cast_in_head(n,U,s,p0,a,x,ep,hx0),hy}

def objects_interpret_of_pair(+n: Nat, -U: Data, +m: Core.Core<n>, +s: Structural.Configuration<n,U>,
    +p: Index.At(n), +x: U, +y: U,
    +a: Index.At(n), +ha: Support.Ancestor<Index.At(n),Core.core_family(n,m),p,a>,
    +c: Index.At(n), +pe: {Core.row_parent(n,m,c) == Some{a} : Maybe<&2,Index.At(n)>},
    +y0: U, +hcont: Structural.InContains(n,U,s,c,x,y0),
    +hy0: {y0 == y : U},
    heads: Pair.LinkPair<Structural.InHead(n,U,s,a,x),Structural.InHead(n,U,s,c,y0)>) ->
    Support.Objects(Index.At(n),U,Core.core_family(n,m),p,core_group_diagram(n,U,m,s,p),x,y):
  match heads:
    case Pair.LinkPair{hx_a,hy_c}:
      (Support.ObjectsWitness{
         Support.ChildNode{Support.AncNode{a,ha},c,pe},
         y0,
         Interpret.head_arrow(n,U,m,s,c),
         {==},
         head_arrow_mem_of_heads(n,U,m,s,c,a,pe,x,y0,hx_a,hy_c,hcont)},
       hy0)

def objects_interpret_of(+n: Nat, -U: Data, +m: Core.Core<n>, +s: Structural.Configuration<n,U>,
    typed: Structural.Typed(n,U,m,s),
    +p: Index.At(n), +x: U, +y: U,
    ch: Support.ChildObjects(n,U,Core.core_family(n,m),s,p,x,y)) ->
    Support.Objects(Index.At(n),U,Core.core_family(n,m),p,core_group_diagram(n,U,m,s,p),x,y):
  match typed:
    case (ct,dt):
      match ch:
        case (Support.ChildObjectWitness{a,ha,c,pe,y0,hcont},hy0):
          +a: Index.At(n) = a
          +c: Index.At(n) = c
          +y0: U = y0
          +pe: {Core.row_parent(n,m,c) == Some{a} : Maybe<&2,Index.At(n)>} = pe
          +hcont: Structural.InContains(n,U,s,c,x,y0) = hcont
          objects_interpret_of_pair(n,U,m,s,p,x,y,a,ha,c,pe,y0,hcont,hy0,
            child_fiber_heads_of_typed_res(n,U,m,s,a,c,pe,x,y0,ct(c,x,y0,hcont)))

# ============================================================================
# Section 2: Batch Child Typedness, Group Satisfaction Bridge & Certificate
# ============================================================================

def ChildTypedVec(+n: Nat, -U: Data, +fam: Family.Code<Index.At(n)>,
    +s: Structural.Configuration<n,U>, +p: Index.At(n), -x: U,
    len: Nat, ws: Finite.Vec(Support.ChildObjectsFiber<n,U,fam,s,p,x>,len)) -> Data:
  match len:
    case 0n: Unit
    case 1n+q:
      match ws:
        case Finite.Cell{w,wt}:
          Finite.Cell<
            Pair.LinkPair<
              Structural.InHead(n,U,s,child_witness_anc(n,U,fam,s,p,x,w),x),
              Structural.InHead(n,U,s,child_witness_decl(n,U,fam,s,p,x,w),Support.child_objects_obj(n,U,fam,s,p,x,w))>,
            ChildTypedVec(n,U,fam,s,p,x,q,wt)>

def BatchChildTyped(+n: Nat, -U: Data, +fam: Family.Code<Index.At(n)>,
    +s: Structural.Configuration<n,U>, +p: Index.At(n)) -> Type:
  @+x: U -> @+len: Nat -> @+ws: Finite.Vec(Support.ChildObjectsFiber<n,U,fam,s,p,x>,len) ->
    ChildTypedVec(n,U,fam,s,p,x,len,ws)

def single_child_typed(+n: Nat, -U: Data, +m: Core.Core<n>, +s: Structural.Configuration<n,U>,
    typed: Structural.Typed(n,U,m,s), +p: Index.At(n), +x: U,
    +w: Support.ChildObjectsFiber<n,U,Core.core_family(n,m),s,p,x>) ->
    ChildTypedVec(n,U,Core.core_family(n,m),s,p,x,1n,Finite.Cell{w,Unit{}}):
  match typed:
    case (ct,dt):
      match w:
        case Support.ChildObjectWitness{a,ha,c,pe,y0,hcont}:
          +a: Index.At(n) = a
          +c: Index.At(n) = c
          +y0: U = y0
          +pe: {Core.row_parent(n,m,c) == Some{a} : Maybe<&2,Index.At(n)>} = pe
          +hcont: Structural.InContains(n,U,s,c,x,y0) = hcont
          Finite.Cell{
            child_fiber_heads_of_typed_res(n,U,m,s,a,c,pe,x,y0,ct(c,x,y0,hcont)),
            Unit{}
          }

def obj_to_child_code(+n: Nat, -U: Data, +m: Core.Core<n>, +s: Structural.Configuration<n,U>,
    +p: Index.At(n), +x: U) ->
    Iso.Code<
      Support.ObjectsFiber<Index.At(n),U,Core.core_family(n,m),p,core_group_diagram(n,U,m,s,p),x>,
      Support.ChildObjectsFiber<n,U,Core.core_family(n,m),s,p,x>>:
  Iso.Code{w => cw =>
    {Support.objects_fiber_obj(Index.At(n),U,Core.core_family(n,m),p,core_group_diagram(n,U,m,s,p),x,w) ==
     Support.child_objects_obj(n,U,Core.core_family(n,m),s,p,x,cw) : U}}

def obj_to_child_batch_step(+n: Nat, -U: Data, +m: Core.Core<n>, +s: Structural.Configuration<n,U>,
    +p: Index.At(n), +x: U, +q: Nat,
    +w: Support.ObjectsFiber<Index.At(n),U,Core.core_family(n,m),p,core_group_diagram(n,U,m,s,p),x>,
    +wt: Finite.Vec(Support.ObjectsFiber<Index.At(n),U,Core.core_family(n,m),p,core_group_diagram(n,U,m,s,p),x>,q),
    rec: Batch.ForwardAt(Unit,Unit,
      Support.ObjectsFiber<Index.At(n),U,Core.core_family(n,m),p,core_group_diagram(n,U,m,s,p),x>,
      Support.ChildObjectsFiber<n,U,Core.core_family(n,m),s,p,x>,
      Embedding.point(Support.ObjectsFiber<Index.At(n),U,Core.core_family(n,m),p,core_group_diagram(n,U,m,s,p),x>),
      Embedding.point(Support.ChildObjectsFiber<n,U,Core.core_family(n,m),s,p,x>),
      obj_to_child_code(n,U,m,s,p,x),q,wt)) ->
    Batch.ForwardAt(Unit,Unit,
      Support.ObjectsFiber<Index.At(n),U,Core.core_family(n,m),p,core_group_diagram(n,U,m,s,p),x>,
      Support.ChildObjectsFiber<n,U,Core.core_family(n,m),s,p,x>,
      Embedding.point(Support.ObjectsFiber<Index.At(n),U,Core.core_family(n,m),p,core_group_diagram(n,U,m,s,p),x>),
      Embedding.point(Support.ChildObjectsFiber<n,U,Core.core_family(n,m),s,p,x>),
      obj_to_child_code(n,U,m,s,p,x),1n+q,Finite.Cell{w,wt}):
  match rec:
    case (+ys,rels):
      +cw: Support.ChildObjectsFiber<n,U,Core.core_family(n,m),s,p,x> = objects_fiber_to_child_fiber(n,U,m,s,p,x,w)
      (Finite.Cell{cw,ys},
       Finite.Cell{
         Iso.Rel{
           Iso.Witness{Equal.sym(U,
             Support.child_objects_obj(n,U,Core.core_family(n,m),s,p,x,cw),
             Support.objects_fiber_obj(Index.At(n),U,Core.core_family(n,m),p,core_group_diagram(n,U,m,s,p),x,w),
             objects_fiber_to_child_fiber_key(n,U,m,s,p,x,w))},
           Ends.Ends{{==},{==}}},
         rels})

def obj_to_child_batch(+n: Nat, -U: Data, +m: Core.Core<n>, +s: Structural.Configuration<n,U>,
    +p: Index.At(n), +x: U, +len: Nat,
    +ws: Finite.Vec(Support.ObjectsFiber<Index.At(n),U,Core.core_family(n,m),p,core_group_diagram(n,U,m,s,p),x>,len)) ->
    Batch.ForwardAt(Unit,Unit,
      Support.ObjectsFiber<Index.At(n),U,Core.core_family(n,m),p,core_group_diagram(n,U,m,s,p),x>,
      Support.ChildObjectsFiber<n,U,Core.core_family(n,m),s,p,x>,
      Embedding.point(Support.ObjectsFiber<Index.At(n),U,Core.core_family(n,m),p,core_group_diagram(n,U,m,s,p),x>),
      Embedding.point(Support.ChildObjectsFiber<n,U,Core.core_family(n,m),s,p,x>),
      obj_to_child_code(n,U,m,s,p,x),len,ws):
  match len:
    case 0n: (Unit{},Unit{})
    case 1n+q:
      match ws:
        case Finite.Cell{w,wt}:
          obj_to_child_batch_step(n,U,m,s,p,x,q,w,wt,obj_to_child_batch(n,U,m,s,p,x,q,wt))

def fn_cross_eq(-H: Data, -K: Data, -U: Data, fh: Fn.Code<H,U>, fk: Fn.Code<K,U>, -a: H, -b: K) -> Data:
  match fh:
    case Fn.Code{ffh}:
      match fk:
        case Fn.Code{ffk}:
          {ffh(a) == ffk(b) : U}

def same_key_rel_out(-H: Data, -K: Data, -U: Data, +fh: Fn.Code<H,U>, +fk: Fn.Code<K,U>,
    +x1: H, +x2: H, +y1: K, +y2: K,
    same: Key.Same(H,U,fh,x1,x2),
    r1: Iso.Rel<Unit,Unit,H,K,Embedding.point(H),Embedding.point(K),
      Iso.Code{a => b => fn_cross_eq(H,K,U,fh,fk,a,b)},x1,y1>,
    r2: Iso.Rel<Unit,Unit,H,K,Embedding.point(H),Embedding.point(K),
      Iso.Code{a => b => fn_cross_eq(H,K,U,fh,fk,a,b)},x2,y2>) ->
    Key.Same(K,U,fk,y1,y2):
  match fh:
    case Fn.Code{ffh}:
      match fk:
        case Fn.Code{ffk}:
          match r1:
            case Iso.Rel{Iso.Witness{e1},ends1}:
              match r2:
                case Iso.Rel{Iso.Witness{e2},ends2}:
                  Equal.trans(U,ffk(y1),ffh(x1),ffk(y2),
                    Equal.sym(U,ffh(x1),ffk(y1),e1),
                    Equal.trans(U,ffh(x1),ffh(x2),ffk(y2),same,e2))

def same_key_rel_into(-H: Data, -K: Data, -U: Data, +fh: Fn.Code<H,U>, +fk: Fn.Code<K,U>,
    +x1: H, +x2: H, +y1: K, +y2: K,
    same: Key.Same(K,U,fk,y1,y2),
    r1: Iso.Rel<Unit,Unit,H,K,Embedding.point(H),Embedding.point(K),
      Iso.Code{a => b => fn_cross_eq(H,K,U,fh,fk,a,b)},x1,y1>,
    r2: Iso.Rel<Unit,Unit,H,K,Embedding.point(H),Embedding.point(K),
      Iso.Code{a => b => fn_cross_eq(H,K,U,fh,fk,a,b)},x2,y2>) ->
    Key.Same(H,U,fh,x1,x2):
  match fh:
    case Fn.Code{ffh}:
      match fk:
        case Fn.Code{ffk}:
          match r1:
            case Iso.Rel{Iso.Witness{e1},ends1}:
              match r2:
                case Iso.Rel{Iso.Witness{e2},ends2}:
                  Equal.trans(U,ffh(x1),ffk(y1),ffh(x2),e1,
                    Equal.trans(U,ffk(y1),ffk(y2),ffh(x2),same,
                      Equal.sym(U,ffh(x2),ffk(y2),e2)))

def obj_to_child_embedding(+n: Nat, -U: Data, +m: Core.Core<n>, +s: Structural.Configuration<n,U>,
    +p: Index.At(n), +x: U) ->
    Embedding.Embedding<
      Support.ObjectsFiber<Index.At(n),U,Core.core_family(n,m),p,core_group_diagram(n,U,m,s,p),x>,
      Support.ChildObjectsFiber<n,U,Core.core_family(n,m),s,p,x>,
      U,U,
      Support.objects_fiber_key(Index.At(n),U,Core.core_family(n,m),p,core_group_diagram(n,U,m,s,p),x),
      Support.child_objects_key(n,U,Core.core_family(n,m),s,p,x)>:
  Embedding.Embedding{
    obj_to_child_code(n,U,m,s,p,x),
    len => ws => obj_to_child_batch(n,U,m,s,p,x,len,ws),
    x1 => x2 => y1 => y2 => same => r1 => r2 =>
      same_key_rel_out(
        Support.ObjectsFiber<Index.At(n),U,Core.core_family(n,m),p,core_group_diagram(n,U,m,s,p),x>,
        Support.ChildObjectsFiber<n,U,Core.core_family(n,m),s,p,x>,
        U,
        Support.objects_fiber_key(Index.At(n),U,Core.core_family(n,m),p,core_group_diagram(n,U,m,s,p),x),
        Support.child_objects_key(n,U,Core.core_family(n,m),s,p,x),
        x1,x2,y1,y2,same,r1,r2),
    x1 => x2 => y1 => y2 => same => r1 => r2 =>
      same_key_rel_into(
        Support.ObjectsFiber<Index.At(n),U,Core.core_family(n,m),p,core_group_diagram(n,U,m,s,p),x>,
        Support.ChildObjectsFiber<n,U,Core.core_family(n,m),s,p,x>,
        U,
        Support.objects_fiber_key(Index.At(n),U,Core.core_family(n,m),p,core_group_diagram(n,U,m,s,p),x),
        Support.child_objects_key(n,U,Core.core_family(n,m),s,p,x),
        x1,x2,y1,y2,same,r1,r2)
  }

def child_to_obj_code(+n: Nat, -U: Data, +m: Core.Core<n>, +s: Structural.Configuration<n,U>,
    +p: Index.At(n), +x: U) ->
    Iso.Code<
      Support.ChildObjectsFiber<n,U,Core.core_family(n,m),s,p,x>,
      Support.ObjectsFiber<Index.At(n),U,Core.core_family(n,m),p,core_group_diagram(n,U,m,s,p),x>>:
  Iso.Code{cw => w =>
    {Support.child_objects_obj(n,U,Core.core_family(n,m),s,p,x,cw) ==
     Support.objects_fiber_obj(Index.At(n),U,Core.core_family(n,m),p,core_group_diagram(n,U,m,s,p),x,w) : U}}

def child_fiber_to_objects_fiber_key(+n: Nat, -U: Data, +m: Core.Core<n>, +s: Structural.Configuration<n,U>,
    +p: Index.At(n), +x: U,
    +w: Support.ChildObjectsFiber<n,U,Core.core_family(n,m),s,p,x>,
    +hx_a: Structural.InHead(n,U,s,child_witness_anc(n,U,Core.core_family(n,m),s,p,x,w),x),
    +hy_c: Structural.InHead(n,U,s,child_witness_decl(n,U,Core.core_family(n,m),s,p,x,w),
      Support.child_objects_obj(n,U,Core.core_family(n,m),s,p,x,w))) ->
    {Support.child_objects_obj(n,U,Core.core_family(n,m),s,p,x,w) ==
     Support.objects_fiber_obj(Index.At(n),U,Core.core_family(n,m),p,core_group_diagram(n,U,m,s,p),x,
       child_fiber_to_objects_fiber_heads(n,U,m,s,p,x,w,hx_a,hy_c)) : U}:
  match w:
    case Support.ChildObjectWitness{a,ha,c,pe,y,hcont}:
      {==}

def child_to_obj_batch_step(+n: Nat, -U: Data, +m: Core.Core<n>, +s: Structural.Configuration<n,U>,
    +p: Index.At(n), +x: U, +q: Nat,
    +w: Support.ChildObjectsFiber<n,U,Core.core_family(n,m),s,p,x>,
    +wt: Finite.Vec(Support.ChildObjectsFiber<n,U,Core.core_family(n,m),s,p,x>,q),
    +hx_a: Structural.InHead(n,U,s,child_witness_anc(n,U,Core.core_family(n,m),s,p,x,w),x),
    +hy_c: Structural.InHead(n,U,s,child_witness_decl(n,U,Core.core_family(n,m),s,p,x,w),
      Support.child_objects_obj(n,U,Core.core_family(n,m),s,p,x,w)),
    rec: Batch.ForwardAt(Unit,Unit,
      Support.ChildObjectsFiber<n,U,Core.core_family(n,m),s,p,x>,
      Support.ObjectsFiber<Index.At(n),U,Core.core_family(n,m),p,core_group_diagram(n,U,m,s,p),x>,
      Embedding.point(Support.ChildObjectsFiber<n,U,Core.core_family(n,m),s,p,x>),
      Embedding.point(Support.ObjectsFiber<Index.At(n),U,Core.core_family(n,m),p,core_group_diagram(n,U,m,s,p),x>),
      child_to_obj_code(n,U,m,s,p,x),q,wt)) ->
    Batch.ForwardAt(Unit,Unit,
      Support.ChildObjectsFiber<n,U,Core.core_family(n,m),s,p,x>,
      Support.ObjectsFiber<Index.At(n),U,Core.core_family(n,m),p,core_group_diagram(n,U,m,s,p),x>,
      Embedding.point(Support.ChildObjectsFiber<n,U,Core.core_family(n,m),s,p,x>),
      Embedding.point(Support.ObjectsFiber<Index.At(n),U,Core.core_family(n,m),p,core_group_diagram(n,U,m,s,p),x>),
      child_to_obj_code(n,U,m,s,p,x),1n+q,Finite.Cell{w,wt}):
  match rec:
    case (+ys,rels):
      +ow: Support.ObjectsFiber<Index.At(n),U,Core.core_family(n,m),p,core_group_diagram(n,U,m,s,p),x> =
        child_fiber_to_objects_fiber_heads(n,U,m,s,p,x,w,hx_a,hy_c)
      (Finite.Cell{ow,ys},
       Finite.Cell{
         Iso.Rel{
           Iso.Witness{child_fiber_to_objects_fiber_key(n,U,m,s,p,x,w,hx_a,hy_c)},
           Ends.Ends{{==},{==}}},
         rels})

def child_to_obj_batch(+n: Nat, -U: Data, +m: Core.Core<n>, +s: Structural.Configuration<n,U>,
    +p: Index.At(n), +x: U, +len: Nat,
    +ws: Finite.Vec(Support.ChildObjectsFiber<n,U,Core.core_family(n,m),s,p,x>,len),
    +tvec: ChildTypedVec(n,U,Core.core_family(n,m),s,p,x,len,ws)) ->
    Batch.ForwardAt(Unit,Unit,
      Support.ChildObjectsFiber<n,U,Core.core_family(n,m),s,p,x>,
      Support.ObjectsFiber<Index.At(n),U,Core.core_family(n,m),p,core_group_diagram(n,U,m,s,p),x>,
      Embedding.point(Support.ChildObjectsFiber<n,U,Core.core_family(n,m),s,p,x>),
      Embedding.point(Support.ObjectsFiber<Index.At(n),U,Core.core_family(n,m),p,core_group_diagram(n,U,m,s,p),x>),
      child_to_obj_code(n,U,m,s,p,x),len,ws):
  match len:
    case 0n: (Unit{},Unit{})
    case 1n+q:
      match ws:
        case Finite.Cell{w,wt}:
          match tvec:
            case Finite.Cell{Pair.LinkPair{hx_a,hy_c},tt}:
              child_to_obj_batch_step(n,U,m,s,p,x,q,w,wt,hx_a,hy_c,
                child_to_obj_batch(n,U,m,s,p,x,q,wt,tt))

def child_to_obj_embedding(+n: Nat, -U: Data, +m: Core.Core<n>, +s: Structural.Configuration<n,U>,
    +p: Index.At(n), +x: U,
    bct_x: @+len: Nat -> @+ws: Finite.Vec(Support.ChildObjectsFiber<n,U,Core.core_family(n,m),s,p,x>,len) ->
      ChildTypedVec(n,U,Core.core_family(n,m),s,p,x,len,ws)) ->
    Embedding.Embedding<
      Support.ChildObjectsFiber<n,U,Core.core_family(n,m),s,p,x>,
      Support.ObjectsFiber<Index.At(n),U,Core.core_family(n,m),p,core_group_diagram(n,U,m,s,p),x>,
      U,U,
      Support.child_objects_key(n,U,Core.core_family(n,m),s,p,x),
      Support.objects_fiber_key(Index.At(n),U,Core.core_family(n,m),p,core_group_diagram(n,U,m,s,p),x)>:
  Embedding.Embedding{
    child_to_obj_code(n,U,m,s,p,x),
    len => ws => child_to_obj_batch(n,U,m,s,p,x,len,ws,bct_x(len,ws)),
    x1 => x2 => y1 => y2 => same => r1 => r2 =>
      same_key_rel_out(
        Support.ChildObjectsFiber<n,U,Core.core_family(n,m),s,p,x>,
        Support.ObjectsFiber<Index.At(n),U,Core.core_family(n,m),p,core_group_diagram(n,U,m,s,p),x>,
        U,
        Support.child_objects_key(n,U,Core.core_family(n,m),s,p,x),
        Support.objects_fiber_key(Index.At(n),U,Core.core_family(n,m),p,core_group_diagram(n,U,m,s,p),x),
        x1,x2,y1,y2,same,r1,r2),
    x1 => x2 => y1 => y2 => same => r1 => r2 =>
      same_key_rel_into(
        Support.ChildObjectsFiber<n,U,Core.core_family(n,m),s,p,x>,
        Support.ObjectsFiber<Index.At(n),U,Core.core_family(n,m),p,core_group_diagram(n,U,m,s,p),x>,
        U,
        Support.child_objects_key(n,U,Core.core_family(n,m),s,p,x),
        Support.objects_fiber_key(Index.At(n),U,Core.core_family(n,m),p,core_group_diagram(n,U,m,s,p),x),
        x1,x2,y1,y2,same,r1,r2)
  }

def raw_satisfies_to_box(+n: Nat, -U: Data, +m: Core.Core<n>, +s: Structural.Configuration<n,U>,
    +p: Index.At(n), +x: U,
    bct_x: @+len: Nat -> @+ws: Finite.Vec(Support.ChildObjectsFiber<n,U,Core.core_family(n,m),s,p,x>,len) ->
      ChildTypedVec(n,U,Core.core_family(n,m),s,p,x,len,ws),
    gbox: Support.GroupInRange(Index.At(n),
      Support.ObjectsFiber<Index.At(n),U,Core.core_family(n,m),p,core_group_diagram(n,U,m,s,p),x>,
      U,Core.core_family(n,m),p,
      Support.objects_fiber_key(Index.At(n),U,Core.core_family(n,m),p,core_group_diagram(n,U,m,s,p),x))) ->
    Support.GroupInRange(Index.At(n),
      Support.ChildObjectsFiber<n,U,Core.core_family(n,m),s,p,x>,
      U,Core.core_family(n,m),p,
      Support.child_objects_key(n,U,Core.core_family(n,m),s,p,x)):
  match gbox:
    case Support.GroupRangeBox{bounds}:
      Support.GroupRangeBox{
        Range.transport(
          Support.ObjectsFiber<Index.At(n),U,Core.core_family(n,m),p,core_group_diagram(n,U,m,s,p),x>,
          Support.ChildObjectsFiber<n,U,Core.core_family(n,m),s,p,x>,
          U,U,
          Support.objects_fiber_key(Index.At(n),U,Core.core_family(n,m),p,core_group_diagram(n,U,m,s,p),x),
          Support.child_objects_key(n,U,Core.core_family(n,m),s,p,x),
          Defaults.group_range(Syntax.effective_group(Family.group(Index.At(n),Core.row_at(n,m,p)))),
          obj_to_child_embedding(n,U,m,s,p,x),
          child_to_obj_embedding(n,U,m,s,p,x,bct_x),
          bounds)
      }

# [proof->req~clafer-compile-groups~1]
def raw_satisfies_to(+n: Nat, -U: Data, +m: Core.Core<n>, +s: Structural.Configuration<n,U>,
    +gid: Support.Id<Index.At(n),Core.core_family(n,m)>,
    bct: BatchChildTyped(n,U,Core.core_family(n,m),s,Support.id_val(Index.At(n),Core.core_family(n,m),gid)),
    raw: Support.raw_meaning(Index.At(n),U,Core.core_family(n,m),gid,
      core_group_diagram(n,U,m,s,Support.id_val(Index.At(n),Core.core_family(n,m),gid)))) ->
    Support.Holds(n,U,Core.core_family(n,m),s,Support.id_val(Index.At(n),Core.core_family(n,m),gid)):
  +p: Index.At(n) = Support.id_val(Index.At(n),Core.core_family(n,m),gid)
  x => hx =>
    raw_satisfies_to_box(n,U,m,s,p,x,bct(x),
      raw(x,Support.ContextWitness{Structural.head_at(n,U,s,p),{==},hx}))

def raw_satisfies_of_box(+n: Nat, -U: Data, +m: Core.Core<n>, +s: Structural.Configuration<n,U>,
    +p: Index.At(n), +x: U,
    bct_x: @+len: Nat -> @+ws: Finite.Vec(Support.ChildObjectsFiber<n,U,Core.core_family(n,m),s,p,x>,len) ->
      ChildTypedVec(n,U,Core.core_family(n,m),s,p,x,len,ws),
    gbox: Support.GroupInRange(Index.At(n),
      Support.ChildObjectsFiber<n,U,Core.core_family(n,m),s,p,x>,
      U,Core.core_family(n,m),p,
      Support.child_objects_key(n,U,Core.core_family(n,m),s,p,x))) ->
    Support.GroupInRange(Index.At(n),
      Support.ObjectsFiber<Index.At(n),U,Core.core_family(n,m),p,core_group_diagram(n,U,m,s,p),x>,
      U,Core.core_family(n,m),p,
      Support.objects_fiber_key(Index.At(n),U,Core.core_family(n,m),p,core_group_diagram(n,U,m,s,p),x)):
  match gbox:
    case Support.GroupRangeBox{bounds}:
      Support.GroupRangeBox{
        Range.transport(
          Support.ChildObjectsFiber<n,U,Core.core_family(n,m),s,p,x>,
          Support.ObjectsFiber<Index.At(n),U,Core.core_family(n,m),p,core_group_diagram(n,U,m,s,p),x>,
          U,U,
          Support.child_objects_key(n,U,Core.core_family(n,m),s,p,x),
          Support.objects_fiber_key(Index.At(n),U,Core.core_family(n,m),p,core_group_diagram(n,U,m,s,p),x),
          Defaults.group_range(Syntax.effective_group(Family.group(Index.At(n),Core.row_at(n,m,p)))),
          child_to_obj_embedding(n,U,m,s,p,x,bct_x),
          obj_to_child_embedding(n,U,m,s,p,x),
          bounds)
      }

def cast_vertex_member_early(-U: Data, -v1: Vertex.Code<U>, -v2: Vertex.Code<U>, -x: U,
    eq: {v1 == v2 : Vertex.Code<U>}, mem: Structural.Member<U,v1,x>) -> Structural.Member<U,v2,x>:
  %eq : Structural.Member<U,_,x>
  mem

def context_mem_to_vtx_gen(-C: Data, -U: Data, +family: Family.Code<C>, +p: C,
    +d: Graph.Code<Support.Vertex(C,family,p),Support.Edge<C,family,p>,Vertex.Code<U>,Arrow.Code<U>>,
    +target_vtx: Vertex.Code<U>,
    +ctx_at: Support.FnAtData(Support.Vertex(C,family,p),Vertex.Code<U>,
      Graph.vertex_code(Support.Vertex(C,family,p),Support.Edge<C,family,p>,Vertex.Code<U>,Arrow.Code<U>,d),
      Support.context(C,family,p),target_vtx),
    +x: U,
    cm: Support.ContextMember<C,U,family,p,d,x>) ->
    Structural.Member<U,target_vtx,x>:
  match cm:
    case Support.ContextWitness{vtx,vtx_at,mem}:
      cast_vertex_member_early(U,vtx,target_vtx,x,
        fn_at_same_out(Support.Vertex(C,family,p),Vertex.Code<U>,
          Graph.vertex_code(Support.Vertex(C,family,p),Support.Edge<C,family,p>,Vertex.Code<U>,Arrow.Code<U>,d),
          Support.context(C,family,p),vtx,target_vtx,vtx_at,ctx_at),
        mem)

def core_context_mem_to_in_head(+n: Nat, -U: Data, +m: Core.Core<n>, +s: Structural.Configuration<n,U>,
    +p: Index.At(n), +x: U,
    +cm: Support.ContextMember<Index.At(n),U,Core.core_family(n,m),p,core_group_diagram(n,U,m,s,p),x>) ->
    Structural.InHead(n,U,s,p,x):
  context_mem_to_vtx_gen(Index.At(n),U,Core.core_family(n,m),p,
    core_group_diagram(n,U,m,s,p),
    Structural.head_at(n,U,s,p),
    {==},x,cm)

# [proof->req~clafer-compile-groups~1]
def raw_satisfies_of(+n: Nat, -U: Data, +m: Core.Core<n>, +s: Structural.Configuration<n,U>,
    +gid: Support.Id<Index.At(n),Core.core_family(n,m)>,
    bct: BatchChildTyped(n,U,Core.core_family(n,m),s,Support.id_val(Index.At(n),Core.core_family(n,m),gid)),
    holds: Support.Holds(n,U,Core.core_family(n,m),s,Support.id_val(Index.At(n),Core.core_family(n,m),gid))) ->
    Support.raw_meaning(Index.At(n),U,Core.core_family(n,m),gid,
      core_group_diagram(n,U,m,s,Support.id_val(Index.At(n),Core.core_family(n,m),gid))):
  +p: Index.At(n) = Support.id_val(Index.At(n),Core.core_family(n,m),gid)
  x => cm =>
    raw_satisfies_of_box(n,U,m,s,p,x,bct(x),holds(x,core_context_mem_to_in_head(n,U,m,s,p,x,cm)))

# [proof->req~clafer-compile-groups~1]
def satisfies_of(+n: Nat, -U: Data, +m: Core.Core<n>, +s: Structural.Configuration<n,U>,
    +gid: Support.Id<Index.At(n),Core.core_family(n,m)>,
    bct: BatchChildTyped(n,U,Core.core_family(n,m),s,Support.id_val(Index.At(n),Core.core_family(n,m),gid)),
    holds: Support.Holds(n,U,Core.core_family(n,m),s,Support.id_val(Index.At(n),Core.core_family(n,m),gid))) ->
    Semantics.CodeSatisfies(
      Support.Id<Index.At(n),Core.core_family(n,m)>,
      Support.id_vertices(Index.At(n),Core.core_family(n,m)),
      Support.id_edges(Index.At(n),Core.core_family(n,m)),
      Index.At(n),
      FamOcc.MapId<Index.At(n),Core.core_family(n,m)>,
      Vertex.Code<U>,Arrow.Code<U>,
      Support.meaning(Index.At(n),U,Core.core_family(n,m)),
      gid,
      Support.binding_code(Index.At(n),Core.core_family(n,m),Support.id_val(Index.At(n),Core.core_family(n,m),gid)),
      Interpret.interpret_code(n,U,m,s)):
  Support.introduce_meaning(Index.At(n),U,Core.core_family(n,m),gid,
    core_group_diagram(n,U,m,s,Support.id_val(Index.At(n),Core.core_family(n,m),gid)),
    raw_satisfies_of(n,U,m,s,gid,bct,holds))

# Batch-capable head-arrow equality resource protocol (Certificate, matching FormalCD/vc/Extraction.bend).
def CtxVertexSame(-C: Data, -U: Data, -family: Family.Code<C>, -p: C,
    d1: Graph.Code<Support.Vertex(C,family,p),Support.Edge<C,family,p>,Vertex.Code<U>,Arrow.Code<U>>,
    d2: Graph.Code<Support.Vertex(C,family,p),Support.Edge<C,family,p>,Vertex.Code<U>,Arrow.Code<U>>) -> Data:
  match d1:
    case Graph.Code{Fn.Code{dv1},de1}:
      match d2:
        case Graph.Code{Fn.Code{dv2},de2}:
          {dv1(Support.context(C,family,p)) == dv2(Support.context(C,family,p)) : Vertex.Code<U>}

def HeadEdgeArrowSame(-C: Data, -U: Data, -family: Family.Code<C>, -p: C,
    d1: Graph.Code<Support.Vertex(C,family,p),Support.Edge<C,family,p>,Vertex.Code<U>,Arrow.Code<U>>,
    d2: Graph.Code<Support.Vertex(C,family,p),Support.Edge<C,family,p>,Vertex.Code<U>,Arrow.Code<U>>,
    -c: Support.Child<C,family,p>) -> Data:
  match d1:
    case Graph.Code{dv1,Fn.Code{de1}}:
      match d2:
        case Graph.Code{dv2,Fn.Code{de2}}:
          {de1(Support.HeadEdge{c}) == de2(Support.HeadEdge{c}) : Arrow.Code<U>}

def HeadArrowEqVec(-C: Data, -U: Data, +family: Family.Code<C>, +p: C,
    +d1: Graph.Code<Support.Vertex(C,family,p),Support.Edge<C,family,p>,Vertex.Code<U>,Arrow.Code<U>>,
    +d2: Graph.Code<Support.Vertex(C,family,p),Support.Edge<C,family,p>,Vertex.Code<U>,Arrow.Code<U>>,
    len: Nat, cs: Finite.Vec(Support.Child<C,family,p>,len)) -> Data:
  match len:
    case 0n: Unit
    case 1n+q:
      match cs:
        case Finite.Cell{c,ct}:
          Finite.Cell<
            HeadEdgeArrowSame(C,U,family,p,d1,d2,c),
            HeadArrowEqVec(C,U,family,p,d1,d2,q,ct)>

def HeadSame(-C: Data, -U: Data, +family: Family.Code<C>, +p: C,
    +d1: Graph.Code<Support.Vertex(C,family,p),Support.Edge<C,family,p>,Vertex.Code<U>,Arrow.Code<U>>,
    +d2: Graph.Code<Support.Vertex(C,family,p),Support.Edge<C,family,p>,Vertex.Code<U>,Arrow.Code<U>>) -> Type:
  CtxVertexSame(C,U,family,p,d1,d2) &
  (@+len: Nat -> @+cs: Finite.Vec(Support.Child<C,family,p>,len) ->
    HeadArrowEqVec(C,U,family,p,d1,d2,len,cs))

def ctx_vertex_same_refl(-C: Data, -U: Data, +family: Family.Code<C>, +p: C,
    +d: Graph.Code<Support.Vertex(C,family,p),Support.Edge<C,family,p>,Vertex.Code<U>,Arrow.Code<U>>) ->
    CtxVertexSame(C,U,family,p,d,d):
  match d:
    case Graph.Code{Fn.Code{dv},de}:
      {==}

def head_edge_arrow_same_refl(-C: Data, -U: Data, +family: Family.Code<C>, +p: C,
    +d: Graph.Code<Support.Vertex(C,family,p),Support.Edge<C,family,p>,Vertex.Code<U>,Arrow.Code<U>>,
    +c: Support.Child<C,family,p>) ->
    HeadEdgeArrowSame(C,U,family,p,d,d,c):
  match d:
    case Graph.Code{dv,Fn.Code{de}}:
      {==}

def head_arrow_eq_vec_refl(-C: Data, -U: Data, +family: Family.Code<C>, +p: C,
    +d: Graph.Code<Support.Vertex(C,family,p),Support.Edge<C,family,p>,Vertex.Code<U>,Arrow.Code<U>>,
    +len: Nat, +cs: Finite.Vec(Support.Child<C,family,p>,len)) ->
    HeadArrowEqVec(C,U,family,p,d,d,len,cs):
  match len:
    case 0n: Unit{}
    case 1n+q:
      match cs:
        case Finite.Cell{c,ct}:
          Finite.Cell{head_edge_arrow_same_refl(C,U,family,p,d,c),head_arrow_eq_vec_refl(C,U,family,p,d,q,ct)}

def head_same_refl(-C: Data, -U: Data, +family: Family.Code<C>, +p: C,
    +d: Graph.Code<Support.Vertex(C,family,p),Support.Edge<C,family,p>,Vertex.Code<U>,Arrow.Code<U>>) ->
    HeadSame(C,U,family,p,d,d):
  (ctx_vertex_same_refl(C,U,family,p,d), len => cs => head_arrow_eq_vec_refl(C,U,family,p,d,len,cs))

def ctx_vertex_same_sym(-C: Data, -U: Data, +family: Family.Code<C>, +p: C,
    +d1: Graph.Code<Support.Vertex(C,family,p),Support.Edge<C,family,p>,Vertex.Code<U>,Arrow.Code<U>>,
    +d2: Graph.Code<Support.Vertex(C,family,p),Support.Edge<C,family,p>,Vertex.Code<U>,Arrow.Code<U>>,
    ceq: CtxVertexSame(C,U,family,p,d1,d2)) ->
    CtxVertexSame(C,U,family,p,d2,d1):
  match d1:
    case Graph.Code{Fn.Code{dv1},de1}:
      match d2:
        case Graph.Code{Fn.Code{dv2},de2}:
          Equal.sym(Vertex.Code<U>,dv1(Support.context(C,family,p)),dv2(Support.context(C,family,p)),ceq)

def head_edge_arrow_same_sym(-C: Data, -U: Data, +family: Family.Code<C>, +p: C,
    +d1: Graph.Code<Support.Vertex(C,family,p),Support.Edge<C,family,p>,Vertex.Code<U>,Arrow.Code<U>>,
    +d2: Graph.Code<Support.Vertex(C,family,p),Support.Edge<C,family,p>,Vertex.Code<U>,Arrow.Code<U>>,
    +c: Support.Child<C,family,p>,
    e: HeadEdgeArrowSame(C,U,family,p,d1,d2,c)) ->
    HeadEdgeArrowSame(C,U,family,p,d2,d1,c):
  match d1:
    case Graph.Code{dv1,Fn.Code{de1}}:
      match d2:
        case Graph.Code{dv2,Fn.Code{de2}}:
          Equal.sym(Arrow.Code<U>,de1(Support.HeadEdge{c}),de2(Support.HeadEdge{c}),e)

def head_arrow_eq_vec_sym(-C: Data, -U: Data, +family: Family.Code<C>, +p: C,
    +d1: Graph.Code<Support.Vertex(C,family,p),Support.Edge<C,family,p>,Vertex.Code<U>,Arrow.Code<U>>,
    +d2: Graph.Code<Support.Vertex(C,family,p),Support.Edge<C,family,p>,Vertex.Code<U>,Arrow.Code<U>>,
    +len: Nat, +cs: Finite.Vec(Support.Child<C,family,p>,len),
    eqs: HeadArrowEqVec(C,U,family,p,d1,d2,len,cs)) ->
    HeadArrowEqVec(C,U,family,p,d2,d1,len,cs):
  match len:
    case 0n: Unit{}
    case 1n+q:
      match cs:
        case Finite.Cell{c,ct}:
          match eqs:
            case Finite.Cell{e,et}:
              Finite.Cell{
                head_edge_arrow_same_sym(C,U,family,p,d1,d2,c,e),
                head_arrow_eq_vec_sym(C,U,family,p,d1,d2,q,ct,et)}

def head_same_sym(-C: Data, -U: Data, +family: Family.Code<C>, +p: C,
    +d1: Graph.Code<Support.Vertex(C,family,p),Support.Edge<C,family,p>,Vertex.Code<U>,Arrow.Code<U>>,
    +d2: Graph.Code<Support.Vertex(C,family,p),Support.Edge<C,family,p>,Vertex.Code<U>,Arrow.Code<U>>,
    hs: HeadSame(C,U,family,p,d1,d2)) ->
    HeadSame(C,U,family,p,d2,d1):
  match hs:
    case (ceq,beq):
      (ctx_vertex_same_sym(C,U,family,p,d1,d2,ceq),
       len => cs => head_arrow_eq_vec_sym(C,U,family,p,d1,d2,len,cs,beq(len,cs)))

def ctx_vertex_same_trans(-C: Data, -U: Data, +family: Family.Code<C>, +p: C,
    +d1: Graph.Code<Support.Vertex(C,family,p),Support.Edge<C,family,p>,Vertex.Code<U>,Arrow.Code<U>>,
    +d2: Graph.Code<Support.Vertex(C,family,p),Support.Edge<C,family,p>,Vertex.Code<U>,Arrow.Code<U>>,
    +d3: Graph.Code<Support.Vertex(C,family,p),Support.Edge<C,family,p>,Vertex.Code<U>,Arrow.Code<U>>,
    c12: CtxVertexSame(C,U,family,p,d1,d2),
    c23: CtxVertexSame(C,U,family,p,d2,d3)) ->
    CtxVertexSame(C,U,family,p,d1,d3):
  match d1:
    case Graph.Code{Fn.Code{dv1},de1}:
      match d2:
        case Graph.Code{Fn.Code{dv2},de2}:
          match d3:
            case Graph.Code{Fn.Code{dv3},de3}:
              Equal.trans(Vertex.Code<U>,
                dv1(Support.context(C,family,p)),
                dv2(Support.context(C,family,p)),
                dv3(Support.context(C,family,p)),
                c12,c23)

def head_edge_arrow_same_trans(-C: Data, -U: Data, +family: Family.Code<C>, +p: C,
    +d1: Graph.Code<Support.Vertex(C,family,p),Support.Edge<C,family,p>,Vertex.Code<U>,Arrow.Code<U>>,
    +d2: Graph.Code<Support.Vertex(C,family,p),Support.Edge<C,family,p>,Vertex.Code<U>,Arrow.Code<U>>,
    +d3: Graph.Code<Support.Vertex(C,family,p),Support.Edge<C,family,p>,Vertex.Code<U>,Arrow.Code<U>>,
    +c: Support.Child<C,family,p>,
    e12: HeadEdgeArrowSame(C,U,family,p,d1,d2,c),
    e23: HeadEdgeArrowSame(C,U,family,p,d2,d3,c)) ->
    HeadEdgeArrowSame(C,U,family,p,d1,d3,c):
  match d1:
    case Graph.Code{dv1,Fn.Code{de1}}:
      match d2:
        case Graph.Code{dv2,Fn.Code{de2}}:
          match d3:
            case Graph.Code{dv3,Fn.Code{de3}}:
              Equal.trans(Arrow.Code<U>,
                de1(Support.HeadEdge{c}),
                de2(Support.HeadEdge{c}),
                de3(Support.HeadEdge{c}),
                e12,e23)

def head_arrow_eq_vec_trans(-C: Data, -U: Data, +family: Family.Code<C>, +p: C,
    +d1: Graph.Code<Support.Vertex(C,family,p),Support.Edge<C,family,p>,Vertex.Code<U>,Arrow.Code<U>>,
    +d2: Graph.Code<Support.Vertex(C,family,p),Support.Edge<C,family,p>,Vertex.Code<U>,Arrow.Code<U>>,
    +d3: Graph.Code<Support.Vertex(C,family,p),Support.Edge<C,family,p>,Vertex.Code<U>,Arrow.Code<U>>,
    +len: Nat, +cs: Finite.Vec(Support.Child<C,family,p>,len),
    eqs12: HeadArrowEqVec(C,U,family,p,d1,d2,len,cs),
    eqs23: HeadArrowEqVec(C,U,family,p,d2,d3,len,cs)) ->
    HeadArrowEqVec(C,U,family,p,d1,d3,len,cs):
  match len:
    case 0n: Unit{}
    case 1n+q:
      match cs:
        case Finite.Cell{c,ct}:
          match eqs12:
            case Finite.Cell{e12,et12}:
              match eqs23:
                case Finite.Cell{e23,et23}:
                  Finite.Cell{
                    head_edge_arrow_same_trans(C,U,family,p,d1,d2,d3,c,e12,e23),
                    head_arrow_eq_vec_trans(C,U,family,p,d1,d2,d3,q,ct,et12,et23)}

def head_same_trans(-C: Data, -U: Data, +family: Family.Code<C>, +p: C,
    +d1: Graph.Code<Support.Vertex(C,family,p),Support.Edge<C,family,p>,Vertex.Code<U>,Arrow.Code<U>>,
    +d2: Graph.Code<Support.Vertex(C,family,p),Support.Edge<C,family,p>,Vertex.Code<U>,Arrow.Code<U>>,
    +d3: Graph.Code<Support.Vertex(C,family,p),Support.Edge<C,family,p>,Vertex.Code<U>,Arrow.Code<U>>,
    hs12: HeadSame(C,U,family,p,d1,d2),
    hs23: HeadSame(C,U,family,p,d2,d3)) ->
    HeadSame(C,U,family,p,d1,d3):
  match hs12:
    case (c12,b12):
      match hs23:
        case (c23,b23):
          (ctx_vertex_same_trans(C,U,family,p,d1,d2,d3,c12,c23),
           len => cs => head_arrow_eq_vec_trans(C,U,family,p,d1,d2,d3,len,cs,b12(len,cs),b23(len,cs)))

def cast_vertex_member(-U: Data, -v1: Vertex.Code<U>, -v2: Vertex.Code<U>, -x: U,
    eq: {v1 == v2 : Vertex.Code<U>}, mem: Structural.Member<U,v1,x>) -> Structural.Member<U,v2,x>:
  %eq : Structural.Member<U,_,x>
  mem

def head_edge_at_cast(-C: Data, -U: Data, +family: Family.Code<C>, +p: C,
    +d1: Graph.Code<Support.Vertex(C,family,p),Support.Edge<C,family,p>,Vertex.Code<U>,Arrow.Code<U>>,
    +d2: Graph.Code<Support.Vertex(C,family,p),Support.Edge<C,family,p>,Vertex.Code<U>,Arrow.Code<U>>,
    +c: Support.Child<C,family,p>, +arr: Arrow.Code<U>,
    arr_at: Support.FnAtData(Support.Edge<C,family,p>,Arrow.Code<U>,
      Graph.edge_code(Support.Vertex(C,family,p),Support.Edge<C,family,p>,Vertex.Code<U>,Arrow.Code<U>,d1),
      Support.HeadEdge{c},arr),
    ea: HeadEdgeArrowSame(C,U,family,p,d1,d2,c)) ->
    Support.FnAtData(Support.Edge<C,family,p>,Arrow.Code<U>,
      Graph.edge_code(Support.Vertex(C,family,p),Support.Edge<C,family,p>,Vertex.Code<U>,Arrow.Code<U>,d2),
      Support.HeadEdge{c},arr):
  match d1:
    case Graph.Code{dv1,Fn.Code{de1}}:
      match d2:
        case Graph.Code{dv2,Fn.Code{de2}}:
          Equal.trans(Arrow.Code<U>,arr,de1(Support.HeadEdge{c}),de2(Support.HeadEdge{c}),arr_at,ea)

def objects_witness_children(-C: Data, -U: Data, +family: Family.Code<C>, +p: C,
    -d: Graph.Code<Support.Vertex(C,family,p),Support.Edge<C,family,p>,Vertex.Code<U>,Arrow.Code<U>>, -x: U,
    +len: Nat, ws: Finite.Vec(Support.ObjectsFiber<C,U,family,p,d,x>,len)) ->
    Finite.Vec(Support.Child<C,family,p>,len):
  match len:
    case 0n: Unit{}
    case 1n+q:
      match ws:
        case Finite.Cell{Support.ObjectsWitness{c,y,arr,arr_at,mem},wt}:
          Finite.Cell{c,objects_witness_children(C,U,family,p,d,x,q,wt)}

def objects_fiber_cast_one(-C: Data, -U: Data, +family: Family.Code<C>, +p: C,
    +d1: Graph.Code<Support.Vertex(C,family,p),Support.Edge<C,family,p>,Vertex.Code<U>,Arrow.Code<U>>,
    +d2: Graph.Code<Support.Vertex(C,family,p),Support.Edge<C,family,p>,Vertex.Code<U>,Arrow.Code<U>>,
    +x: U,
    +c: Support.Child<C,family,p>, +y: U, +arr: Arrow.Code<U>,
    +arr_at: Support.FnAtData(Support.Edge<C,family,p>,Arrow.Code<U>,
      Graph.edge_code(Support.Vertex(C,family,p),Support.Edge<C,family,p>,Vertex.Code<U>,Arrow.Code<U>,d1),
      Support.HeadEdge{c},arr),
    +mem: Structural.Member<Pair.LinkPair<U,U>,Normalization.ambient_vertex(U,arr),Pair.LinkPair{x,y}>,
    +ea: HeadEdgeArrowSame(C,U,family,p,d1,d2,c)) ->
    Support.ObjectsFiber<C,U,family,p,d2,x>:
  Support.ObjectsWitness{
    c,y,arr,
    head_edge_at_cast(C,U,family,p,d1,d2,c,arr,arr_at,ea),
    mem}

def objects_same_code(-C: Data, -U: Data, +family: Family.Code<C>, +p: C,
    -d1: Graph.Code<Support.Vertex(C,family,p),Support.Edge<C,family,p>,Vertex.Code<U>,Arrow.Code<U>>,
    -d2: Graph.Code<Support.Vertex(C,family,p),Support.Edge<C,family,p>,Vertex.Code<U>,Arrow.Code<U>>,
    +x: U) ->
    Iso.Code<Support.ObjectsFiber<C,U,family,p,d1,x>,Support.ObjectsFiber<C,U,family,p,d2,x>>:
  Iso.Code{w1 => w2 =>
    {Support.objects_fiber_obj(C,U,family,p,d1,x,w1) ==
     Support.objects_fiber_obj(C,U,family,p,d2,x,w2) : U}}

def objects_cast_batch_step(-C: Data, -U: Data, +family: Family.Code<C>, +p: C,
    +d1: Graph.Code<Support.Vertex(C,family,p),Support.Edge<C,family,p>,Vertex.Code<U>,Arrow.Code<U>>,
    +d2: Graph.Code<Support.Vertex(C,family,p),Support.Edge<C,family,p>,Vertex.Code<U>,Arrow.Code<U>>,
    +x: U, +q: Nat,
    +c: Support.Child<C,family,p>, +y: U, +arr: Arrow.Code<U>,
    +arr_at: Support.FnAtData(Support.Edge<C,family,p>,Arrow.Code<U>,
      Graph.edge_code(Support.Vertex(C,family,p),Support.Edge<C,family,p>,Vertex.Code<U>,Arrow.Code<U>,d1),
      Support.HeadEdge{c},arr),
    +mem: Structural.Member<Pair.LinkPair<U,U>,Normalization.ambient_vertex(U,arr),Pair.LinkPair{x,y}>,
    +wt: Finite.Vec(Support.ObjectsFiber<C,U,family,p,d1,x>,q),
    +ea: HeadEdgeArrowSame(C,U,family,p,d1,d2,c),
    rec: Batch.ForwardAt(Unit,Unit,
      Support.ObjectsFiber<C,U,family,p,d1,x>,
      Support.ObjectsFiber<C,U,family,p,d2,x>,
      Embedding.point(Support.ObjectsFiber<C,U,family,p,d1,x>),
      Embedding.point(Support.ObjectsFiber<C,U,family,p,d2,x>),
      objects_same_code(C,U,family,p,d1,d2,x),q,wt)) ->
    Batch.ForwardAt(Unit,Unit,
      Support.ObjectsFiber<C,U,family,p,d1,x>,
      Support.ObjectsFiber<C,U,family,p,d2,x>,
      Embedding.point(Support.ObjectsFiber<C,U,family,p,d1,x>),
      Embedding.point(Support.ObjectsFiber<C,U,family,p,d2,x>),
      objects_same_code(C,U,family,p,d1,d2,x),
      1n+q,Finite.Cell{Support.ObjectsWitness{c,y,arr,arr_at,mem},wt}):
  match rec:
    case (+ys,rels):
      +w2: Support.ObjectsFiber<C,U,family,p,d2,x> =
        objects_fiber_cast_one(C,U,family,p,d1,d2,x,c,y,arr,arr_at,mem,ea)
      (Finite.Cell{w2,ys},
       Finite.Cell{Iso.Rel{Iso.Witness{{==}},Ends.Ends{{==},{==}}},rels})

def objects_cast_batch(-C: Data, -U: Data, +family: Family.Code<C>, +p: C,
    +d1: Graph.Code<Support.Vertex(C,family,p),Support.Edge<C,family,p>,Vertex.Code<U>,Arrow.Code<U>>,
    +d2: Graph.Code<Support.Vertex(C,family,p),Support.Edge<C,family,p>,Vertex.Code<U>,Arrow.Code<U>>,
    +x: U, +len: Nat,
    +ws: Finite.Vec(Support.ObjectsFiber<C,U,family,p,d1,x>,len),
    +eqs: HeadArrowEqVec(C,U,family,p,d1,d2,len,
      objects_witness_children(C,U,family,p,d1,x,len,ws))) ->
    Batch.ForwardAt(Unit,Unit,
      Support.ObjectsFiber<C,U,family,p,d1,x>,
      Support.ObjectsFiber<C,U,family,p,d2,x>,
      Embedding.point(Support.ObjectsFiber<C,U,family,p,d1,x>),
      Embedding.point(Support.ObjectsFiber<C,U,family,p,d2,x>),
      objects_same_code(C,U,family,p,d1,d2,x),len,ws):
  match len:
    case 0n: (Unit{},Unit{})
    case 1n+q:
      match ws:
        case Finite.Cell{Support.ObjectsWitness{c,y,arr,arr_at,mem},wt}:
          match eqs:
            case Finite.Cell{ea,eat}:
              objects_cast_batch_step(C,U,family,p,d1,d2,x,q,c,y,arr,arr_at,mem,wt,ea,
                objects_cast_batch(C,U,family,p,d1,d2,x,q,wt,eat))

def objects_cast_embedding(-C: Data, -U: Data, +family: Family.Code<C>, +p: C,
    +d1: Graph.Code<Support.Vertex(C,family,p),Support.Edge<C,family,p>,Vertex.Code<U>,Arrow.Code<U>>,
    +d2: Graph.Code<Support.Vertex(C,family,p),Support.Edge<C,family,p>,Vertex.Code<U>,Arrow.Code<U>>,
    +x: U, hs: HeadSame(C,U,family,p,d1,d2)) ->
    Embedding.Embedding<
      Support.ObjectsFiber<C,U,family,p,d1,x>,
      Support.ObjectsFiber<C,U,family,p,d2,x>,
      U,U,
      Support.objects_fiber_key(C,U,family,p,d1,x),
      Support.objects_fiber_key(C,U,family,p,d2,x)>:
  match hs:
    case (ceq,beq):
      Embedding.Embedding{
        objects_same_code(C,U,family,p,d1,d2,x),
        len => ws => objects_cast_batch(C,U,family,p,d1,d2,x,len,ws,
          beq(len,objects_witness_children(C,U,family,p,d1,x,len,ws))),
        x1 => x2 => y1 => y2 => same => r1 => r2 =>
          same_key_rel_out(
            Support.ObjectsFiber<C,U,family,p,d1,x>,
            Support.ObjectsFiber<C,U,family,p,d2,x>,
            U,
            Support.objects_fiber_key(C,U,family,p,d1,x),
            Support.objects_fiber_key(C,U,family,p,d2,x),
            x1,x2,y1,y2,same,r1,r2),
        x1 => x2 => y1 => y2 => same => r1 => r2 =>
          same_key_rel_into(
            Support.ObjectsFiber<C,U,family,p,d1,x>,
            Support.ObjectsFiber<C,U,family,p,d2,x>,
            U,
            Support.objects_fiber_key(C,U,family,p,d1,x),
            Support.objects_fiber_key(C,U,family,p,d2,x),
            x1,x2,y1,y2,same,r1,r2)
      }

def cast_in_range_row(-C: Data, -H: Data, -U: Data, -r1: Family.Row<C>, -r2: Family.Row<C>,
    -key: Fn.Code<H,U>,
    er: {r1 == r2 : Family.Row<C>},
    bounds: Range.InRange(H,U,key,Defaults.group_range(Syntax.effective_group(Family.group(C,r1))))) ->
    Range.InRange(H,U,key,Defaults.group_range(Syntax.effective_group(Family.group(C,r2)))):
  %er : Range.InRange(H,U,key,Defaults.group_range(Syntax.effective_group(Family.group(C,_))))
  bounds

def RowAt(-C: Data, fam: Family.Code<C>, -p: C, -row_p: Family.Row<C>) -> Data:
  match fam:
    case Family.Code{root,Fn.Code{lookup}}:
      {row_p == lookup(p) : Family.Row<C>}

def raw_meaning_transport_box(-C: Data, -U: Data, +family: Family.Code<C>, +p: C,
    +row_p: Family.Row<C>,
    +hrow_p: RowAt(C,family,p,row_p),
    +d1: Graph.Code<Support.Vertex(C,family,p),Support.Edge<C,family,p>,Vertex.Code<U>,Arrow.Code<U>>,
    +d2: Graph.Code<Support.Vertex(C,family,p),Support.Edge<C,family,p>,Vertex.Code<U>,Arrow.Code<U>>,
    +x: U,
    hs12: HeadSame(C,U,family,p,d1,d2),
    hs21: HeadSame(C,U,family,p,d2,d1),
    gbox: Support.GroupInRange(C,Support.ObjectsFiber<C,U,family,p,d1,x>,U,family,p,
      Support.objects_fiber_key(C,U,family,p,d1,x))) ->
    Support.GroupInRange(C,Support.ObjectsFiber<C,U,family,p,d2,x>,U,family,p,
      Support.objects_fiber_key(C,U,family,p,d2,x)):
  match family:
    case Family.Code{root,Fn.Code{lookup}}:
      match gbox:
        case Support.GroupRangeBox{bounds}:
          Support.GroupRangeBox{
            cast_in_range_row(C,Support.ObjectsFiber<C,U,Family.Code{root,Fn.Code{lookup}},p,d2,x>,U,
              row_p,lookup(p),
              Support.objects_fiber_key(C,U,Family.Code{root,Fn.Code{lookup}},p,d2,x),
              hrow_p,
              Range.transport(
                Support.ObjectsFiber<C,U,Family.Code{root,Fn.Code{lookup}},p,d1,x>,
                Support.ObjectsFiber<C,U,Family.Code{root,Fn.Code{lookup}},p,d2,x>,
                U,U,
                Support.objects_fiber_key(C,U,Family.Code{root,Fn.Code{lookup}},p,d1,x),
                Support.objects_fiber_key(C,U,Family.Code{root,Fn.Code{lookup}},p,d2,x),
                Defaults.group_range(Syntax.effective_group(Family.group(C,row_p))),
                objects_cast_embedding(C,U,Family.Code{root,Fn.Code{lookup}},p,d1,d2,x,hs12),
                objects_cast_embedding(C,U,Family.Code{root,Fn.Code{lookup}},p,d2,d1,x,hs21),
                cast_in_range_row(C,Support.ObjectsFiber<C,U,Family.Code{root,Fn.Code{lookup}},p,d1,x>,U,
                  lookup(p),row_p,
                  Support.objects_fiber_key(C,U,Family.Code{root,Fn.Code{lookup}},p,d1,x),
                  Equal.sym(Family.Row<C>,row_p,lookup(p),hrow_p),
                  bounds)))}

def ctx_vtx_at_cast(-C: Data, -U: Data, +family: Family.Code<C>, +p: C,
    +d1: Graph.Code<Support.Vertex(C,family,p),Support.Edge<C,family,p>,Vertex.Code<U>,Arrow.Code<U>>,
    +d2: Graph.Code<Support.Vertex(C,family,p),Support.Edge<C,family,p>,Vertex.Code<U>,Arrow.Code<U>>,
    +vtx: Vertex.Code<U>,
    vtx_at: Support.FnAtData(Support.Vertex(C,family,p),Vertex.Code<U>,
      Graph.vertex_code(Support.Vertex(C,family,p),Support.Edge<C,family,p>,Vertex.Code<U>,Arrow.Code<U>,d1),
      Support.context(C,family,p),vtx),
    ceq: CtxVertexSame(C,U,family,p,d1,d2)) ->
    Support.FnAtData(Support.Vertex(C,family,p),Vertex.Code<U>,
      Graph.vertex_code(Support.Vertex(C,family,p),Support.Edge<C,family,p>,Vertex.Code<U>,Arrow.Code<U>,d2),
      Support.context(C,family,p),vtx):
  match d1:
    case Graph.Code{Fn.Code{dv1},de1}:
      match d2:
        case Graph.Code{Fn.Code{dv2},de2}:
          Equal.trans(Vertex.Code<U>,vtx,dv1(Support.context(C,family,p)),dv2(Support.context(C,family,p)),vtx_at,ceq)

def context_mem_cast(-C: Data, -U: Data, +family: Family.Code<C>, +p: C,
    +d1: Graph.Code<Support.Vertex(C,family,p),Support.Edge<C,family,p>,Vertex.Code<U>,Arrow.Code<U>>,
    +d2: Graph.Code<Support.Vertex(C,family,p),Support.Edge<C,family,p>,Vertex.Code<U>,Arrow.Code<U>>,
    +x: U, +ceq: CtxVertexSame(C,U,family,p,d1,d2),
    cm: Support.ContextMember<C,U,family,p,d1,x>) ->
    Support.ContextMember<C,U,family,p,d2,x>:
  match cm:
    case Support.ContextWitness{vtx,vtx_at,mem}:
      Support.ContextWitness{
        vtx,
        ctx_vtx_at_cast(C,U,family,p,d1,d2,vtx,vtx_at,ceq),
        mem}

def context_mem_transport(-C: Data, -U: Data, +family: Family.Code<C>, +p: C,
    +d1: Graph.Code<Support.Vertex(C,family,p),Support.Edge<C,family,p>,Vertex.Code<U>,Arrow.Code<U>>,
    +d2: Graph.Code<Support.Vertex(C,family,p),Support.Edge<C,family,p>,Vertex.Code<U>,Arrow.Code<U>>,
    +x: U, hs: HeadSame(C,U,family,p,d1,d2),
    cm: Support.ContextMember<C,U,family,p,d1,x>) ->
    Support.ContextMember<C,U,family,p,d2,x>:
  match hs:
    case (ceq,beq):
      context_mem_cast(C,U,family,p,d1,d2,x,ceq,cm)

def raw_meaning_transport(-C: Data, -U: Data, +family: Family.Code<C>,
    +gid: Support.Id<C,family>,
    +row_p: Family.Row<C>,
    +hrow_p: RowAt(C,family,Support.id_val(C,family,gid),row_p),
    +d1: Graph.Code<Support.id_vertices(C,family,gid),Support.id_edges(C,family,gid),Vertex.Code<U>,Arrow.Code<U>>,
    +d2: Graph.Code<Support.id_vertices(C,family,gid),Support.id_edges(C,family,gid),Vertex.Code<U>,Arrow.Code<U>>,
    hs_ctx: HeadSame(C,U,family,Support.id_val(C,family,gid),d2,d1),
    hs12: HeadSame(C,U,family,Support.id_val(C,family,gid),d1,d2),
    hs21: HeadSame(C,U,family,Support.id_val(C,family,gid),d2,d1),
    raw: Support.raw_meaning(C,U,family,gid,d1)) ->
    Support.raw_meaning(C,U,family,gid,d2):
  +p: C = Support.id_val(C,family,gid)
  x => cm2 =>
    raw_meaning_transport_box(C,U,family,p,row_p,hrow_p,d1,d2,x,hs12,hs21,
      raw(x,context_mem_transport(C,U,family,p,d2,d1,x,hs_ctx,cm2)))

type Certificate<-C: Data, -U: Data, -family: Family.Code<C>, -gid: Support.Id<C,family>,
    -binding: Graph.Code<Support.id_vertices(C,family,gid),Support.id_edges(C,family,gid),Vertex.Code<U>,Arrow.Code<U>>> is Type:
  Certificate{
    +diagram: Graph.Code<Support.id_vertices(C,family,gid),Support.id_edges(C,family,gid),Vertex.Code<U>,Arrow.Code<U>>,
    primitive: Support.raw_meaning(C,U,family,gid,diagram),
    same: Graph.Same(Support.id_vertices(C,family,gid),Support.id_edges(C,family,gid),Vertex.Code<U>,Arrow.Code<U>,diagram,binding),
    head_ctx: HeadSame(C,U,family,Support.id_val(C,family,gid),binding,diagram),
    head_forth: HeadSame(C,U,family,Support.id_val(C,family,gid),diagram,binding),
    head_back: HeadSame(C,U,family,Support.id_val(C,family,gid),binding,diagram)
  }

def cert_of_raw(-C: Data, -U: Data, +family: Family.Code<C>, +gid: Support.Id<C,family>,
    +d: Graph.Code<Support.id_vertices(C,family,gid),Support.id_edges(C,family,gid),Vertex.Code<U>,Arrow.Code<U>>,
    raw: Support.raw_meaning(C,U,family,gid,d)) ->
    Certificate<C,U,family,gid,d>:
  +p: C = Support.id_val(C,family,gid)
  Certificate{
    d,raw,
    Graph.refl(Support.id_vertices(C,family,gid),Support.id_edges(C,family,gid),Vertex.Code<U>,Arrow.Code<U>,d),
    head_same_refl(C,U,family,p,d),
    head_same_refl(C,U,family,p,d),
    head_same_refl(C,U,family,p,d)
  }

def cert_to_meaning(-C: Data, -U: Data, +family: Family.Code<C>, +gid: Support.Id<C,family>,
    +binding: Graph.Code<Support.id_vertices(C,family,gid),Support.id_edges(C,family,gid),Vertex.Code<U>,Arrow.Code<U>>,
    cert: Certificate<C,U,family,gid,binding>) ->
    Support.meaning(C,U,family,gid,binding):
  match cert:
    case Certificate{diagram,prim,same,hctx,hforth,hback}:
      Witness.Evidence{diagram,prim,same}

def cert_to_raw(-C: Data, -U: Data, +family: Family.Code<C>, +gid: Support.Id<C,family>,
    +row_p: Family.Row<C>,
    +hrow_p: RowAt(C,family,Support.id_val(C,family,gid),row_p),
    +binding: Graph.Code<Support.id_vertices(C,family,gid),Support.id_edges(C,family,gid),Vertex.Code<U>,Arrow.Code<U>>,
    cert: Certificate<C,U,family,gid,binding>) ->
    Support.raw_meaning(C,U,family,gid,binding):
  match cert:
    case Certificate{diagram,prim,same,hctx,hforth,hback}:
      raw_meaning_transport(C,U,family,gid,row_p,hrow_p,diagram,binding,hctx,hforth,hback,prim)

def cert_transport(-C: Data, -U: Data, +family: Family.Code<C>, +gid: Support.Id<C,family>,
    +b1: Graph.Code<Support.id_vertices(C,family,gid),Support.id_edges(C,family,gid),Vertex.Code<U>,Arrow.Code<U>>,
    +b2: Graph.Code<Support.id_vertices(C,family,gid),Support.id_edges(C,family,gid),Vertex.Code<U>,Arrow.Code<U>>,
    same: Graph.Same(Support.id_vertices(C,family,gid),Support.id_edges(C,family,gid),Vertex.Code<U>,Arrow.Code<U>,b1,b2),
    hs_ctx: HeadSame(C,U,family,Support.id_val(C,family,gid),b2,b1),
    hs_forth: HeadSame(C,U,family,Support.id_val(C,family,gid),b1,b2),
    hs_back: HeadSame(C,U,family,Support.id_val(C,family,gid),b2,b1),
    cert: Certificate<C,U,family,gid,b1>) ->
    Certificate<C,U,family,gid,b2>:
  match cert:
    case Certificate{diagram,prim,same0,hctx0,hforth0,hback0}:
      +p: C = Support.id_val(C,family,gid)
      Certificate{
        diagram,prim,
        Graph.trans(Support.id_vertices(C,family,gid),Support.id_edges(C,family,gid),Vertex.Code<U>,Arrow.Code<U>,diagram,b1,b2,same0,same),
        head_same_trans(C,U,family,p,b2,b1,diagram,hs_ctx,hctx0),
        head_same_trans(C,U,family,p,diagram,b1,b2,hforth0,hs_forth),
        head_same_trans(C,U,family,p,b2,b1,diagram,hs_back,hback0)
      }

# [proof->req~clafer-compile-groups~1]
def cert_satisfies_to(+n: Nat, -U: Data, +m: Core.Core<n>, +s: Structural.Configuration<n,U>,
    +gid: Support.Id<Index.At(n),Core.core_family(n,m)>,
    bct: BatchChildTyped(n,U,Core.core_family(n,m),s,Support.id_val(Index.At(n),Core.core_family(n,m),gid)),
    cert: Certificate<Index.At(n),U,Core.core_family(n,m),gid,
      core_group_diagram(n,U,m,s,Support.id_val(Index.At(n),Core.core_family(n,m),gid))>) ->
    Support.Holds(n,U,Core.core_family(n,m),s,Support.id_val(Index.At(n),Core.core_family(n,m),gid)):
  +p: Index.At(n) = Support.id_val(Index.At(n),Core.core_family(n,m),gid)
  raw_satisfies_to(n,U,m,s,gid,bct,
    cert_to_raw(Index.At(n),U,Core.core_family(n,m),gid,Core.row_at(n,m,p),{==},
      core_group_diagram(n,U,m,s,p),cert))

# [proof->req~clafer-compile-groups~1]
def cert_satisfies_of(+n: Nat, -U: Data, +m: Core.Core<n>, +s: Structural.Configuration<n,U>,
    +gid: Support.Id<Index.At(n),Core.core_family(n,m)>,
    bct: BatchChildTyped(n,U,Core.core_family(n,m),s,Support.id_val(Index.At(n),Core.core_family(n,m),gid)),
    holds: Support.Holds(n,U,Core.core_family(n,m),s,Support.id_val(Index.At(n),Core.core_family(n,m),gid))) ->
    Certificate<Index.At(n),U,Core.core_family(n,m),gid,
      core_group_diagram(n,U,m,s,Support.id_val(Index.At(n),Core.core_family(n,m),gid))>:
  cert_of_raw(Index.At(n),U,Core.core_family(n,m),gid,
    core_group_diagram(n,U,m,s,Support.id_val(Index.At(n),Core.core_family(n,m),gid)),
    raw_satisfies_of(n,U,m,s,gid,bct,holds))

# ============================================================================
# Section 3: Finite Bounds, Direct-Only Children & Empty Group Specializations
# ============================================================================

def finite_bounds_at_to(+n: Nat, -U: Data, +m: Core.Core<n>, +s: Structural.Configuration<n,U>,
    +p: Index.At(n), +x: U, +k: Nat,
    e1: BatchedIso.Iso<Unit,Unit,
      Support.ChildObjectsFiber<n,U,Core.core_family(n,m),s,p,x>,Index.At(k),U,Index.At(k),
      Embedding.point(Support.ChildObjectsFiber<n,U,Core.core_family(n,m),s,p,x>),Embedding.point(Index.At(k)),
      Support.child_objects_key(n,U,Core.core_family(n,m),s,p,x),Fn.identity(Index.At(k))>,
    e2: BatchedIso.Iso<Unit,Unit,
      Support.ChildObjectsFiber<n,U,Core.core_family(n,m),s,p,x>,Index.At(k),U,Index.At(k),
      Embedding.point(Support.ChildObjectsFiber<n,U,Core.core_family(n,m),s,p,x>),Embedding.point(Index.At(k)),
      Support.child_objects_key(n,U,Core.core_family(n,m),s,p,x),Fn.identity(Index.At(k))>,
    gbox: Support.GroupInRange(Index.At(n),Support.ChildObjectsFiber<n,U,Core.core_family(n,m),s,p,x>,
      U,Core.core_family(n,m),p,Support.child_objects_key(n,U,Core.core_family(n,m),s,p,x))) ->
    AbstractMultiplicity.CountInRange(Defaults.group_range(Syntax.effective_group(Family.group(Index.At(n),Core.row_at(n,m,p)))),k):
  match gbox:
    case Support.GroupRangeBox{bounds}:
      AbstractMultiplicity.fin_in_range_to(
        Defaults.group_range(Syntax.effective_group(Family.group(Index.At(n),Core.row_at(n,m,p)))),k,
        Range.iso_forward(Unit,Unit,
          Support.ChildObjectsFiber<n,U,Core.core_family(n,m),s,p,x>,Index.At(k),U,Index.At(k),
          Embedding.point(Support.ChildObjectsFiber<n,U,Core.core_family(n,m),s,p,x>),Embedding.point(Index.At(k)),
          Support.child_objects_key(n,U,Core.core_family(n,m),s,p,x),Fn.identity(Index.At(k)),
          Defaults.group_range(Syntax.effective_group(Family.group(Index.At(n),Core.row_at(n,m,p)))),
          e1,e2,bounds))

def finite_bounds_at_of(+n: Nat, -U: Data, +m: Core.Core<n>, +s: Structural.Configuration<n,U>,
    +p: Index.At(n), +x: U, +k: Nat,
    e1: BatchedIso.Iso<Unit,Unit,
      Support.ChildObjectsFiber<n,U,Core.core_family(n,m),s,p,x>,Index.At(k),U,Index.At(k),
      Embedding.point(Support.ChildObjectsFiber<n,U,Core.core_family(n,m),s,p,x>),Embedding.point(Index.At(k)),
      Support.child_objects_key(n,U,Core.core_family(n,m),s,p,x),Fn.identity(Index.At(k))>,
    e2: BatchedIso.Iso<Unit,Unit,
      Support.ChildObjectsFiber<n,U,Core.core_family(n,m),s,p,x>,Index.At(k),U,Index.At(k),
      Embedding.point(Support.ChildObjectsFiber<n,U,Core.core_family(n,m),s,p,x>),Embedding.point(Index.At(k)),
      Support.child_objects_key(n,U,Core.core_family(n,m),s,p,x),Fn.identity(Index.At(k))>,
    cnt: AbstractMultiplicity.CountInRange(Defaults.group_range(Syntax.effective_group(Family.group(Index.At(n),Core.row_at(n,m,p)))),k)) ->
    Support.GroupInRange(Index.At(n),Support.ChildObjectsFiber<n,U,Core.core_family(n,m),s,p,x>,
      U,Core.core_family(n,m),p,Support.child_objects_key(n,U,Core.core_family(n,m),s,p,x)):
  Support.GroupRangeBox{
    Range.iso_backward(Unit,Unit,
      Support.ChildObjectsFiber<n,U,Core.core_family(n,m),s,p,x>,Index.At(k),U,Index.At(k),
      Embedding.point(Support.ChildObjectsFiber<n,U,Core.core_family(n,m),s,p,x>),Embedding.point(Index.At(k)),
      Support.child_objects_key(n,U,Core.core_family(n,m),s,p,x),Fn.identity(Index.At(k)),
      Defaults.group_range(Syntax.effective_group(Family.group(Index.At(n),Core.row_at(n,m,p)))),
      e1,e2,AbstractMultiplicity.fin_in_range_of(
        Defaults.group_range(Syntax.effective_group(Family.group(Index.At(n),Core.row_at(n,m,p)))),k,cnt))
  }

def finite_bounds_to(+n: Nat, -U: Data, +m: Core.Core<n>, +s: Structural.Configuration<n,U>,
    +p: Index.At(n),
    holds: Support.Holds(n,U,Core.core_family(n,m),s,p),
    +x: U, +k: Nat,
    e1: BatchedIso.Iso<Unit,Unit,
      Support.ChildObjectsFiber<n,U,Core.core_family(n,m),s,p,x>,Index.At(k),U,Index.At(k),
      Embedding.point(Support.ChildObjectsFiber<n,U,Core.core_family(n,m),s,p,x>),Embedding.point(Index.At(k)),
      Support.child_objects_key(n,U,Core.core_family(n,m),s,p,x),Fn.identity(Index.At(k))>,
    e2: BatchedIso.Iso<Unit,Unit,
      Support.ChildObjectsFiber<n,U,Core.core_family(n,m),s,p,x>,Index.At(k),U,Index.At(k),
      Embedding.point(Support.ChildObjectsFiber<n,U,Core.core_family(n,m),s,p,x>),Embedding.point(Index.At(k)),
      Support.child_objects_key(n,U,Core.core_family(n,m),s,p,x),Fn.identity(Index.At(k))>,
    hx: Structural.InHead(n,U,s,p,x)) ->
    AbstractMultiplicity.CountInRange(Defaults.group_range(Syntax.effective_group(Family.group(Index.At(n),Core.row_at(n,m,p)))),k):
  finite_bounds_at_to(n,U,m,s,p,x,k,e1,e2,holds(x,hx))

def finite_bounds_of_step(+n: Nat, -U: Data, +m: Core.Core<n>, +s: Structural.Configuration<n,U>,
    +p: Index.At(n), +x: U,
    pack: &k: Nat ->
      (BatchedIso.Iso<Unit,Unit,
        Support.ChildObjectsFiber<n,U,Core.core_family(n,m),s,p,x>,Index.At(k),U,Index.At(k),
        Embedding.point(Support.ChildObjectsFiber<n,U,Core.core_family(n,m),s,p,x>),Embedding.point(Index.At(k)),
        Support.child_objects_key(n,U,Core.core_family(n,m),s,p,x),Fn.identity(Index.At(k))> &
       (BatchedIso.Iso<Unit,Unit,
         Support.ChildObjectsFiber<n,U,Core.core_family(n,m),s,p,x>,Index.At(k),U,Index.At(k),
         Embedding.point(Support.ChildObjectsFiber<n,U,Core.core_family(n,m),s,p,x>),Embedding.point(Index.At(k)),
         Support.child_objects_key(n,U,Core.core_family(n,m),s,p,x),Fn.identity(Index.At(k))> &
        AbstractMultiplicity.CountInRange(Defaults.group_range(Syntax.effective_group(Family.group(Index.At(n),Core.row_at(n,m,p)))),k)))) ->
    Support.GroupInRange(Index.At(n),Support.ChildObjectsFiber<n,U,Core.core_family(n,m),s,p,x>,
      U,Core.core_family(n,m),p,Support.child_objects_key(n,U,Core.core_family(n,m),s,p,x)):
  match pack:
    case (+k,(e1,(e2,cnt))):
      finite_bounds_at_of(n,U,m,s,p,x,k,e1,e2,cnt)

def finite_bounds_of(+n: Nat, -U: Data, +m: Core.Core<n>, +s: Structural.Configuration<n,U>,
    +p: Index.At(n),
    cnts: @+x: U -> Structural.InHead(n,U,s,p,x) ->
      (&k: Nat ->
        (BatchedIso.Iso<Unit,Unit,
          Support.ChildObjectsFiber<n,U,Core.core_family(n,m),s,p,x>,Index.At(k),U,Index.At(k),
          Embedding.point(Support.ChildObjectsFiber<n,U,Core.core_family(n,m),s,p,x>),Embedding.point(Index.At(k)),
          Support.child_objects_key(n,U,Core.core_family(n,m),s,p,x),Fn.identity(Index.At(k))> &
         (BatchedIso.Iso<Unit,Unit,
           Support.ChildObjectsFiber<n,U,Core.core_family(n,m),s,p,x>,Index.At(k),U,Index.At(k),
           Embedding.point(Support.ChildObjectsFiber<n,U,Core.core_family(n,m),s,p,x>),Embedding.point(Index.At(k)),
           Support.child_objects_key(n,U,Core.core_family(n,m),s,p,x),Fn.identity(Index.At(k))> &
          AbstractMultiplicity.CountInRange(Defaults.group_range(Syntax.effective_group(Family.group(Index.At(n),Core.row_at(n,m,p)))),k))))) ->
    Support.Holds(n,U,Core.core_family(n,m),s,p):
  x => hx => finite_bounds_of_step(n,U,m,s,p,x,cnts(x,hx))

# Direct-only children specialization (direct_child_iff).
def DirectChild(+n: Nat, -U: Data, +m: Core.Core<n>, +s: Structural.Configuration<n,U>,
    +p: Index.At(n), +x: U, +y: U) -> Type:
  &w: Structural.ChildFiber<n,U,m,s,p,x> -> {Structural.child_fiber_obj(n,U,m,s,p,x,w) == y : U}

def direct_child_to_decide(+n: Nat, -U: Data, +m: Core.Core<n>, +s: Structural.Configuration<n,U>,
    +p: Index.At(n), +x: U, +y: U,
    +a: Index.At(n), +ha: Support.Ancestor<Index.At(n),Core.core_family(n,m),p,a>,
    +c: Index.At(n), +pe: {Core.row_parent(n,m,c) == Some{a} : Maybe<&2,Index.At(n)>},
    +y0: U, +hcont: Structural.InContains(n,U,s,c,x,y0), +hy0: {y0 == y : U},
    +eq_flag: Bool, +hflag: {Core.idx_eq(n,a,p) == eq_flag : Bool},
    no_inherited: @+a0: Index.At(n) -> Support.Ancestor<Index.At(n),Core.core_family(n,m),p,a0> ->
      ({a0 == p : Index.At(n)} -> Empty) ->
      @+c0: Index.At(n) -> {Core.row_parent(n,m,c0) == Some{a0} : Maybe<&2,Index.At(n)>} -> Empty) ->
    DirectChild(n,U,m,s,p,x,y):
  match eq_flag:
    case True{}:
      +hap: {a == p : Index.At(n)} = Core.idx_eq_sound(n,a,p,hflag)
      +pe_p: {Core.row_parent(n,m,c) == Some{p} : Maybe<&2,Index.At(n)>} =
        Equal.trans(Maybe<&2,Index.At(n)>,Core.row_parent(n,m,c),Some{a},Some{p},pe,
          Equal.cong(Index.At(n),Maybe<&2,Index.At(n)>,z => Some{z},a,p,hap))
      (Structural.ChildFiber{c,y0,pe_p,hcont},hy0)
    case False{}:
      Index.absurd(DirectChild(n,U,m,s,p,x,y),
        no_inherited(a,ha,
          hap => Logic.false_true(Equal.trans(Bool,False{},Core.idx_eq(n,a,p),True{},
            Equal.sym(Bool,Core.idx_eq(n,a,p),False{},hflag),
            Core.idx_eq_complete(n,a,p,hap))),
          c,pe))

def direct_child_to(+n: Nat, -U: Data, +m: Core.Core<n>, +s: Structural.Configuration<n,U>,
    +p: Index.At(n),
    no_inherited: @+a: Index.At(n) -> Support.Ancestor<Index.At(n),Core.core_family(n,m),p,a> ->
      ({a == p : Index.At(n)} -> Empty) ->
      @+c: Index.At(n) -> {Core.row_parent(n,m,c) == Some{a} : Maybe<&2,Index.At(n)>} -> Empty,
    +x: U, +y: U,
    ch: Support.ChildObjects(n,U,Core.core_family(n,m),s,p,x,y)) ->
    DirectChild(n,U,m,s,p,x,y):
  match ch:
    case (Support.ChildObjectWitness{a,ha,c,pe,y0,hcont},hy0):
      +a: Index.At(n) = a
      +c: Index.At(n) = c
      +y0: U = y0
      direct_child_to_decide(n,U,m,s,p,x,y,a,ha,c,pe,y0,hcont,hy0,
        Core.idx_eq(n,a,p),{==},no_inherited)

def direct_child_of(+n: Nat, -U: Data, +m: Core.Core<n>, +s: Structural.Configuration<n,U>,
    +p: Index.At(n), +x: U, +y: U,
    dc: DirectChild(n,U,m,s,p,x,y)) ->
    Support.ChildObjects(n,U,Core.core_family(n,m),s,p,x,y):
  match dc:
    case (Structural.ChildFiber{c,y0,pe,hcont},hy0):
      (Support.ChildObjectWitness{
         p,Support.ancestor_refl(Index.At(n),Core.core_family(n,m),p),c,pe,y0,hcont},
       hy0)

# Empty group inventory specialization (empty_children, empty_holds_iff).
def empty_child_fiber_absurd(+n: Nat, -U: Data, +m: Core.Core<n>, +s: Structural.Configuration<n,U>,
    +p: Index.At(n), -x: U,
    is_empty: Support.Child<Index.At(n),Core.core_family(n,m),p> -> Empty,
    w: Support.ChildObjectsFiber<n,U,Core.core_family(n,m),s,p,x>) -> Empty:
  match w:
    case Support.ChildObjectWitness{a,ha,c,pe,y0,hcont}:
      is_empty(Support.ChildNode{Support.AncNode{a,ha},c,pe})

def empty_children(+n: Nat, -U: Data, +m: Core.Core<n>, +s: Structural.Configuration<n,U>,
    +p: Index.At(n),
    is_empty: Support.Child<Index.At(n),Core.core_family(n,m),p> -> Empty,
    +x: U, +y: U,
    ch: Support.ChildObjects(n,U,Core.core_family(n,m),s,p,x,y)) -> Empty:
  match ch:
    case (w,hy):
      empty_child_fiber_absurd(n,U,m,s,p,x,is_empty,w)

def empty_forth_batch(+n: Nat, -U: Data, +m: Core.Core<n>, +s: Structural.Configuration<n,U>,
    +p: Index.At(n), -x: U,
    is_empty: Support.Child<Index.At(n),Core.core_family(n,m),p> -> Empty,
    +len: Nat, +ws: Finite.Vec(Support.ChildObjectsFiber<n,U,Core.core_family(n,m),s,p,x>,len)) ->
    Batch.ForwardAt(Unit,Unit,
      Support.ChildObjectsFiber<n,U,Core.core_family(n,m),s,p,x>,Empty,
      Embedding.point(Support.ChildObjectsFiber<n,U,Core.core_family(n,m),s,p,x>),Embedding.point(Empty),
      Iso.Code{a => b => Unit},len,ws):
  match len:
    case 0n: (Unit{},Unit{})
    case 1n+q:
      match ws:
        case Finite.Cell{w,wt}:
          Index.absurd(
            Batch.ForwardAt(Unit,Unit,
              Support.ChildObjectsFiber<n,U,Core.core_family(n,m),s,p,x>,Empty,
              Embedding.point(Support.ChildObjectsFiber<n,U,Core.core_family(n,m),s,p,x>),Embedding.point(Empty),
              Iso.Code{a => b => Unit},1n+q,Finite.Cell{w,wt}),
            empty_child_fiber_absurd(n,U,m,s,p,x,is_empty,w))

def empty_back_batch(-H: Data, +len: Nat, +es: Finite.Vec(Empty,len)) ->
    Batch.BackwardAt(Unit,Unit,H,Empty,Embedding.point(H),Embedding.point(Empty),Iso.Code{a => b => Unit},len,es):
  match len:
    case 0n: (Unit{},Unit{})
    case 1n+q:
      match es:
        case Finite.Cell{e,et}:
          Index.absurd(
            Batch.BackwardAt(Unit,Unit,H,Empty,Embedding.point(H),Embedding.point(Empty),Iso.Code{a => b => Unit},1n+q,Finite.Cell{e,et}),
            e)

def empty_batched_iso(+n: Nat, -U: Data, +m: Core.Core<n>, +s: Structural.Configuration<n,U>,
    +p: Index.At(n), +x: U,
    is_empty: Support.Child<Index.At(n),Core.core_family(n,m),p> -> Empty) ->
    BatchedIso.Iso<Unit,Unit,
      Support.ChildObjectsFiber<n,U,Core.core_family(n,m),s,p,x>,Index.At(0n),U,Index.At(0n),
      Embedding.point(Support.ChildObjectsFiber<n,U,Core.core_family(n,m),s,p,x>),Embedding.point(Index.At(0n)),
      Support.child_objects_key(n,U,Core.core_family(n,m),s,p,x),Fn.identity(Index.At(0n))>:
  BatchedIso.Iso{
    Iso.Code{a => b => Unit},
    len => ws => empty_forth_batch(n,U,m,s,p,x,is_empty,len,ws),
    len => es => empty_back_batch(Support.ChildObjectsFiber<n,U,Core.core_family(n,m),s,p,x>,len,es),
    w1 => w2 => e1 => e2 => same => r1 => r2 => Index.absurd({e1 == e2 : Empty},e1),
    w1 => w2 => e1 => e2 => same => r1 => r2 =>
      Index.absurd(Key.Same(Support.ChildObjectsFiber<n,U,Core.core_family(n,m),s,p,x>,U,
        Support.child_objects_key(n,U,Core.core_family(n,m),s,p,x),w1,w2),e1)
  }

def empty_holds_to(+n: Nat, -U: Data, +m: Core.Core<n>, +s: Structural.Configuration<n,U>,
    +p: Index.At(n),
    is_empty1: @+x: U -> Support.Child<Index.At(n),Core.core_family(n,m),p> -> Empty,
    is_empty2: @+x: U -> Support.Child<Index.At(n),Core.core_family(n,m),p> -> Empty,
    holds: Support.Holds(n,U,Core.core_family(n,m),s,p)) ->
    (@+x: U -> Structural.InHead(n,U,s,p,x) ->
      AbstractMultiplicity.CountInRange(Defaults.group_range(Syntax.effective_group(Family.group(Index.At(n),Core.row_at(n,m,p)))),0n)):
  x => hx =>
    finite_bounds_to(n,U,m,s,p,holds,x,0n,
      empty_batched_iso(n,U,m,s,p,x,is_empty1(x)),
      empty_batched_iso(n,U,m,s,p,x,is_empty2(x)),
      hx)

def empty_holds_of(+n: Nat, -U: Data, +m: Core.Core<n>, +s: Structural.Configuration<n,U>,
    +p: Index.At(n),
    is_empty1: @+x: U -> Support.Child<Index.At(n),Core.core_family(n,m),p> -> Empty,
    is_empty2: @+x: U -> Support.Child<Index.At(n),Core.core_family(n,m),p> -> Empty,
    cnts: @+x: U -> Structural.InHead(n,U,s,p,x) ->
      AbstractMultiplicity.CountInRange(Defaults.group_range(Syntax.effective_group(Family.group(Index.At(n),Core.row_at(n,m,p)))),0n)) ->
    Support.Holds(n,U,Core.core_family(n,m),s,p):
  finite_bounds_of(n,U,m,s,p,
    x => hx =>
      (0n,
       (empty_batched_iso(n,U,m,s,p,x,is_empty1(x)),
        (empty_batched_iso(n,U,m,s,p,x,is_empty2(x)),
         cnts(x,hx)))))

# ============================================================================
# Section 4: AST Group Descent, Glued Group Satisfaction & Descended Model Iff
# ============================================================================

def descend_groups(+ast: Traversal.AST, +root_fallback: Occurrence.At(ast), -U: Data,
    +s: Structural.Configuration<Core.entry_count(ast),U>) ->
    Graph.Code<Occurrence.At(ast),
      FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
      Vertex.Code<U>,Arrow.Code<U>>:
  Graph.compose(
    Occurrence.At(ast),
    FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
    Occurrence.At(ast),
    FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
    Vertex.Code<U>,Arrow.Code<U>,
    Groups.group_unlabel(ast,root_fallback),
    Bridge.interpret_ast_code(ast,root_fallback,U,s))

def descend_groups_reduct(+ast: Traversal.AST, +root_fallback: Occurrence.At(ast), -U: Data,
    +s: Structural.Configuration<Core.entry_count(ast),U>) ->
    Graph.Same(
      Occurrence.At(ast),
      FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
      Vertex.Code<U>,Arrow.Code<U>,
      Graph.compose(
        Occurrence.At(ast),
        FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
        Occurrence.At(ast),
        FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
        Vertex.Code<U>,Arrow.Code<U>,
        Groups.group_label(ast,root_fallback),
        descend_groups(ast,root_fallback,U,s)),
      Bridge.interpret_ast_code(ast,root_fallback,U,s)):
  (v => {==}, e => {==})

# Transport between CompileFamily.family_code(ast,root_fallback) and Core.core_family(n,erase_code).
type ChainCast<-C: Data, -fam: Family.Code<C>, -s0: C, -e0: C> is Data:
  ChainCast{
    +chain: Support.SuperChain<C,fam>,
    +start_eq: {Support.chain_start(C,fam,chain) == s0 : C},
    +end_eq: {Support.chain_end(C,fam,chain) == e0 : C}
  }

def super_at_congr_left_apply(-C: Data, +fam: Family.Code<C>, +c1: C, +c2: C, +opt: Maybe<&2,C>,
    ec: {c1 == c2 : C}, h: Family.SuperAt(C,fam,c2,opt)) ->
    Family.SuperAt(C,fam,c1,opt):
  match fam:
    case Family.Code{root,Fn.Code{lookup}}:
      Equal.trans(Maybe<&2,C>,
        Family.super(C,lookup(c1)),
        Family.super(C,lookup(c2)),
        opt,
        Equal.cong(C,Maybe<&2,C>,z => Family.super(C,lookup(z)),c1,c2,ec),
        h)

def chain_cast_gen_step(-C: Data, +fam1: Family.Code<C>, +fam2: Family.Code<C>,
    super_cast: @+c: C -> @+next: C -> Family.SuperAt(C,fam1,c,Some{next}) -> Family.SuperAt(C,fam2,c,Some{next}),
    +rest: Support.SuperChain<C,fam1>, +next: C,
    +edge: Family.SuperAt(C,fam1,Support.chain_end(C,fam1,rest),Some{next}),
    rec: ChainCast<C,fam2,Support.chain_start(C,fam1,rest),Support.chain_end(C,fam1,rest)>) ->
    ChainCast<C,fam2,Support.chain_start(C,fam1,Support.ChainTail{rest,next,edge}),next>:
  match rec:
    case ChainCast{rest2,hrs,hre}:
      +x0: C = Support.chain_end(C,fam1,rest)
      +rest2: Support.SuperChain<C,fam2> = rest2
      ChainCast{
        Support.ChainTail{
          rest2,next,
          super_at_congr_left_apply(C,fam2,Support.chain_end(C,fam2,rest2),x0,Some{next},hre,
            super_cast(x0,next,edge))},
        hrs,
        {==}
      }

def chain_steps(-C: Data, -fam: Family.Code<C>, ch: Support.SuperChain<C,fam>) -> Nat:
  match ch:
    case Support.ChainEnd{x}: 0n
    case Support.ChainTail{rest,next,edge}: Succ{chain_steps(C,fam,rest)}

def chain_cast_gen(-C: Data, +fam1: Family.Code<C>, +fam2: Family.Code<C>,
    +ch: Support.SuperChain<C,fam1>,
    casts: Structural.Copies(chain_steps(C,fam1,ch),
      @+c: C -> @+next: C -> Family.SuperAt(C,fam1,c,Some{next}) -> Family.SuperAt(C,fam2,c,Some{next}))) ->
    ChainCast<C,fam2,Support.chain_start(C,fam1,ch),Support.chain_end(C,fam1,ch)>:
  match ch:
    case Support.ChainEnd{x}: ChainCast{Support.ChainEnd{x},{==},{==}}
    case Support.ChainTail{rest,next,edge}:
      match casts:
        case (sc,sct):
          chain_cast_gen_step(C,fam1,fam2,sc,rest,next,edge,
            chain_cast_gen(C,fam1,fam2,rest,sct))

def anc_cast_gen_finish(-C: Data, +fam2: Family.Code<C>,
    +p: C, +a: C, +s0: C, +e0: C,
    +hs: {s0 == p : C}, +he: {e0 == a : C},
    cc: ChainCast<C,fam2,s0,e0>) ->
    Support.Ancestor<C,fam2,p,a>:
  match cc:
    case ChainCast{ch2,hrs,hre}:
      +ch2: Support.SuperChain<C,fam2> = ch2
      Support.Ancestor{
        ch2,
        Equal.trans(C,Support.chain_start(C,fam2,ch2),s0,p,hrs,hs),
        Equal.trans(C,Support.chain_end(C,fam2,ch2),e0,a,hre,he)
      }

def make_ast_to_core_super_casts(+ast: Traversal.AST, +root_fallback: Occurrence.At(ast), +k: Nat) ->
    Structural.Copies(k,
      @+c: Occurrence.At(ast) -> @+next: Occurrence.At(ast) ->
        Family.SuperAt(Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback),c,Some{next}) ->
        Family.SuperAt(Occurrence.At(ast),Core.core_family(Core.entry_count(ast),Core.erase_code(ast,root_fallback)),c,Some{next})):
  match k:
    case 0n: Unit{}
    case 1n+q:
      (c => next => edge =>
         Equal.trans(Maybe<&2,Occurrence.At(ast)>,
           Core.row_super(Core.entry_count(ast),Core.erase_code(ast,root_fallback),c),
           Family.super(Occurrence.At(ast),CompileFamily.row_at(ast,c)),
           Some{next},
           Equal.cong(Family.Row<Occurrence.At(ast)>,Maybe<&2,Occurrence.At(ast)>,Family.super(Occurrence.At(ast)),
             Core.row_at(Core.entry_count(ast),Core.erase_code(ast,root_fallback),c),
             CompileFamily.row_at(ast,c),
             Core.erase_row_eq(ast,root_fallback,c)),
           edge),
       make_ast_to_core_super_casts(ast,root_fallback,q))

def make_core_to_ast_super_casts(+ast: Traversal.AST, +root_fallback: Occurrence.At(ast), +k: Nat) ->
    Structural.Copies(k,
      @+c: Occurrence.At(ast) -> @+next: Occurrence.At(ast) ->
        Family.SuperAt(Occurrence.At(ast),Core.core_family(Core.entry_count(ast),Core.erase_code(ast,root_fallback)),c,Some{next}) ->
        Family.SuperAt(Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback),c,Some{next})):
  match k:
    case 0n: Unit{}
    case 1n+q:
      (c => next => edge =>
         Equal.trans(Maybe<&2,Occurrence.At(ast)>,
           Family.super(Occurrence.At(ast),CompileFamily.row_at(ast,c)),
           Core.row_super(Core.entry_count(ast),Core.erase_code(ast,root_fallback),c),
           Some{next},
           Equal.cong(Family.Row<Occurrence.At(ast)>,Maybe<&2,Occurrence.At(ast)>,Family.super(Occurrence.At(ast)),
             CompileFamily.row_at(ast,c),
             Core.row_at(Core.entry_count(ast),Core.erase_code(ast,root_fallback),c),
             Equal.sym(Family.Row<Occurrence.At(ast)>,
               Core.row_at(Core.entry_count(ast),Core.erase_code(ast,root_fallback),c),
               CompileFamily.row_at(ast,c),
               Core.erase_row_eq(ast,root_fallback,c))),
           edge),
       make_core_to_ast_super_casts(ast,root_fallback,q))

def anc_cast_gen(-C: Data, +fam1: Family.Code<C>, +fam2: Family.Code<C>,
    make_casts: @+k: Nat -> Structural.Copies(k,
      @+c: C -> @+next: C -> Family.SuperAt(C,fam1,c,Some{next}) -> Family.SuperAt(C,fam2,c,Some{next})),
    +p: C, +a: C,
    anc: Support.Ancestor<C,fam1,p,a>) ->
    Support.Ancestor<C,fam2,p,a>:
  match anc:
    case Support.Ancestor{ch,hs,he}:
      +ch: Support.SuperChain<C,fam1> = ch
      anc_cast_gen_finish(C,fam2,p,a,
        Support.chain_start(C,fam1,ch),
        Support.chain_end(C,fam1,ch),
        hs,he,chain_cast_gen(C,fam1,fam2,ch,make_casts(chain_steps(C,fam1,ch))))

def ast_anc_to_core(+ast: Traversal.AST, +root_fallback: Occurrence.At(ast),
    +p: Occurrence.At(ast), +a: Occurrence.At(ast),
    anc: Support.Ancestor<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback),p,a>) ->
    Support.Ancestor<Occurrence.At(ast),Core.core_family(Core.entry_count(ast),Core.erase_code(ast,root_fallback)),p,a>:
  anc_cast_gen(Occurrence.At(ast),
    CompileFamily.family_code(ast,root_fallback),
    Core.core_family(Core.entry_count(ast),Core.erase_code(ast,root_fallback)),
    k => make_ast_to_core_super_casts(ast,root_fallback,k),
    p,a,anc)

def core_anc_to_ast(+ast: Traversal.AST, +root_fallback: Occurrence.At(ast),
    +p: Occurrence.At(ast), +a: Occurrence.At(ast),
    anc: Support.Ancestor<Occurrence.At(ast),Core.core_family(Core.entry_count(ast),Core.erase_code(ast,root_fallback)),p,a>) ->
    Support.Ancestor<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback),p,a>:
  anc_cast_gen(Occurrence.At(ast),
    Core.core_family(Core.entry_count(ast),Core.erase_code(ast,root_fallback)),
    CompileFamily.family_code(ast,root_fallback),
    k => make_core_to_ast_super_casts(ast,root_fallback,k),
    p,a,anc)

def ast_group_diagram(+ast: Traversal.AST, +root_fallback: Occurrence.At(ast), -U: Data,
    +s: Structural.Configuration<Core.entry_count(ast),U>, +p: Occurrence.At(ast)) ->
    Graph.Code<Support.Vertex(Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback),p),
      Support.Edge<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback),p>,
      Vertex.Code<U>,Arrow.Code<U>>:
  Graph.compose(
    Support.Vertex(Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback),p),
    Support.Edge<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback),p>,
    Occurrence.At(ast),
    FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
    Vertex.Code<U>,Arrow.Code<U>,
    Support.binding_code(Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback),p),
    Bridge.interpret_ast_code(ast,root_fallback,U,s))

def map_slot_cast_head_arrow(+n: Nat, -U: Data, +m: Core.Core<n>, +s: Structural.Configuration<n,U>,
    +c: Index.At(n), -row1: Family.Row<Index.At(n)>, -row2: Family.Row<Index.At(n)>,
    er: {row1 == row2 : Family.Row<Index.At(n)>},
    +en: Slots.Enabled(FamilyRef.present(Index.At(n),Family.parent(Index.At(n),row1)))) ->
    {Interpret.ordinary_slot_arrow(n,U,m,s,c,
       Slots.Enabled(FamilyRef.present(Index.At(n),Family.parent(Index.At(n),row2))),
       Slots.Enabled(ShapeRoles.reference(FamilyRef.kind(Index.At(n),Family.reference(Index.At(n),row2)))),
       Bridge.map_slot_cast(Index.At(n),row1,row2,er,Slots.HeadMap{en})) ==
     Interpret.head_arrow(n,U,m,s,c) : Arrow.Code<U>}:
  %h@er :
    {Interpret.ordinary_slot_arrow(n,U,m,s,c,
       Slots.Enabled(FamilyRef.present(Index.At(n),Family.parent(Index.At(n),_))),
       Slots.Enabled(ShapeRoles.reference(FamilyRef.kind(Index.At(n),Family.reference(Index.At(n),_)))),
       Bridge.map_slot_cast(Index.At(n),row1,_,h,Slots.HeadMap{en})) ==
     Interpret.head_arrow(n,U,m,s,c) : Arrow.Code<U>}
  {==}

def RowAtRev(-C: Data, fam: Family.Code<C>, -p: C, -row_p: Family.Row<C>) -> Data:
  match fam:
    case Family.Code{root,Fn.Code{lookup}}:
      {lookup(p) == row_p : Family.Row<C>}

def map_id_ordinary_cast(-C: Data, +fam: Family.Code<C>, +c: C, +row_c: Family.Row<C>,
    +hrow: RowAtRev(C,fam,c,row_c),
    +slot: Slots.MapSlots<
      Slots.Enabled(FamilyRef.present(C,Family.parent(C,row_c))),
      Slots.Enabled(ShapeRoles.reference(FamilyRef.kind(C,Family.reference(C,row_c))))>) ->
    FamOcc.MapId<C,fam>:
  match fam:
    case Family.Code{root,Fn.Code{lookup}}:
      FamOcc.Ordinary{c,Family.MapBox{
        Bridge.map_slot_cast(C,row_c,lookup(c),Equal.sym(Family.Row<C>,lookup(c),row_c,hrow),slot)}}

def head_arrow_for_family_present(-C: Data, +fam: Family.Code<C>, +p: C, +ch: Support.Child<C,fam,p>,
    +row_c: Family.Row<C>, +hrow: RowAtRev(C,fam,Support.child_decl(C,fam,p,ch),row_c)) ->
    &en: Slots.Enabled(FamilyRef.present(C,Family.parent(C,row_c))) ->
      {Support.head_arrow_for_family(C,fam,p,ch) ==
       map_id_ordinary_cast(C,fam,Support.child_decl(C,fam,p,ch),row_c,hrow,Slots.HeadMap{en}) :
       FamOcc.MapId<C,fam>}:
  match fam:
    case Family.Code{root,Fn.Code{lookup}}:
      match ch:
        case Support.ChildNode{anc,decl,pe}:
          +fam0: Family.Code<C> = Family.Code{root,Fn.Code{lookup}}
          +decl: C = decl
          +a: C = Support.anc_val(C,fam0,p,anc)
          %hr@hrow :
            &en: Slots.Enabled(FamilyRef.present(C,Family.parent(C,_))) ->
              {Support.head_arrow_for_family(C,fam0,p,Support.ChildNode{anc,decl,pe}) ==
               map_id_ordinary_cast(C,fam0,decl,_,hr,Slots.HeadMap{en}) :
               FamOcc.MapId<C,fam0>}
          (Support.enabled_of_true(
             FamilyRef.present(C,Family.parent(C,lookup(decl))),
             Equal.cong(Maybe<&2,C>,Bool,FamilyRef.present(C),Family.parent(C,lookup(decl)),Some{a},pe)),
           {==})

def ast_head_edge_arrow_eq_step(+ast: Traversal.AST, +root_fallback: Occurrence.At(ast), -U: Data,
    +s: Structural.Configuration<Core.entry_count(ast),U>, +p: Occurrence.At(ast),
    +ch: Support.Child<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback),p>,
    pack: &en: Slots.Enabled(FamilyRef.present(Occurrence.At(ast),
      Family.parent(Occurrence.At(ast),CompileFamily.row_at(ast,
        Support.child_decl(Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback),p,ch))))) ->
      {Support.head_arrow_for_family(Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback),p,ch) ==
       map_id_ordinary_cast(Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback),
         Support.child_decl(Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback),p,ch),
         CompileFamily.row_at(ast,Support.child_decl(Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback),p,ch)),
         {==},Slots.HeadMap{en}) :
       FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>}) ->
    {Interpret.interpret_edge(Core.entry_count(ast),U,Core.erase_code(ast,root_fallback),s,
       Bridge.ast_to_core_edge(ast,root_fallback,
         Support.bound_edge(Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback),p,Support.HeadEdge{ch}))) ==
     Interpret.head_arrow(Core.entry_count(ast),U,Core.erase_code(ast,root_fallback),s,
       Support.child_decl(Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback),p,ch)) : Arrow.Code<U>}:
  match pack:
    case (+en,heq):
      +n: Nat = Core.entry_count(ast)
      +m: Core.Core<n> = Core.erase_code(ast,root_fallback)
      +fam: Family.Code<Occurrence.At(ast)> = CompileFamily.family_code(ast,root_fallback)
      +decl: Occurrence.At(ast) = Support.child_decl(Occurrence.At(ast),fam,p,ch)
      Equal.trans(Arrow.Code<U>,
        Interpret.interpret_edge(n,U,m,s,Bridge.ast_to_core_edge(ast,root_fallback,Support.head_arrow_for_family(Occurrence.At(ast),fam,p,ch))),
        Interpret.interpret_edge(n,U,m,s,Bridge.ast_to_core_edge(ast,root_fallback,
          FamOcc.Ordinary{decl,Family.MapBox{Slots.HeadMap{en}}})),
        Interpret.head_arrow(n,U,m,s,decl),
        Equal.cong(FamOcc.MapId<Occurrence.At(ast),fam>,Arrow.Code<U>,
          e => Interpret.interpret_edge(n,U,m,s,Bridge.ast_to_core_edge(ast,root_fallback,e)),
          Support.head_arrow_for_family(Occurrence.At(ast),fam,p,ch),
          FamOcc.Ordinary{decl,Family.MapBox{Slots.HeadMap{en}}},
          heq),
        map_slot_cast_head_arrow(n,U,m,s,decl,
          CompileFamily.row_at(ast,decl),Core.row_at(n,m,decl),
          Equal.sym(Family.Row<Occurrence.At(ast)>,Core.row_at(n,m,decl),CompileFamily.row_at(ast,decl),
            Core.erase_row_eq(ast,root_fallback,decl)),
          en))

def ast_head_edge_arrow_eq(+ast: Traversal.AST, +root_fallback: Occurrence.At(ast), -U: Data,
    +s: Structural.Configuration<Core.entry_count(ast),U>, +p: Occurrence.At(ast),
    +ch: Support.Child<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback),p>) ->
    {Interpret.interpret_edge(Core.entry_count(ast),U,Core.erase_code(ast,root_fallback),s,
       Bridge.ast_to_core_edge(ast,root_fallback,
         Support.bound_edge(Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback),p,Support.HeadEdge{ch}))) ==
     Interpret.head_arrow(Core.entry_count(ast),U,Core.erase_code(ast,root_fallback),s,
       Support.child_decl(Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback),p,ch)) : Arrow.Code<U>}:
  +fam: Family.Code<Occurrence.At(ast)> = CompileFamily.family_code(ast,root_fallback)
  +decl: Occurrence.At(ast) = Support.child_decl(Occurrence.At(ast),fam,p,ch)
  ast_head_edge_arrow_eq_step(ast,root_fallback,U,s,p,ch,
    head_arrow_for_family_present(Occurrence.At(ast),fam,p,ch,CompileFamily.row_at(ast,decl),{==}))

def ast_group_head_fn_at(+ast: Traversal.AST, +root_fallback: Occurrence.At(ast), -U: Data,
    +s: Structural.Configuration<Core.entry_count(ast),U>, +p: Occurrence.At(ast),
    +ch: Support.Child<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback),p>) ->
    Support.FnAtData(Support.Edge<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback),p>,Arrow.Code<U>,
      Graph.edge_code(Support.Vertex(Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback),p),
        Support.Edge<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback),p>,
        Vertex.Code<U>,Arrow.Code<U>,
        ast_group_diagram(ast,root_fallback,U,s,p)),
      Support.HeadEdge{ch},
      Interpret.head_arrow(Core.entry_count(ast),U,Core.erase_code(ast,root_fallback),s,
        Support.child_decl(Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback),p,ch))):
  Equal.sym(Arrow.Code<U>,
    Interpret.interpret_edge(Core.entry_count(ast),U,Core.erase_code(ast,root_fallback),s,
      Bridge.ast_to_core_edge(ast,root_fallback,
        Support.bound_edge(Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback),p,Support.HeadEdge{ch}))),
    Interpret.head_arrow(Core.entry_count(ast),U,Core.erase_code(ast,root_fallback),s,
      Support.child_decl(Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback),p,ch)),
    ast_head_edge_arrow_eq(ast,root_fallback,U,s,p,ch))

def ast_obj_to_child_fiber(+ast: Traversal.AST, +root_fallback: Occurrence.At(ast), -U: Data,
    +s: Structural.Configuration<Core.entry_count(ast),U>, +p: Occurrence.At(ast), +x: U,
    +w: Support.ObjectsFiber<Occurrence.At(ast),U,CompileFamily.family_code(ast,root_fallback),p,
      ast_group_diagram(ast,root_fallback,U,s,p),x>) ->
    Support.ChildObjectsFiber<Core.entry_count(ast),U,CompileFamily.family_code(ast,root_fallback),s,p,x>:
  objects_fiber_to_child_fiber_gen(Core.entry_count(ast),U,Core.erase_code(ast,root_fallback),s,
    CompileFamily.family_code(ast,root_fallback),p,
    ast_group_diagram(ast,root_fallback,U,s,p),
    ch => ast_group_head_fn_at(ast,root_fallback,U,s,p,ch),
    x,w)

def ast_obj_to_child_fiber_key(+ast: Traversal.AST, +root_fallback: Occurrence.At(ast), -U: Data,
    +s: Structural.Configuration<Core.entry_count(ast),U>, +p: Occurrence.At(ast), +x: U,
    +w: Support.ObjectsFiber<Occurrence.At(ast),U,CompileFamily.family_code(ast,root_fallback),p,
      ast_group_diagram(ast,root_fallback,U,s,p),x>) ->
    {Support.child_objects_obj(Core.entry_count(ast),U,CompileFamily.family_code(ast,root_fallback),s,p,x,
       ast_obj_to_child_fiber(ast,root_fallback,U,s,p,x,w)) ==
     Support.objects_fiber_obj(Occurrence.At(ast),U,CompileFamily.family_code(ast,root_fallback),p,
       ast_group_diagram(ast,root_fallback,U,s,p),x,w) : U}:
  objects_fiber_to_child_fiber_gen_key(Core.entry_count(ast),U,Core.erase_code(ast,root_fallback),s,
    CompileFamily.family_code(ast,root_fallback),p,
    ast_group_diagram(ast,root_fallback,U,s,p),
    ch => ast_group_head_fn_at(ast,root_fallback,U,s,p,ch),
    x,w)

def child_to_obj_fiber_heads_gen(+n: Nat, -U: Data, +m: Core.Core<n>, +s: Structural.Configuration<n,U>,
    +fam: Family.Code<Index.At(n)>, +p: Index.At(n),
    +d: Graph.Code<Support.Vertex(Index.At(n),fam,p),Support.Edge<Index.At(n),fam,p>,Vertex.Code<U>,Arrow.Code<U>>,
    parent_cast: @+c: Index.At(n) -> @+a: Index.At(n) ->
      Family.ParentAt(Index.At(n),fam,c,Some{a}) -> {Core.row_parent(n,m,c) == Some{a} : Maybe<&2,Index.At(n)>},
    head_eq: @+ch: Support.Child<Index.At(n),fam,p> ->
      Support.FnAtData(Support.Edge<Index.At(n),fam,p>,Arrow.Code<U>,
        Graph.edge_code(Support.Vertex(Index.At(n),fam,p),Support.Edge<Index.At(n),fam,p>,Vertex.Code<U>,Arrow.Code<U>,d),
        Support.HeadEdge{ch},
        Interpret.head_arrow(n,U,m,s,Support.child_decl(Index.At(n),fam,p,ch))),
    +x: U,
    +w: Support.ChildObjectsFiber<n,U,fam,s,p,x>,
    hx_a: Structural.InHead(n,U,s,child_witness_anc(n,U,fam,s,p,x,w),x),
    hy_c: Structural.InHead(n,U,s,child_witness_decl(n,U,fam,s,p,x,w),
      Support.child_objects_obj(n,U,fam,s,p,x,w))) ->
    Support.ObjectsFiber<Index.At(n),U,fam,p,d,x>:
  match w:
    case Support.ChildObjectWitness{a,ha,c,pe,y,hcont}:
      +a: Index.At(n) = a
      +c: Index.At(n) = c
      +y: U = y
      +pe: Family.ParentAt(Index.At(n),fam,c,Some{a}) = pe
      +ch_node: Support.Child<Index.At(n),fam,p> = Support.ChildNode{Support.AncNode{a,ha},c,pe}
      Support.ObjectsWitness{
        ch_node,y,
        Interpret.head_arrow(n,U,m,s,c),
        head_eq(ch_node),
        head_arrow_mem_of_heads(n,U,m,s,c,a,parent_cast(c,a,pe),x,y,hx_a,hy_c,hcont)
      }

def child_to_obj_fiber_key_gen(+n: Nat, -U: Data, +m: Core.Core<n>, +s: Structural.Configuration<n,U>,
    +fam: Family.Code<Index.At(n)>, +p: Index.At(n),
    +d: Graph.Code<Support.Vertex(Index.At(n),fam,p),Support.Edge<Index.At(n),fam,p>,Vertex.Code<U>,Arrow.Code<U>>,
    parent_cast: @+c: Index.At(n) -> @+a: Index.At(n) ->
      Family.ParentAt(Index.At(n),fam,c,Some{a}) -> {Core.row_parent(n,m,c) == Some{a} : Maybe<&2,Index.At(n)>},
    head_eq: @+ch: Support.Child<Index.At(n),fam,p> ->
      Support.FnAtData(Support.Edge<Index.At(n),fam,p>,Arrow.Code<U>,
        Graph.edge_code(Support.Vertex(Index.At(n),fam,p),Support.Edge<Index.At(n),fam,p>,Vertex.Code<U>,Arrow.Code<U>,d),
        Support.HeadEdge{ch},
        Interpret.head_arrow(n,U,m,s,Support.child_decl(Index.At(n),fam,p,ch))),
    +x: U,
    +w: Support.ChildObjectsFiber<n,U,fam,s,p,x>,
    +hx_a: Structural.InHead(n,U,s,child_witness_anc(n,U,fam,s,p,x,w),x),
    +hy_c: Structural.InHead(n,U,s,child_witness_decl(n,U,fam,s,p,x,w),
      Support.child_objects_obj(n,U,fam,s,p,x,w))) ->
    {Support.child_objects_obj(n,U,fam,s,p,x,w) ==
     Support.objects_fiber_obj(Index.At(n),U,fam,p,d,x,
       child_to_obj_fiber_heads_gen(n,U,m,s,fam,p,d,parent_cast,head_eq,x,w,hx_a,hy_c)) : U}:
  match w:
    case Support.ChildObjectWitness{a,ha,c,pe,y,hcont}: {==}

def ast_parent_to_core(+ast: Traversal.AST, +root_fallback: Occurrence.At(ast),
    +c: Occurrence.At(ast), +a: Occurrence.At(ast),
    pe: Family.ParentAt(Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback),c,Some{a})) ->
    {Core.row_parent(Core.entry_count(ast),Core.erase_code(ast,root_fallback),c) == Some{a} : Maybe<&2,Occurrence.At(ast)>}:
  Equal.trans(Maybe<&2,Occurrence.At(ast)>,
    Core.row_parent(Core.entry_count(ast),Core.erase_code(ast,root_fallback),c),
    Family.parent(Occurrence.At(ast),CompileFamily.row_at(ast,c)),
    Some{a},
    Equal.cong(Family.Row<Occurrence.At(ast)>,Maybe<&2,Occurrence.At(ast)>,Family.parent(Occurrence.At(ast)),
      Core.row_at(Core.entry_count(ast),Core.erase_code(ast,root_fallback),c),
      CompileFamily.row_at(ast,c),
      Core.erase_row_eq(ast,root_fallback,c)),
    pe)

def ast_child_to_obj_fiber_heads(+ast: Traversal.AST, +root_fallback: Occurrence.At(ast), -U: Data,
    +s: Structural.Configuration<Core.entry_count(ast),U>, +p: Occurrence.At(ast), +x: U,
    +w: Support.ChildObjectsFiber<Core.entry_count(ast),U,CompileFamily.family_code(ast,root_fallback),s,p,x>,
    hx_a: Structural.InHead(Core.entry_count(ast),U,s,
      child_witness_anc(Core.entry_count(ast),U,CompileFamily.family_code(ast,root_fallback),s,p,x,w),x),
    hy_c: Structural.InHead(Core.entry_count(ast),U,s,
      child_witness_decl(Core.entry_count(ast),U,CompileFamily.family_code(ast,root_fallback),s,p,x,w),
      Support.child_objects_obj(Core.entry_count(ast),U,CompileFamily.family_code(ast,root_fallback),s,p,x,w))) ->
    Support.ObjectsFiber<Occurrence.At(ast),U,CompileFamily.family_code(ast,root_fallback),p,
      ast_group_diagram(ast,root_fallback,U,s,p),x>:
  child_to_obj_fiber_heads_gen(Core.entry_count(ast),U,Core.erase_code(ast,root_fallback),s,
    CompileFamily.family_code(ast,root_fallback),p,
    ast_group_diagram(ast,root_fallback,U,s,p),
    c => a => pe => ast_parent_to_core(ast,root_fallback,c,a,pe),
    ch => ast_group_head_fn_at(ast,root_fallback,U,s,p,ch),
    x,w,hx_a,hy_c)

def ast_child_to_obj_fiber_key(+ast: Traversal.AST, +root_fallback: Occurrence.At(ast), -U: Data,
    +s: Structural.Configuration<Core.entry_count(ast),U>, +p: Occurrence.At(ast), +x: U,
    +w: Support.ChildObjectsFiber<Core.entry_count(ast),U,CompileFamily.family_code(ast,root_fallback),s,p,x>,
    +hx_a: Structural.InHead(Core.entry_count(ast),U,s,
      child_witness_anc(Core.entry_count(ast),U,CompileFamily.family_code(ast,root_fallback),s,p,x,w),x),
    +hy_c: Structural.InHead(Core.entry_count(ast),U,s,
      child_witness_decl(Core.entry_count(ast),U,CompileFamily.family_code(ast,root_fallback),s,p,x,w),
      Support.child_objects_obj(Core.entry_count(ast),U,CompileFamily.family_code(ast,root_fallback),s,p,x,w))) ->
    {Support.child_objects_obj(Core.entry_count(ast),U,CompileFamily.family_code(ast,root_fallback),s,p,x,w) ==
     Support.objects_fiber_obj(Occurrence.At(ast),U,CompileFamily.family_code(ast,root_fallback),p,
       ast_group_diagram(ast,root_fallback,U,s,p),x,
       ast_child_to_obj_fiber_heads(ast,root_fallback,U,s,p,x,w,hx_a,hy_c)) : U}:
  child_to_obj_fiber_key_gen(Core.entry_count(ast),U,Core.erase_code(ast,root_fallback),s,
    CompileFamily.family_code(ast,root_fallback),p,
    ast_group_diagram(ast,root_fallback,U,s,p),
    c => a => pe => ast_parent_to_core(ast,root_fallback,c,a,pe),
    ch => ast_group_head_fn_at(ast,root_fallback,U,s,p,ch),
    x,w,hx_a,hy_c)

def ast_obj_to_child_code(+ast: Traversal.AST, +root_fallback: Occurrence.At(ast), -U: Data,
    +s: Structural.Configuration<Core.entry_count(ast),U>, +p: Occurrence.At(ast), +x: U) ->
    Iso.Code<
      Support.ObjectsFiber<Occurrence.At(ast),U,CompileFamily.family_code(ast,root_fallback),p,ast_group_diagram(ast,root_fallback,U,s,p),x>,
      Support.ChildObjectsFiber<Core.entry_count(ast),U,CompileFamily.family_code(ast,root_fallback),s,p,x>>:
  Iso.Code{w => cw =>
    {Support.objects_fiber_obj(Occurrence.At(ast),U,CompileFamily.family_code(ast,root_fallback),p,ast_group_diagram(ast,root_fallback,U,s,p),x,w) ==
     Support.child_objects_obj(Core.entry_count(ast),U,CompileFamily.family_code(ast,root_fallback),s,p,x,cw) : U}}

def ast_obj_to_child_batch_step(+ast: Traversal.AST, +root_fallback: Occurrence.At(ast), -U: Data,
    +s: Structural.Configuration<Core.entry_count(ast),U>, +p: Occurrence.At(ast), +x: U, +q: Nat,
    +w: Support.ObjectsFiber<Occurrence.At(ast),U,CompileFamily.family_code(ast,root_fallback),p,ast_group_diagram(ast,root_fallback,U,s,p),x>,
    +wt: Finite.Vec(Support.ObjectsFiber<Occurrence.At(ast),U,CompileFamily.family_code(ast,root_fallback),p,ast_group_diagram(ast,root_fallback,U,s,p),x>,q),
    rec: Batch.ForwardAt(Unit,Unit,
      Support.ObjectsFiber<Occurrence.At(ast),U,CompileFamily.family_code(ast,root_fallback),p,ast_group_diagram(ast,root_fallback,U,s,p),x>,
      Support.ChildObjectsFiber<Core.entry_count(ast),U,CompileFamily.family_code(ast,root_fallback),s,p,x>,
      Embedding.point(Support.ObjectsFiber<Occurrence.At(ast),U,CompileFamily.family_code(ast,root_fallback),p,ast_group_diagram(ast,root_fallback,U,s,p),x>),
      Embedding.point(Support.ChildObjectsFiber<Core.entry_count(ast),U,CompileFamily.family_code(ast,root_fallback),s,p,x>),
      ast_obj_to_child_code(ast,root_fallback,U,s,p,x),q,wt)) ->
    Batch.ForwardAt(Unit,Unit,
      Support.ObjectsFiber<Occurrence.At(ast),U,CompileFamily.family_code(ast,root_fallback),p,ast_group_diagram(ast,root_fallback,U,s,p),x>,
      Support.ChildObjectsFiber<Core.entry_count(ast),U,CompileFamily.family_code(ast,root_fallback),s,p,x>,
      Embedding.point(Support.ObjectsFiber<Occurrence.At(ast),U,CompileFamily.family_code(ast,root_fallback),p,ast_group_diagram(ast,root_fallback,U,s,p),x>),
      Embedding.point(Support.ChildObjectsFiber<Core.entry_count(ast),U,CompileFamily.family_code(ast,root_fallback),s,p,x>),
      ast_obj_to_child_code(ast,root_fallback,U,s,p,x),1n+q,Finite.Cell{w,wt}):
  match rec:
    case (+ys,rels):
      +cw: Support.ChildObjectsFiber<Core.entry_count(ast),U,CompileFamily.family_code(ast,root_fallback),s,p,x> =
        ast_obj_to_child_fiber(ast,root_fallback,U,s,p,x,w)
      (Finite.Cell{cw,ys},
       Finite.Cell{
         Iso.Rel{
           Iso.Witness{Equal.sym(U,
             Support.child_objects_obj(Core.entry_count(ast),U,CompileFamily.family_code(ast,root_fallback),s,p,x,cw),
             Support.objects_fiber_obj(Occurrence.At(ast),U,CompileFamily.family_code(ast,root_fallback),p,ast_group_diagram(ast,root_fallback,U,s,p),x,w),
             ast_obj_to_child_fiber_key(ast,root_fallback,U,s,p,x,w))},
           Ends.Ends{{==},{==}}},
         rels})

def ast_obj_to_child_batch(+ast: Traversal.AST, +root_fallback: Occurrence.At(ast), -U: Data,
    +s: Structural.Configuration<Core.entry_count(ast),U>, +p: Occurrence.At(ast), +x: U, +len: Nat,
    +ws: Finite.Vec(Support.ObjectsFiber<Occurrence.At(ast),U,CompileFamily.family_code(ast,root_fallback),p,ast_group_diagram(ast,root_fallback,U,s,p),x>,len)) ->
    Batch.ForwardAt(Unit,Unit,
      Support.ObjectsFiber<Occurrence.At(ast),U,CompileFamily.family_code(ast,root_fallback),p,ast_group_diagram(ast,root_fallback,U,s,p),x>,
      Support.ChildObjectsFiber<Core.entry_count(ast),U,CompileFamily.family_code(ast,root_fallback),s,p,x>,
      Embedding.point(Support.ObjectsFiber<Occurrence.At(ast),U,CompileFamily.family_code(ast,root_fallback),p,ast_group_diagram(ast,root_fallback,U,s,p),x>),
      Embedding.point(Support.ChildObjectsFiber<Core.entry_count(ast),U,CompileFamily.family_code(ast,root_fallback),s,p,x>),
      ast_obj_to_child_code(ast,root_fallback,U,s,p,x),len,ws):
  match len:
    case 0n: (Unit{},Unit{})
    case 1n+q:
      match ws:
        case Finite.Cell{w,wt}:
          ast_obj_to_child_batch_step(ast,root_fallback,U,s,p,x,q,w,wt,
            ast_obj_to_child_batch(ast,root_fallback,U,s,p,x,q,wt))

def ast_obj_to_child_embedding(+ast: Traversal.AST, +root_fallback: Occurrence.At(ast), -U: Data,
    +s: Structural.Configuration<Core.entry_count(ast),U>, +p: Occurrence.At(ast), +x: U) ->
    Embedding.Embedding<
      Support.ObjectsFiber<Occurrence.At(ast),U,CompileFamily.family_code(ast,root_fallback),p,ast_group_diagram(ast,root_fallback,U,s,p),x>,
      Support.ChildObjectsFiber<Core.entry_count(ast),U,CompileFamily.family_code(ast,root_fallback),s,p,x>,
      U,U,
      Support.objects_fiber_key(Occurrence.At(ast),U,CompileFamily.family_code(ast,root_fallback),p,ast_group_diagram(ast,root_fallback,U,s,p),x),
      Support.child_objects_key(Core.entry_count(ast),U,CompileFamily.family_code(ast,root_fallback),s,p,x)>:
  Embedding.Embedding{
    ast_obj_to_child_code(ast,root_fallback,U,s,p,x),
    len => ws => ast_obj_to_child_batch(ast,root_fallback,U,s,p,x,len,ws),
    x1 => x2 => y1 => y2 => same => r1 => r2 =>
      same_key_rel_out(
        Support.ObjectsFiber<Occurrence.At(ast),U,CompileFamily.family_code(ast,root_fallback),p,ast_group_diagram(ast,root_fallback,U,s,p),x>,
        Support.ChildObjectsFiber<Core.entry_count(ast),U,CompileFamily.family_code(ast,root_fallback),s,p,x>,
        U,
        Support.objects_fiber_key(Occurrence.At(ast),U,CompileFamily.family_code(ast,root_fallback),p,ast_group_diagram(ast,root_fallback,U,s,p),x),
        Support.child_objects_key(Core.entry_count(ast),U,CompileFamily.family_code(ast,root_fallback),s,p,x),
        x1,x2,y1,y2,same,r1,r2),
    x1 => x2 => y1 => y2 => same => r1 => r2 =>
      same_key_rel_into(
        Support.ObjectsFiber<Occurrence.At(ast),U,CompileFamily.family_code(ast,root_fallback),p,ast_group_diagram(ast,root_fallback,U,s,p),x>,
        Support.ChildObjectsFiber<Core.entry_count(ast),U,CompileFamily.family_code(ast,root_fallback),s,p,x>,
        U,
        Support.objects_fiber_key(Occurrence.At(ast),U,CompileFamily.family_code(ast,root_fallback),p,ast_group_diagram(ast,root_fallback,U,s,p),x),
        Support.child_objects_key(Core.entry_count(ast),U,CompileFamily.family_code(ast,root_fallback),s,p,x),
        x1,x2,y1,y2,same,r1,r2)
  }

def ast_child_to_obj_code(+ast: Traversal.AST, +root_fallback: Occurrence.At(ast), -U: Data,
    +s: Structural.Configuration<Core.entry_count(ast),U>, +p: Occurrence.At(ast), +x: U) ->
    Iso.Code<
      Support.ChildObjectsFiber<Core.entry_count(ast),U,CompileFamily.family_code(ast,root_fallback),s,p,x>,
      Support.ObjectsFiber<Occurrence.At(ast),U,CompileFamily.family_code(ast,root_fallback),p,ast_group_diagram(ast,root_fallback,U,s,p),x>>:
  Iso.Code{cw => w =>
    {Support.child_objects_obj(Core.entry_count(ast),U,CompileFamily.family_code(ast,root_fallback),s,p,x,cw) ==
     Support.objects_fiber_obj(Occurrence.At(ast),U,CompileFamily.family_code(ast,root_fallback),p,ast_group_diagram(ast,root_fallback,U,s,p),x,w) : U}}

def ast_child_to_obj_batch_step(+ast: Traversal.AST, +root_fallback: Occurrence.At(ast), -U: Data,
    +s: Structural.Configuration<Core.entry_count(ast),U>, +p: Occurrence.At(ast), +x: U, +q: Nat,
    +w: Support.ChildObjectsFiber<Core.entry_count(ast),U,CompileFamily.family_code(ast,root_fallback),s,p,x>,
    +wt: Finite.Vec(Support.ChildObjectsFiber<Core.entry_count(ast),U,CompileFamily.family_code(ast,root_fallback),s,p,x>,q),
    +hx_a: Structural.InHead(Core.entry_count(ast),U,s,
      child_witness_anc(Core.entry_count(ast),U,CompileFamily.family_code(ast,root_fallback),s,p,x,w),x),
    +hy_c: Structural.InHead(Core.entry_count(ast),U,s,
      child_witness_decl(Core.entry_count(ast),U,CompileFamily.family_code(ast,root_fallback),s,p,x,w),
      Support.child_objects_obj(Core.entry_count(ast),U,CompileFamily.family_code(ast,root_fallback),s,p,x,w)),
    rec: Batch.ForwardAt(Unit,Unit,
      Support.ChildObjectsFiber<Core.entry_count(ast),U,CompileFamily.family_code(ast,root_fallback),s,p,x>,
      Support.ObjectsFiber<Occurrence.At(ast),U,CompileFamily.family_code(ast,root_fallback),p,ast_group_diagram(ast,root_fallback,U,s,p),x>,
      Embedding.point(Support.ChildObjectsFiber<Core.entry_count(ast),U,CompileFamily.family_code(ast,root_fallback),s,p,x>),
      Embedding.point(Support.ObjectsFiber<Occurrence.At(ast),U,CompileFamily.family_code(ast,root_fallback),p,ast_group_diagram(ast,root_fallback,U,s,p),x>),
      ast_child_to_obj_code(ast,root_fallback,U,s,p,x),q,wt)) ->
    Batch.ForwardAt(Unit,Unit,
      Support.ChildObjectsFiber<Core.entry_count(ast),U,CompileFamily.family_code(ast,root_fallback),s,p,x>,
      Support.ObjectsFiber<Occurrence.At(ast),U,CompileFamily.family_code(ast,root_fallback),p,ast_group_diagram(ast,root_fallback,U,s,p),x>,
      Embedding.point(Support.ChildObjectsFiber<Core.entry_count(ast),U,CompileFamily.family_code(ast,root_fallback),s,p,x>),
      Embedding.point(Support.ObjectsFiber<Occurrence.At(ast),U,CompileFamily.family_code(ast,root_fallback),p,ast_group_diagram(ast,root_fallback,U,s,p),x>),
      ast_child_to_obj_code(ast,root_fallback,U,s,p,x),1n+q,Finite.Cell{w,wt}):
  match rec:
    case (+ys,rels):
      +ow: Support.ObjectsFiber<Occurrence.At(ast),U,CompileFamily.family_code(ast,root_fallback),p,ast_group_diagram(ast,root_fallback,U,s,p),x> =
        ast_child_to_obj_fiber_heads(ast,root_fallback,U,s,p,x,w,hx_a,hy_c)
      (Finite.Cell{ow,ys},
       Finite.Cell{
         Iso.Rel{
           Iso.Witness{ast_child_to_obj_fiber_key(ast,root_fallback,U,s,p,x,w,hx_a,hy_c)},
           Ends.Ends{{==},{==}}},
         rels})

def ast_child_to_obj_batch(+ast: Traversal.AST, +root_fallback: Occurrence.At(ast), -U: Data,
    +s: Structural.Configuration<Core.entry_count(ast),U>, +p: Occurrence.At(ast), +x: U, +len: Nat,
    +ws: Finite.Vec(Support.ChildObjectsFiber<Core.entry_count(ast),U,CompileFamily.family_code(ast,root_fallback),s,p,x>,len),
    +tvec: ChildTypedVec(Core.entry_count(ast),U,CompileFamily.family_code(ast,root_fallback),s,p,x,len,ws)) ->
    Batch.ForwardAt(Unit,Unit,
      Support.ChildObjectsFiber<Core.entry_count(ast),U,CompileFamily.family_code(ast,root_fallback),s,p,x>,
      Support.ObjectsFiber<Occurrence.At(ast),U,CompileFamily.family_code(ast,root_fallback),p,ast_group_diagram(ast,root_fallback,U,s,p),x>,
      Embedding.point(Support.ChildObjectsFiber<Core.entry_count(ast),U,CompileFamily.family_code(ast,root_fallback),s,p,x>),
      Embedding.point(Support.ObjectsFiber<Occurrence.At(ast),U,CompileFamily.family_code(ast,root_fallback),p,ast_group_diagram(ast,root_fallback,U,s,p),x>),
      ast_child_to_obj_code(ast,root_fallback,U,s,p,x),len,ws):
  match len:
    case 0n: (Unit{},Unit{})
    case 1n+q:
      match ws:
        case Finite.Cell{w,wt}:
          match tvec:
            case Finite.Cell{Pair.LinkPair{hx_a,hy_c},tt}:
              ast_child_to_obj_batch_step(ast,root_fallback,U,s,p,x,q,w,wt,hx_a,hy_c,
                ast_child_to_obj_batch(ast,root_fallback,U,s,p,x,q,wt,tt))

def ast_child_to_obj_embedding(+ast: Traversal.AST, +root_fallback: Occurrence.At(ast), -U: Data,
    +s: Structural.Configuration<Core.entry_count(ast),U>, +p: Occurrence.At(ast), +x: U,
    bct_x: @+len: Nat -> @+ws: Finite.Vec(Support.ChildObjectsFiber<Core.entry_count(ast),U,CompileFamily.family_code(ast,root_fallback),s,p,x>,len) ->
      ChildTypedVec(Core.entry_count(ast),U,CompileFamily.family_code(ast,root_fallback),s,p,x,len,ws)) ->
    Embedding.Embedding<
      Support.ChildObjectsFiber<Core.entry_count(ast),U,CompileFamily.family_code(ast,root_fallback),s,p,x>,
      Support.ObjectsFiber<Occurrence.At(ast),U,CompileFamily.family_code(ast,root_fallback),p,ast_group_diagram(ast,root_fallback,U,s,p),x>,
      U,U,
      Support.child_objects_key(Core.entry_count(ast),U,CompileFamily.family_code(ast,root_fallback),s,p,x),
      Support.objects_fiber_key(Occurrence.At(ast),U,CompileFamily.family_code(ast,root_fallback),p,ast_group_diagram(ast,root_fallback,U,s,p),x)>:
  Embedding.Embedding{
    ast_child_to_obj_code(ast,root_fallback,U,s,p,x),
    len => ws => ast_child_to_obj_batch(ast,root_fallback,U,s,p,x,len,ws,bct_x(len,ws)),
    x1 => x2 => y1 => y2 => same => r1 => r2 =>
      same_key_rel_out(
        Support.ChildObjectsFiber<Core.entry_count(ast),U,CompileFamily.family_code(ast,root_fallback),s,p,x>,
        Support.ObjectsFiber<Occurrence.At(ast),U,CompileFamily.family_code(ast,root_fallback),p,ast_group_diagram(ast,root_fallback,U,s,p),x>,
        U,
        Support.child_objects_key(Core.entry_count(ast),U,CompileFamily.family_code(ast,root_fallback),s,p,x),
        Support.objects_fiber_key(Occurrence.At(ast),U,CompileFamily.family_code(ast,root_fallback),p,ast_group_diagram(ast,root_fallback,U,s,p),x),
        x1,x2,y1,y2,same,r1,r2),
    x1 => x2 => y1 => y2 => same => r1 => r2 =>
      same_key_rel_into(
        Support.ChildObjectsFiber<Core.entry_count(ast),U,CompileFamily.family_code(ast,root_fallback),s,p,x>,
        Support.ObjectsFiber<Occurrence.At(ast),U,CompileFamily.family_code(ast,root_fallback),p,ast_group_diagram(ast,root_fallback,U,s,p),x>,
        U,
        Support.child_objects_key(Core.entry_count(ast),U,CompileFamily.family_code(ast,root_fallback),s,p,x),
        Support.objects_fiber_key(Occurrence.At(ast),U,CompileFamily.family_code(ast,root_fallback),p,ast_group_diagram(ast,root_fallback,U,s,p),x),
        x1,x2,y1,y2,same,r1,r2)
  }

def group_in_range_transport_gen(-C: Data, -H1: Data, -H2: Data, -U: Data,
    +family: Family.Code<C>, +p: C,
    +row_p: Family.Row<C>, +hrow_p: RowAt(C,family,p,row_p),
    +key1: Fn.Code<H1,U>, +key2: Fn.Code<H2,U>,
    emb12: Embedding.Embedding<H1,H2,U,U,key1,key2>,
    emb21: Embedding.Embedding<H2,H1,U,U,key2,key1>,
    gbox: Support.GroupInRange(C,H1,U,family,p,key1)) ->
    Support.GroupInRange(C,H2,U,family,p,key2):
  match family:
    case Family.Code{root,Fn.Code{lookup}}:
      match gbox:
        case Support.GroupRangeBox{bounds}:
          Support.GroupRangeBox{
            cast_in_range_row(C,H2,U,row_p,lookup(p),key2,hrow_p,
              Range.transport(H1,H2,U,U,key1,key2,
                Defaults.group_range(Syntax.effective_group(Family.group(C,row_p))),
                emb12,emb21,
                cast_in_range_row(C,H1,U,lookup(p),row_p,key1,
                  Equal.sym(Family.Row<C>,row_p,lookup(p),hrow_p),
                  bounds)))}

def ast_raw_to_box(+ast: Traversal.AST, +root_fallback: Occurrence.At(ast), -U: Data,
    +s: Structural.Configuration<Core.entry_count(ast),U>, +p: Occurrence.At(ast), +x: U,
    bct_x: @+len: Nat -> @+ws: Finite.Vec(Support.ChildObjectsFiber<Core.entry_count(ast),U,CompileFamily.family_code(ast,root_fallback),s,p,x>,len) ->
      ChildTypedVec(Core.entry_count(ast),U,CompileFamily.family_code(ast,root_fallback),s,p,x,len,ws),
    gbox: Support.GroupInRange(Occurrence.At(ast),
      Support.ObjectsFiber<Occurrence.At(ast),U,CompileFamily.family_code(ast,root_fallback),p,ast_group_diagram(ast,root_fallback,U,s,p),x>,
      U,CompileFamily.family_code(ast,root_fallback),p,
      Support.objects_fiber_key(Occurrence.At(ast),U,CompileFamily.family_code(ast,root_fallback),p,ast_group_diagram(ast,root_fallback,U,s,p),x))) ->
    Support.GroupInRange(Occurrence.At(ast),
      Support.ChildObjectsFiber<Core.entry_count(ast),U,CompileFamily.family_code(ast,root_fallback),s,p,x>,
      U,CompileFamily.family_code(ast,root_fallback),p,
      Support.child_objects_key(Core.entry_count(ast),U,CompileFamily.family_code(ast,root_fallback),s,p,x)):
  group_in_range_transport_gen(Occurrence.At(ast),
    Support.ObjectsFiber<Occurrence.At(ast),U,CompileFamily.family_code(ast,root_fallback),p,ast_group_diagram(ast,root_fallback,U,s,p),x>,
    Support.ChildObjectsFiber<Core.entry_count(ast),U,CompileFamily.family_code(ast,root_fallback),s,p,x>,
    U,CompileFamily.family_code(ast,root_fallback),p,
    CompileFamily.row_at(ast,p),{==},
    Support.objects_fiber_key(Occurrence.At(ast),U,CompileFamily.family_code(ast,root_fallback),p,ast_group_diagram(ast,root_fallback,U,s,p),x),
    Support.child_objects_key(Core.entry_count(ast),U,CompileFamily.family_code(ast,root_fallback),s,p,x),
    ast_obj_to_child_embedding(ast,root_fallback,U,s,p,x),
    ast_child_to_obj_embedding(ast,root_fallback,U,s,p,x,bct_x),
    gbox)

def ast_raw_of_box(+ast: Traversal.AST, +root_fallback: Occurrence.At(ast), -U: Data,
    +s: Structural.Configuration<Core.entry_count(ast),U>, +p: Occurrence.At(ast), +x: U,
    bct_x: @+len: Nat -> @+ws: Finite.Vec(Support.ChildObjectsFiber<Core.entry_count(ast),U,CompileFamily.family_code(ast,root_fallback),s,p,x>,len) ->
      ChildTypedVec(Core.entry_count(ast),U,CompileFamily.family_code(ast,root_fallback),s,p,x,len,ws),
    gbox: Support.GroupInRange(Occurrence.At(ast),
      Support.ChildObjectsFiber<Core.entry_count(ast),U,CompileFamily.family_code(ast,root_fallback),s,p,x>,
      U,CompileFamily.family_code(ast,root_fallback),p,
      Support.child_objects_key(Core.entry_count(ast),U,CompileFamily.family_code(ast,root_fallback),s,p,x))) ->
    Support.GroupInRange(Occurrence.At(ast),
      Support.ObjectsFiber<Occurrence.At(ast),U,CompileFamily.family_code(ast,root_fallback),p,ast_group_diagram(ast,root_fallback,U,s,p),x>,
      U,CompileFamily.family_code(ast,root_fallback),p,
      Support.objects_fiber_key(Occurrence.At(ast),U,CompileFamily.family_code(ast,root_fallback),p,ast_group_diagram(ast,root_fallback,U,s,p),x)):
  group_in_range_transport_gen(Occurrence.At(ast),
    Support.ChildObjectsFiber<Core.entry_count(ast),U,CompileFamily.family_code(ast,root_fallback),s,p,x>,
    Support.ObjectsFiber<Occurrence.At(ast),U,CompileFamily.family_code(ast,root_fallback),p,ast_group_diagram(ast,root_fallback,U,s,p),x>,
    U,CompileFamily.family_code(ast,root_fallback),p,
    CompileFamily.row_at(ast,p),{==},
    Support.child_objects_key(Core.entry_count(ast),U,CompileFamily.family_code(ast,root_fallback),s,p,x),
    Support.objects_fiber_key(Occurrence.At(ast),U,CompileFamily.family_code(ast,root_fallback),p,ast_group_diagram(ast,root_fallback,U,s,p),x),
    ast_child_to_obj_embedding(ast,root_fallback,U,s,p,x,bct_x),
    ast_obj_to_child_embedding(ast,root_fallback,U,s,p,x),
    gbox)

def ast_context_mem_to_in_head(+ast: Traversal.AST, +root_fallback: Occurrence.At(ast), -U: Data,
    +s: Structural.Configuration<Core.entry_count(ast),U>, +p: Occurrence.At(ast), +x: U,
    +cm: Support.ContextMember<Occurrence.At(ast),U,CompileFamily.family_code(ast,root_fallback),p,
      ast_group_diagram(ast,root_fallback,U,s,p),x>) ->
    Structural.InHead(Core.entry_count(ast),U,s,p,x):
  context_mem_to_vtx_gen(Occurrence.At(ast),U,CompileFamily.family_code(ast,root_fallback),p,
    ast_group_diagram(ast,root_fallback,U,s,p),
    Structural.head_at(Core.entry_count(ast),U,s,p),
    {==},x,cm)

def generated_group_raw_to(+ast: Traversal.AST, +root_fallback: Occurrence.At(ast), -U: Data,
    +s: Structural.Configuration<Core.entry_count(ast),U>,
    +gid: Groups.GroupId(ast,root_fallback),
    bct: BatchChildTyped(Core.entry_count(ast),U,CompileFamily.family_code(ast,root_fallback),s,
      Support.id_val(Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback),gid)),
    raw: Support.raw_meaning(Occurrence.At(ast),U,CompileFamily.family_code(ast,root_fallback),gid,
      ast_group_diagram(ast,root_fallback,U,s,Support.id_val(Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback),gid)))) ->
    Support.Holds(Core.entry_count(ast),U,CompileFamily.family_code(ast,root_fallback),s,
      Support.id_val(Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback),gid)):
  +p: Occurrence.At(ast) = Support.id_val(Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback),gid)
  x => hx => ast_raw_to_box(ast,root_fallback,U,s,p,x,bct(x),
    raw(x,Support.ContextWitness{Structural.head_at(Core.entry_count(ast),U,s,p),{==},hx}))

def generated_group_raw_of(+ast: Traversal.AST, +root_fallback: Occurrence.At(ast), -U: Data,
    +s: Structural.Configuration<Core.entry_count(ast),U>,
    +gid: Groups.GroupId(ast,root_fallback),
    bct: BatchChildTyped(Core.entry_count(ast),U,CompileFamily.family_code(ast,root_fallback),s,
      Support.id_val(Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback),gid)),
    holds: Support.Holds(Core.entry_count(ast),U,CompileFamily.family_code(ast,root_fallback),s,
      Support.id_val(Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback),gid))) ->
    Support.raw_meaning(Occurrence.At(ast),U,CompileFamily.family_code(ast,root_fallback),gid,
      ast_group_diagram(ast,root_fallback,U,s,Support.id_val(Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback),gid))):
  +p: Occurrence.At(ast) = Support.id_val(Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback),gid)
  x => cm => ast_raw_of_box(ast,root_fallback,U,s,p,x,bct(x),
    holds(x,ast_context_mem_to_in_head(ast,root_fallback,U,s,p,x,cm)))

# [proof->req~clafer-compile-groups~1]
def generated_group_cert_to(+ast: Traversal.AST, +root_fallback: Occurrence.At(ast), -U: Data,
    +s: Structural.Configuration<Core.entry_count(ast),U>,
    +gid: Groups.GroupId(ast,root_fallback),
    bct: BatchChildTyped(Core.entry_count(ast),U,CompileFamily.family_code(ast,root_fallback),s,
      Support.id_val(Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback),gid)),
    cert: Certificate<Occurrence.At(ast),U,CompileFamily.family_code(ast,root_fallback),gid,
      ast_group_diagram(ast,root_fallback,U,s,Support.id_val(Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback),gid))>) ->
    Support.Holds(Core.entry_count(ast),U,CompileFamily.family_code(ast,root_fallback),s,
      Support.id_val(Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback),gid)):
  +p: Occurrence.At(ast) = Support.id_val(Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback),gid)
  generated_group_raw_to(ast,root_fallback,U,s,gid,bct,
    cert_to_raw(Occurrence.At(ast),U,CompileFamily.family_code(ast,root_fallback),gid,
      CompileFamily.row_at(ast,p),{==},
      ast_group_diagram(ast,root_fallback,U,s,p),cert))

# [proof->req~clafer-compile-groups~1]
def generated_group_of(+ast: Traversal.AST, +root_fallback: Occurrence.At(ast),
    +attachments: CompileInput.Attachments(ast), -U: Data,
    -authored: @q: CompileInput.ConstraintId<ast> ->
      @b: Graph.Code<Compile.extra_vertices(ast,attachments,q),Compile.extra_edges(ast,attachments,q),Vertex.Code<U>,Arrow.Code<U>> -> Type,
    +s: Structural.Configuration<Core.entry_count(ast),U>,
    +gid: Groups.GroupId(ast,root_fallback),
    bct: BatchChildTyped(Core.entry_count(ast),U,CompileFamily.family_code(ast,root_fallback),s,
      Support.id_val(Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback),gid)),
    holds: Support.Holds(Core.entry_count(ast),U,CompileFamily.family_code(ast,root_fallback),s,
      Support.id_val(Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback),gid))) ->
    FormulaSatisfaction.At(
      Groups.GroupSymbols(ast,root_fallback),
      Groups.GroupVocabVertices(ast,root_fallback,attachments),
      Groups.GroupVocabEdges(ast,root_fallback,attachments),
      Occurrence.At(ast),
      FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
      Vertex.Code<U>,Arrow.Code<U>,
      Groups.group_meaning(ast,root_fallback,attachments,U,authored),
      Bridge.interpret_ast_code(ast,root_fallback,U,s),
      Groups.generated_group(ast,root_fallback,attachments,gid)):
  Support.introduce_meaning(Occurrence.At(ast),U,CompileFamily.family_code(ast,root_fallback),gid,
    ast_group_diagram(ast,root_fallback,U,s,Support.id_val(Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback),gid)),
    generated_group_raw_of(ast,root_fallback,U,s,gid,bct,holds))

def glued_group_diagram(+ast: Traversal.AST, +root_fallback: Occurrence.At(ast), -U: Data,
    +m: Graph.Code<Occurrence.At(ast),FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,Vertex.Code<U>,Arrow.Code<U>>,
    +p: Occurrence.At(ast)) ->
    Graph.Code<Support.Vertex(Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback),p),
      Support.Edge<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback),p>,
      Vertex.Code<U>,Arrow.Code<U>>:
  Graph.compose(
    Support.Vertex(Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback),p),
    Support.Edge<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback),p>,
    Occurrence.At(ast),
    FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
    Vertex.Code<U>,Arrow.Code<U>,
    Graph.compose(
      Support.Vertex(Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback),p),
      Support.Edge<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback),p>,
      Occurrence.At(ast),
      FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
      Occurrence.At(ast),
      FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
      Support.binding_code(Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback),p),
      Groups.group_label(ast,root_fallback)),
    m)

def binding_realizes(+ast: Traversal.AST, +root_fallback: Occurrence.At(ast), +p: Occurrence.At(ast)) ->
    Graph.Realizes(
      Support.Vertex(Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback),p),
      Support.Edge<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback),p>,
      Occurrence.At(ast),
      FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
      Support.binding_code(Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback),p)):
  (v => (Support.bound_vertex(Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback),p,v),{==}),
   e => (Support.bound_edge(Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback),p,e),{==}))

# [proof->req~clafer-compile-groups~1]
def glued_group_of(+ast: Traversal.AST, +root_fallback: Occurrence.At(ast),
    +attachments: CompileInput.Attachments(ast), -U: Data,
    -authored: @q: CompileInput.ConstraintId<ast> ->
      @b: Graph.Code<Compile.extra_vertices(ast,attachments,q),Compile.extra_edges(ast,attachments,q),Vertex.Code<U>,Arrow.Code<U>> -> Type,
    +s: Structural.Configuration<Core.entry_count(ast),U>,
    +m: Graph.Code<Occurrence.At(ast),FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,Vertex.Code<U>,Arrow.Code<U>>,
    realizes: Graph.Same(
      Occurrence.At(ast),
      FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
      Vertex.Code<U>,Arrow.Code<U>,
      Graph.compose(
        Occurrence.At(ast),
        FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
        Occurrence.At(ast),
        FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
        Vertex.Code<U>,Arrow.Code<U>,
        Groups.group_label(ast,root_fallback),m),
      Bridge.interpret_ast_code(ast,root_fallback,U,s)),
    +gid: Groups.GroupId(ast,root_fallback),
    bct: BatchChildTyped(Core.entry_count(ast),U,CompileFamily.family_code(ast,root_fallback),s,
      Support.id_val(Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback),gid)),
    holds: Support.Holds(Core.entry_count(ast),U,CompileFamily.family_code(ast,root_fallback),s,
      Support.id_val(Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback),gid))) ->
    FormulaSatisfaction.At(
      Groups.GroupSymbols(ast,root_fallback),
      Groups.GroupVocabVertices(ast,root_fallback,attachments),
      Groups.GroupVocabEdges(ast,root_fallback,attachments),
      Occurrence.At(ast),
      FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
      Vertex.Code<U>,Arrow.Code<U>,
      Groups.group_meaning(ast,root_fallback,attachments,U,authored),
      m,
      Formula.translate(
        Groups.GroupSymbols(ast,root_fallback),
        Groups.GroupVocabVertices(ast,root_fallback,attachments),
        Groups.GroupVocabEdges(ast,root_fallback,attachments),
        Occurrence.At(ast),
        FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
        Occurrence.At(ast),
        FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
        Groups.generated_group(ast,root_fallback,attachments,gid),
        Groups.group_label(ast,root_fallback))):
  +p: Occurrence.At(ast) = Support.id_val(Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback),gid)
  +b_code: Graph.Code<Support.Vertex(Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback),p),
    Support.Edge<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback),p>,
    Occurrence.At(ast),FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>> =
    Support.binding_code(Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback),p)
  Semantics.translate_backward(
    Groups.GroupSymbols(ast,root_fallback),
    Groups.GroupVocabVertices(ast,root_fallback,attachments),
    Groups.GroupVocabEdges(ast,root_fallback,attachments),
    Occurrence.At(ast),
    FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
    Occurrence.At(ast),
    FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
    Vertex.Code<U>,Arrow.Code<U>,
    Groups.group_meaning(ast,root_fallback,attachments,U,authored),
    Inr{Inr{gid}},
    b_code,
    Groups.group_label(ast,root_fallback),
    m,
    Semantics.respects_backward(
      Support.Id<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
      Support.id_vertices(Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)),
      Support.id_edges(Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)),
      Occurrence.At(ast),
      FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
      Vertex.Code<U>,Arrow.Code<U>,
      Support.meaning(Occurrence.At(ast),U,CompileFamily.family_code(ast,root_fallback)),
      Support.meaning_respects(Occurrence.At(ast),U,CompileFamily.family_code(ast,root_fallback)),
      gid,
      b_code,b_code,
      Graph.compose(
        Occurrence.At(ast),
        FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
        Occurrence.At(ast),
        FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
        Vertex.Code<U>,Arrow.Code<U>,
        Groups.group_label(ast,root_fallback),m),
      Bridge.interpret_ast_code(ast,root_fallback,U,s),
      binding_realizes(ast,root_fallback,p),
      Graph.refl(
        Support.Vertex(Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback),p),
        Support.Edge<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback),p>,
        Occurrence.At(ast),
        FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
        b_code),
      realizes,
      generated_group_of(ast,root_fallback,attachments,U,authored,s,gid,bct,holds)))

# [proof->req~clafer-compile-groups~1]
def glued_group_cert_to(+ast: Traversal.AST, +root_fallback: Occurrence.At(ast), -U: Data,
    +s: Structural.Configuration<Core.entry_count(ast),U>,
    +m: Graph.Code<Occurrence.At(ast),FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,Vertex.Code<U>,Arrow.Code<U>>,
    +gid: Groups.GroupId(ast,root_fallback),
    same: Graph.Same(
      Support.id_vertices(Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback),gid),
      Support.id_edges(Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback),gid),
      Vertex.Code<U>,Arrow.Code<U>,
      glued_group_diagram(ast,root_fallback,U,m,Support.id_val(Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback),gid)),
      ast_group_diagram(ast,root_fallback,U,s,Support.id_val(Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback),gid))),
    hs_ctx: HeadSame(Occurrence.At(ast),U,CompileFamily.family_code(ast,root_fallback),
      Support.id_val(Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback),gid),
      ast_group_diagram(ast,root_fallback,U,s,Support.id_val(Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback),gid)),
      glued_group_diagram(ast,root_fallback,U,m,Support.id_val(Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback),gid))),
    hs_forth: HeadSame(Occurrence.At(ast),U,CompileFamily.family_code(ast,root_fallback),
      Support.id_val(Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback),gid),
      glued_group_diagram(ast,root_fallback,U,m,Support.id_val(Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback),gid)),
      ast_group_diagram(ast,root_fallback,U,s,Support.id_val(Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback),gid))),
    hs_back: HeadSame(Occurrence.At(ast),U,CompileFamily.family_code(ast,root_fallback),
      Support.id_val(Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback),gid),
      ast_group_diagram(ast,root_fallback,U,s,Support.id_val(Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback),gid)),
      glued_group_diagram(ast,root_fallback,U,m,Support.id_val(Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback),gid))),
    bct: BatchChildTyped(Core.entry_count(ast),U,CompileFamily.family_code(ast,root_fallback),s,
      Support.id_val(Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback),gid)),
    cert: Certificate<Occurrence.At(ast),U,CompileFamily.family_code(ast,root_fallback),gid,
      glued_group_diagram(ast,root_fallback,U,m,Support.id_val(Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback),gid))>) ->
    Support.Holds(Core.entry_count(ast),U,CompileFamily.family_code(ast,root_fallback),s,
      Support.id_val(Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback),gid)):
  +p: Occurrence.At(ast) = Support.id_val(Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback),gid)
  generated_group_cert_to(ast,root_fallback,U,s,gid,bct,
    cert_transport(Occurrence.At(ast),U,CompileFamily.family_code(ast,root_fallback),gid,
      glued_group_diagram(ast,root_fallback,U,m,p),
      ast_group_diagram(ast,root_fallback,U,s,p),
      same,hs_ctx,hs_forth,hs_back,cert))

def descended_head_arrow_eq_vec(+ast: Traversal.AST, +root_fallback: Occurrence.At(ast), -U: Data,
    +s: Structural.Configuration<Core.entry_count(ast),U>, +p: Occurrence.At(ast),
    +len: Nat, +cs: Finite.Vec(Support.Child<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback),p>,len)) ->
    HeadArrowEqVec(Occurrence.At(ast),U,CompileFamily.family_code(ast,root_fallback),p,
      glued_group_diagram(ast,root_fallback,U,descend_groups(ast,root_fallback,U,s),p),
      ast_group_diagram(ast,root_fallback,U,s,p),
      len,cs):
  match len:
    case 0n: Unit{}
    case 1n+q:
      match cs:
        case Finite.Cell{c,ct}:
          Finite.Cell{{==},descended_head_arrow_eq_vec(ast,root_fallback,U,s,p,q,ct)}

def descended_head_same_to_ast(+ast: Traversal.AST, +root_fallback: Occurrence.At(ast), -U: Data,
    +s: Structural.Configuration<Core.entry_count(ast),U>, +p: Occurrence.At(ast)) ->
    HeadSame(Occurrence.At(ast),U,CompileFamily.family_code(ast,root_fallback),p,
      glued_group_diagram(ast,root_fallback,U,descend_groups(ast,root_fallback,U,s),p),
      ast_group_diagram(ast,root_fallback,U,s,p)):
  ({==}, len => cs => descended_head_arrow_eq_vec(ast,root_fallback,U,s,p,len,cs))

def descended_head_same_from_ast(+ast: Traversal.AST, +root_fallback: Occurrence.At(ast), -U: Data,
    +s: Structural.Configuration<Core.entry_count(ast),U>, +p: Occurrence.At(ast)) ->
    HeadSame(Occurrence.At(ast),U,CompileFamily.family_code(ast,root_fallback),p,
      ast_group_diagram(ast,root_fallback,U,s,p),
      glued_group_diagram(ast,root_fallback,U,descend_groups(ast,root_fallback,U,s),p)):
  head_same_sym(Occurrence.At(ast),U,CompileFamily.family_code(ast,root_fallback),p,
    glued_group_diagram(ast,root_fallback,U,descend_groups(ast,root_fallback,U,s),p),
    ast_group_diagram(ast,root_fallback,U,s,p),
    descended_head_same_to_ast(ast,root_fallback,U,s,p))

# [proof->req~clafer-compile-groups~1]
def descended_group_of(+ast: Traversal.AST, +root_fallback: Occurrence.At(ast),
    +attachments: CompileInput.Attachments(ast), -U: Data,
    -authored: @q: CompileInput.ConstraintId<ast> ->
      @b: Graph.Code<Compile.extra_vertices(ast,attachments,q),Compile.extra_edges(ast,attachments,q),Vertex.Code<U>,Arrow.Code<U>> -> Type,
    +s: Structural.Configuration<Core.entry_count(ast),U>,
    +gid: Groups.GroupId(ast,root_fallback),
    bct: BatchChildTyped(Core.entry_count(ast),U,CompileFamily.family_code(ast,root_fallback),s,
      Support.id_val(Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback),gid)),
    holds: Support.Holds(Core.entry_count(ast),U,CompileFamily.family_code(ast,root_fallback),s,
      Support.id_val(Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback),gid))) ->
    FormulaSatisfaction.At(
      Groups.GroupSymbols(ast,root_fallback),
      Groups.GroupVocabVertices(ast,root_fallback,attachments),
      Groups.GroupVocabEdges(ast,root_fallback,attachments),
      Occurrence.At(ast),
      FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
      Vertex.Code<U>,Arrow.Code<U>,
      Groups.group_meaning(ast,root_fallback,attachments,U,authored),
      descend_groups(ast,root_fallback,U,s),
      Formula.translate(
        Groups.GroupSymbols(ast,root_fallback),
        Groups.GroupVocabVertices(ast,root_fallback,attachments),
        Groups.GroupVocabEdges(ast,root_fallback,attachments),
        Occurrence.At(ast),
        FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
        Occurrence.At(ast),
        FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
        Groups.generated_group(ast,root_fallback,attachments,gid),
        Groups.group_label(ast,root_fallback))):
  glued_group_of(ast,root_fallback,attachments,U,authored,s,
    descend_groups(ast,root_fallback,U,s),
    descend_groups_reduct(ast,root_fallback,U,s),
    gid,bct,holds)

# [proof->req~clafer-compile-groups~1]
def descended_group_cert_to(+ast: Traversal.AST, +root_fallback: Occurrence.At(ast), -U: Data,
    +s: Structural.Configuration<Core.entry_count(ast),U>,
    +gid: Groups.GroupId(ast,root_fallback),
    bct: BatchChildTyped(Core.entry_count(ast),U,CompileFamily.family_code(ast,root_fallback),s,
      Support.id_val(Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback),gid)),
    cert: Certificate<Occurrence.At(ast),U,CompileFamily.family_code(ast,root_fallback),gid,
      glued_group_diagram(ast,root_fallback,U,descend_groups(ast,root_fallback,U,s),
        Support.id_val(Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback),gid))>) ->
    Support.Holds(Core.entry_count(ast),U,CompileFamily.family_code(ast,root_fallback),s,
      Support.id_val(Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback),gid)):
  +p: Occurrence.At(ast) = Support.id_val(Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback),gid)
  glued_group_cert_to(ast,root_fallback,U,s,
    descend_groups(ast,root_fallback,U,s),gid,
    (v => {==}, e => {==}),
    descended_head_same_from_ast(ast,root_fallback,U,s,p),
    descended_head_same_to_ast(ast,root_fallback,U,s,p),
    descended_head_same_from_ast(ast,root_fallback,U,s,p),
    bct,cert)

def group_meaning_respects(+ast: Traversal.AST, +root_fallback: Occurrence.At(ast),
    +attachments: CompileInput.Attachments(ast), -U: Data,
    -authored: @q: CompileInput.ConstraintId<ast> ->
      @b: Graph.Code<Compile.extra_vertices(ast,attachments,q),Compile.extra_edges(ast,attachments,q),Vertex.Code<U>,Arrow.Code<U>> -> Type,
    authored_ext: Diagram.Extensional(CompileInput.ConstraintId<ast>,
      Compile.extra_vertices(ast,attachments),Compile.extra_edges(ast,attachments),
      Vertex.Code<U>,Arrow.Code<U>,authored)) ->
    Diagram.Extensional(Groups.GroupSymbols(ast,root_fallback),
      Groups.GroupVocabVertices(ast,root_fallback,attachments),
      Groups.GroupVocabEdges(ast,root_fallback,attachments),
      Vertex.Code<U>,Arrow.Code<U>,
      Groups.group_meaning(ast,root_fallback,attachments,U,authored)):
  p => b1 => b2 => same => sat =>
    Extension.meaning_respects(
      Groups.GroupExtraSymbol(ast,root_fallback),
      Groups.group_extra_vertices(ast,root_fallback,attachments),
      Groups.group_extra_edges(ast,root_fallback,attachments),
      Vertex.Code<U>,Arrow.Code<U>,
      Concrete.Meaning(U),
      Groups.group_extra_meaning(ast,root_fallback,attachments,U,authored),
      Concrete.respects(U),
      s => x1 => x2 => sm => st => Groups.group_extra_respects(ast,root_fallback,attachments,U,authored,authored_ext,s,x1,x2,sm,st),
      p,b1,b2,same,sat)

def formula_sat_reduct_to_step(+ast: Traversal.AST, +root_fallback: Occurrence.At(ast),
    +hnodup: {Lookup.is_nodup_ids(Traversal.ast_entries(ast)) == True{} : Bool},
    +attachments: CompileInput.Attachments(ast), -U: Data,
    -authored: @q: CompileInput.ConstraintId<ast> ->
      @b: Graph.Code<Compile.extra_vertices(ast,attachments,q),Compile.extra_edges(ast,attachments,q),Vertex.Code<U>,Arrow.Code<U>> -> Type,
    authored_ext: Diagram.Extensional(CompileInput.ConstraintId<ast>,
      Compile.extra_vertices(ast,attachments),Compile.extra_edges(ast,attachments),
      Vertex.Code<U>,Arrow.Code<U>,authored),
    +s: Structural.Configuration<Core.entry_count(ast),U>,
    +id: Groups.CompleteFormulaId(ast,root_fallback),
    +f: Formula.Code<Groups.GroupSymbols(ast,root_fallback),
      Groups.GroupVocabVertices(ast,root_fallback,attachments),
      Groups.GroupVocabEdges(ast,root_fallback,attachments),
      Occurrence.At(ast),
      FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>>,
    +hf: {f == Groups.complete_formula_at(ast,root_fallback,hnodup,attachments,id) :
      Formula.Code<Groups.GroupSymbols(ast,root_fallback),
        Groups.GroupVocabVertices(ast,root_fallback,attachments),
        Groups.GroupVocabEdges(ast,root_fallback,attachments),
        Occurrence.At(ast),
        FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>>},
    flive: FormulaSatisfaction.Live(
      Groups.GroupSymbols(ast,root_fallback),
      Groups.GroupVocabVertices(ast,root_fallback,attachments),
      Groups.GroupVocabEdges(ast,root_fallback,attachments),
      Occurrence.At(ast),
      FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
      f),
    sat: FormulaSatisfaction.At(
      Groups.GroupSymbols(ast,root_fallback),
      Groups.GroupVocabVertices(ast,root_fallback,attachments),
      Groups.GroupVocabEdges(ast,root_fallback,attachments),
      Occurrence.At(ast),
      FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
      Vertex.Code<U>,Arrow.Code<U>,
      Groups.group_meaning(ast,root_fallback,attachments,U,authored),
      Graph.compose(
        Occurrence.At(ast),
        FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
        Occurrence.At(ast),
        FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
        Vertex.Code<U>,Arrow.Code<U>,
        Groups.group_label(ast,root_fallback),
        descend_groups(ast,root_fallback,U,s)),
      f)) ->
    FormulaSatisfaction.At(
      Groups.GroupSymbols(ast,root_fallback),
      Groups.GroupVocabVertices(ast,root_fallback,attachments),
      Groups.GroupVocabEdges(ast,root_fallback,attachments),
      Occurrence.At(ast),
      FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
      Vertex.Code<U>,Arrow.Code<U>,
      Groups.group_meaning(ast,root_fallback,attachments,U,authored),
      Bridge.interpret_ast_code(ast,root_fallback,U,s),
      f):
  match f:
    case Formula.Formula{sym,b}:
      +sym: Groups.GroupSymbols(ast,root_fallback) = sym
      +b: Graph.Code<Groups.GroupVocabVertices(ast,root_fallback,attachments)(sym),
        Groups.GroupVocabEdges(ast,root_fallback,attachments)(sym),
        Occurrence.At(ast),Groups.GroupMapId(ast,root_fallback)> = b
      Semantics.respects(
        Groups.GroupSymbols(ast,root_fallback),
        Groups.GroupVocabVertices(ast,root_fallback,attachments),
        Groups.GroupVocabEdges(ast,root_fallback,attachments),
        Occurrence.At(ast),Groups.GroupMapId(ast,root_fallback),
        Vertex.Code<U>,Arrow.Code<U>,
        Groups.group_meaning(ast,root_fallback,attachments,U,authored),
        group_meaning_respects(ast,root_fallback,attachments,U,authored,authored_ext),
        sym,b,b,
        Graph.compose(
          Occurrence.At(ast),Groups.GroupMapId(ast,root_fallback),
          Occurrence.At(ast),Groups.GroupMapId(ast,root_fallback),
          Vertex.Code<U>,Arrow.Code<U>,
          Groups.group_label(ast,root_fallback),
          descend_groups(ast,root_fallback,U,s)),
        Bridge.interpret_ast_code(ast,root_fallback,U,s),
        flive,
        Graph.refl(
          Groups.GroupVocabVertices(ast,root_fallback,attachments)(sym),
          Groups.GroupVocabEdges(ast,root_fallback,attachments)(sym),
          Occurrence.At(ast),Groups.GroupMapId(ast,root_fallback),b),
        descend_groups_reduct(ast,root_fallback,U,s),
        sat)

def formula_sat_reduct_to(+ast: Traversal.AST, +root_fallback: Occurrence.At(ast),
    +hnodup: {Lookup.is_nodup_ids(Traversal.ast_entries(ast)) == True{} : Bool},
    +attachments: CompileInput.Attachments(ast), -U: Data,
    -authored: @q: CompileInput.ConstraintId<ast> ->
      @b: Graph.Code<Compile.extra_vertices(ast,attachments,q),Compile.extra_edges(ast,attachments,q),Vertex.Code<U>,Arrow.Code<U>> -> Type,
    authored_ext: Diagram.Extensional(CompileInput.ConstraintId<ast>,
      Compile.extra_vertices(ast,attachments),Compile.extra_edges(ast,attachments),
      Vertex.Code<U>,Arrow.Code<U>,authored),
    +s: Structural.Configuration<Core.entry_count(ast),U>,
    +id: Groups.CompleteFormulaId(ast,root_fallback),
    +f: Formula.Code<Groups.GroupSymbols(ast,root_fallback),
      Groups.GroupVocabVertices(ast,root_fallback,attachments),
      Groups.GroupVocabEdges(ast,root_fallback,attachments),
      Occurrence.At(ast),
      FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>>,
    +hf: {f == Groups.complete_formula_at(ast,root_fallback,hnodup,attachments,id) :
      Formula.Code<Groups.GroupSymbols(ast,root_fallback),
        Groups.GroupVocabVertices(ast,root_fallback,attachments),
        Groups.GroupVocabEdges(ast,root_fallback,attachments),
        Occurrence.At(ast),
        FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>>},
    sat: FormulaSatisfaction.At(
      Groups.GroupSymbols(ast,root_fallback),
      Groups.GroupVocabVertices(ast,root_fallback,attachments),
      Groups.GroupVocabEdges(ast,root_fallback,attachments),
      Occurrence.At(ast),
      FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
      Vertex.Code<U>,Arrow.Code<U>,
      Groups.group_meaning(ast,root_fallback,attachments,U,authored),
      Graph.compose(
        Occurrence.At(ast),
        FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
        Occurrence.At(ast),
        FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
        Vertex.Code<U>,Arrow.Code<U>,
        Groups.group_label(ast,root_fallback),
        descend_groups(ast,root_fallback,U,s)),
      f)) ->
    FormulaSatisfaction.At(
      Groups.GroupSymbols(ast,root_fallback),
      Groups.GroupVocabVertices(ast,root_fallback,attachments),
      Groups.GroupVocabEdges(ast,root_fallback,attachments),
      Occurrence.At(ast),
      FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
      Vertex.Code<U>,Arrow.Code<U>,
      Groups.group_meaning(ast,root_fallback,attachments,U,authored),
      Bridge.interpret_ast_code(ast,root_fallback,U,s),
      f):
  formula_sat_reduct_to_step(ast,root_fallback,hnodup,attachments,U,authored,authored_ext,s,id,f,hf,
    Groups.bank_at_to_live(
      Occurrence.At(ast),Occurrence.At(ast),Groups.GroupMapId(ast,root_fallback),
      Groups.CompleteFormulaId(ast,root_fallback),
      Groups.GroupSymbols(ast,root_fallback),
      Groups.GroupVocabVertices(ast,root_fallback,attachments),
      Groups.GroupVocabEdges(ast,root_fallback,attachments),
      Groups.group_vocab_arity(ast,root_fallback,attachments),
      Roles.graph(Occurrence.At(ast),Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback),CompileFamily.roles_code(ast,root_fallback)),
      Groups.complete_bank(ast,root_fallback,hnodup,attachments),
      id,f,hf,Groups.complete_admitted(ast,root_fallback,hnodup,attachments)(id)),
    sat)

def formula_sat_reduct_of_step(+ast: Traversal.AST, +root_fallback: Occurrence.At(ast),
    +hnodup: {Lookup.is_nodup_ids(Traversal.ast_entries(ast)) == True{} : Bool},
    +attachments: CompileInput.Attachments(ast), -U: Data,
    -authored: @q: CompileInput.ConstraintId<ast> ->
      @b: Graph.Code<Compile.extra_vertices(ast,attachments,q),Compile.extra_edges(ast,attachments,q),Vertex.Code<U>,Arrow.Code<U>> -> Type,
    authored_ext: Diagram.Extensional(CompileInput.ConstraintId<ast>,
      Compile.extra_vertices(ast,attachments),Compile.extra_edges(ast,attachments),
      Vertex.Code<U>,Arrow.Code<U>,authored),
    +s: Structural.Configuration<Core.entry_count(ast),U>,
    +f: Formula.Code<Groups.GroupSymbols(ast,root_fallback),
      Groups.GroupVocabVertices(ast,root_fallback,attachments),
      Groups.GroupVocabEdges(ast,root_fallback,attachments),
      Occurrence.At(ast),
      FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>>,
    flive: FormulaSatisfaction.Live(
      Groups.GroupSymbols(ast,root_fallback),
      Groups.GroupVocabVertices(ast,root_fallback,attachments),
      Groups.GroupVocabEdges(ast,root_fallback,attachments),
      Occurrence.At(ast),
      FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
      f),
    sat: FormulaSatisfaction.At(
      Groups.GroupSymbols(ast,root_fallback),
      Groups.GroupVocabVertices(ast,root_fallback,attachments),
      Groups.GroupVocabEdges(ast,root_fallback,attachments),
      Occurrence.At(ast),
      FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
      Vertex.Code<U>,Arrow.Code<U>,
      Groups.group_meaning(ast,root_fallback,attachments,U,authored),
      Bridge.interpret_ast_code(ast,root_fallback,U,s),
      f)) ->
    FormulaSatisfaction.At(
      Groups.GroupSymbols(ast,root_fallback),
      Groups.GroupVocabVertices(ast,root_fallback,attachments),
      Groups.GroupVocabEdges(ast,root_fallback,attachments),
      Occurrence.At(ast),
      FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
      Vertex.Code<U>,Arrow.Code<U>,
      Groups.group_meaning(ast,root_fallback,attachments,U,authored),
      Graph.compose(
        Occurrence.At(ast),
        FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
        Occurrence.At(ast),
        FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
        Vertex.Code<U>,Arrow.Code<U>,
        Groups.group_label(ast,root_fallback),
        descend_groups(ast,root_fallback,U,s)),
      f):
  match f:
    case Formula.Formula{sym,b}:
      +sym: Groups.GroupSymbols(ast,root_fallback) = sym
      +b: Graph.Code<Groups.GroupVocabVertices(ast,root_fallback,attachments)(sym),
        Groups.GroupVocabEdges(ast,root_fallback,attachments)(sym),
        Occurrence.At(ast),Groups.GroupMapId(ast,root_fallback)> = b
      Semantics.respects_backward(
        Groups.GroupSymbols(ast,root_fallback),
        Groups.GroupVocabVertices(ast,root_fallback,attachments),
        Groups.GroupVocabEdges(ast,root_fallback,attachments),
        Occurrence.At(ast),Groups.GroupMapId(ast,root_fallback),
        Vertex.Code<U>,Arrow.Code<U>,
        Groups.group_meaning(ast,root_fallback,attachments,U,authored),
        group_meaning_respects(ast,root_fallback,attachments,U,authored,authored_ext),
        sym,b,b,
        Graph.compose(
          Occurrence.At(ast),Groups.GroupMapId(ast,root_fallback),
          Occurrence.At(ast),Groups.GroupMapId(ast,root_fallback),
          Vertex.Code<U>,Arrow.Code<U>,
          Groups.group_label(ast,root_fallback),
          descend_groups(ast,root_fallback,U,s)),
        Bridge.interpret_ast_code(ast,root_fallback,U,s),
        flive,
        Graph.refl(
          Groups.GroupVocabVertices(ast,root_fallback,attachments)(sym),
          Groups.GroupVocabEdges(ast,root_fallback,attachments)(sym),
          Occurrence.At(ast),Groups.GroupMapId(ast,root_fallback),b),
        descend_groups_reduct(ast,root_fallback,U,s),
        sat)

def formula_sat_reduct_of(+ast: Traversal.AST, +root_fallback: Occurrence.At(ast),
    +hnodup: {Lookup.is_nodup_ids(Traversal.ast_entries(ast)) == True{} : Bool},
    +attachments: CompileInput.Attachments(ast), -U: Data,
    -authored: @q: CompileInput.ConstraintId<ast> ->
      @b: Graph.Code<Compile.extra_vertices(ast,attachments,q),Compile.extra_edges(ast,attachments,q),Vertex.Code<U>,Arrow.Code<U>> -> Type,
    authored_ext: Diagram.Extensional(CompileInput.ConstraintId<ast>,
      Compile.extra_vertices(ast,attachments),Compile.extra_edges(ast,attachments),
      Vertex.Code<U>,Arrow.Code<U>,authored),
    +s: Structural.Configuration<Core.entry_count(ast),U>,
    +id: Groups.CompleteFormulaId(ast,root_fallback),
    +f: Formula.Code<Groups.GroupSymbols(ast,root_fallback),
      Groups.GroupVocabVertices(ast,root_fallback,attachments),
      Groups.GroupVocabEdges(ast,root_fallback,attachments),
      Occurrence.At(ast),
      FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>>,
    +hf: {f == Groups.complete_formula_at(ast,root_fallback,hnodup,attachments,id) :
      Formula.Code<Groups.GroupSymbols(ast,root_fallback),
        Groups.GroupVocabVertices(ast,root_fallback,attachments),
        Groups.GroupVocabEdges(ast,root_fallback,attachments),
        Occurrence.At(ast),
        FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>>},
    sat: FormulaSatisfaction.At(
      Groups.GroupSymbols(ast,root_fallback),
      Groups.GroupVocabVertices(ast,root_fallback,attachments),
      Groups.GroupVocabEdges(ast,root_fallback,attachments),
      Occurrence.At(ast),
      FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
      Vertex.Code<U>,Arrow.Code<U>,
      Groups.group_meaning(ast,root_fallback,attachments,U,authored),
      Bridge.interpret_ast_code(ast,root_fallback,U,s),
      f)) ->
    FormulaSatisfaction.At(
      Groups.GroupSymbols(ast,root_fallback),
      Groups.GroupVocabVertices(ast,root_fallback,attachments),
      Groups.GroupVocabEdges(ast,root_fallback,attachments),
      Occurrence.At(ast),
      FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
      Vertex.Code<U>,Arrow.Code<U>,
      Groups.group_meaning(ast,root_fallback,attachments,U,authored),
      Graph.compose(
        Occurrence.At(ast),
        FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
        Occurrence.At(ast),
        FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
        Vertex.Code<U>,Arrow.Code<U>,
        Groups.group_label(ast,root_fallback),
        descend_groups(ast,root_fallback,U,s)),
      f):
  formula_sat_reduct_of_step(ast,root_fallback,hnodup,attachments,U,authored,authored_ext,s,f,
    Groups.bank_at_to_live(
      Occurrence.At(ast),Occurrence.At(ast),Groups.GroupMapId(ast,root_fallback),
      Groups.CompleteFormulaId(ast,root_fallback),
      Groups.GroupSymbols(ast,root_fallback),
      Groups.GroupVocabVertices(ast,root_fallback,attachments),
      Groups.GroupVocabEdges(ast,root_fallback,attachments),
      Groups.group_vocab_arity(ast,root_fallback,attachments),
      Roles.graph(Occurrence.At(ast),Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback),CompileFamily.roles_code(ast,root_fallback)),
      Groups.complete_bank(ast,root_fallback,hnodup,attachments),
      id,f,hf,Groups.complete_admitted(ast,root_fallback,hnodup,attachments)(id)),
    sat)

def descended_model_to_split(+ast: Traversal.AST, +root_fallback: Occurrence.At(ast),
    +hnodup: {Lookup.is_nodup_ids(Traversal.ast_entries(ast)) == True{} : Bool},
    +attachments: CompileInput.Attachments(ast), -U: Data,
    -authored: @q: CompileInput.ConstraintId<ast> ->
      @b: Graph.Code<Compile.extra_vertices(ast,attachments,q),Compile.extra_edges(ast,attachments,q),Vertex.Code<U>,Arrow.Code<U>> -> Type,
    authored_ext1: Diagram.Extensional(CompileInput.ConstraintId<ast>,
      Compile.extra_vertices(ast,attachments),Compile.extra_edges(ast,attachments),
      Vertex.Code<U>,Arrow.Code<U>,authored),
    authored_ext2: Diagram.Extensional(CompileInput.ConstraintId<ast>,
      Compile.extra_vertices(ast,attachments),Compile.extra_edges(ast,attachments),
      Vertex.Code<U>,Arrow.Code<U>,authored),
    +s: Structural.Configuration<Core.entry_count(ast),U>,
    pair: (@+q: Compile.FormulaId(ast,root_fallback) ->
      FormulaSatisfaction.At(
        Groups.GroupSymbols(ast,root_fallback),
        Groups.GroupVocabVertices(ast,root_fallback,attachments),
        Groups.GroupVocabEdges(ast,root_fallback,attachments),
        Occurrence.At(ast),
        FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
        Vertex.Code<U>,Arrow.Code<U>,
        Groups.group_meaning(ast,root_fallback,attachments,U,authored),
        Graph.compose(Occurrence.At(ast),FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
          Occurrence.At(ast),FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
          Vertex.Code<U>,Arrow.Code<U>,Groups.group_label(ast,root_fallback),descend_groups(ast,root_fallback,U,s)),
        Groups.promote(ast,root_fallback,attachments,Occurrence.At(ast),
          FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
          Compile.formula_at(ast,root_fallback,hnodup,attachments,q)))) &
    (@+gid: Groups.GroupId(ast,root_fallback) ->
      FormulaSatisfaction.At(
        Groups.GroupSymbols(ast,root_fallback),
        Groups.GroupVocabVertices(ast,root_fallback,attachments),
        Groups.GroupVocabEdges(ast,root_fallback,attachments),
        Occurrence.At(ast),
        FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
        Vertex.Code<U>,Arrow.Code<U>,
        Groups.group_meaning(ast,root_fallback,attachments,U,authored),
        Graph.compose(Occurrence.At(ast),FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
          Occurrence.At(ast),FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
          Vertex.Code<U>,Arrow.Code<U>,Groups.group_label(ast,root_fallback),descend_groups(ast,root_fallback,U,s)),
        Groups.generated_group(ast,root_fallback,attachments,gid)))) ->
    (@+q: Compile.FormulaId(ast,root_fallback) ->
      FormulaSatisfaction.At(
        Groups.GroupSymbols(ast,root_fallback),
        Groups.GroupVocabVertices(ast,root_fallback,attachments),
        Groups.GroupVocabEdges(ast,root_fallback,attachments),
        Occurrence.At(ast),
        FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
        Vertex.Code<U>,Arrow.Code<U>,
        Groups.group_meaning(ast,root_fallback,attachments,U,authored),
        Bridge.interpret_ast_code(ast,root_fallback,U,s),
        Groups.promote(ast,root_fallback,attachments,Occurrence.At(ast),
          FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
          Compile.formula_at(ast,root_fallback,hnodup,attachments,q)))) &
    (@+gid: Groups.GroupId(ast,root_fallback) ->
      FormulaSatisfaction.At(
        Groups.GroupSymbols(ast,root_fallback),
        Groups.GroupVocabVertices(ast,root_fallback,attachments),
        Groups.GroupVocabEdges(ast,root_fallback,attachments),
        Occurrence.At(ast),
        FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
        Vertex.Code<U>,Arrow.Code<U>,
        Groups.group_meaning(ast,root_fallback,attachments,U,authored),
        Bridge.interpret_ast_code(ast,root_fallback,U,s),
        Groups.generated_group(ast,root_fallback,attachments,gid))):
  match pair:
    case (so,sg):
      (q => formula_sat_reduct_to(ast,root_fallback,hnodup,attachments,U,authored,authored_ext1,s,Inl{q},
         Groups.promote(ast,root_fallback,attachments,Occurrence.At(ast),
           FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
           Compile.formula_at(ast,root_fallback,hnodup,attachments,q)),
         {==},so(q)),
       gid => formula_sat_reduct_to(ast,root_fallback,hnodup,attachments,U,authored,authored_ext2,s,Inr{gid},
         Groups.generated_group(ast,root_fallback,attachments,gid),
         {==},sg(gid)))

# [proof->req~clafer-gluing-declarations~1]
# [proof->req~clafer-compile-groups~1]
def descended_model_to(+ast: Traversal.AST, +root_fallback: Occurrence.At(ast),
    +hnodup: {Lookup.is_nodup_ids(Traversal.ast_entries(ast)) == True{} : Bool},
    +attachments: CompileInput.Attachments(ast), -U: Data,
    -authored: @q: CompileInput.ConstraintId<ast> ->
      @b: Graph.Code<Compile.extra_vertices(ast,attachments,q),Compile.extra_edges(ast,attachments,q),Vertex.Code<U>,Arrow.Code<U>> -> Type,
    authored_ext1: Diagram.Extensional(CompileInput.ConstraintId<ast>,
      Compile.extra_vertices(ast,attachments),Compile.extra_edges(ast,attachments),
      Vertex.Code<U>,Arrow.Code<U>,authored),
    authored_ext2: Diagram.Extensional(CompileInput.ConstraintId<ast>,
      Compile.extra_vertices(ast,attachments),Compile.extra_edges(ast,attachments),
      Vertex.Code<U>,Arrow.Code<U>,authored),
    +s: Structural.Configuration<Core.entry_count(ast),U>,
    hm1: Model.IsModel(
      Groups.GroupSymbols(ast,root_fallback),
      Groups.GroupVocabVertices(ast,root_fallback,attachments),
      Groups.GroupVocabEdges(ast,root_fallback,attachments),
      Groups.group_vocab_arity(ast,root_fallback,attachments),
      Occurrence.At(ast),
      FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
      Vertex.Code<U>,Arrow.Code<U>,
      Gluing.graph(Occurrence.At(ast),Occurrence.At(ast),Context.DeclId,
        FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
        Occurrence.At(ast),
        FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
        CompileFamily.family_code(ast,root_fallback),
        CompileFamily.roles_code(ast,root_fallback),
        Groups.group_image_code(ast,root_fallback)),
      BankCode.Member(Occurrence.At(ast),Occurrence.At(ast),
        FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
        Groups.CompleteFormulaId(ast,root_fallback),
        Groups.GroupSymbols(ast,root_fallback),
        Groups.GroupVocabVertices(ast,root_fallback,attachments),
        Groups.GroupVocabEdges(ast,root_fallback,attachments),
        Groups.glued_bank_code(ast,root_fallback,hnodup,attachments)),
      Groups.group_meaning(ast,root_fallback,attachments,U,authored),
      descend_groups(ast,root_fallback,U,s)),
    hm2: Model.IsModel(
      Groups.GroupSymbols(ast,root_fallback),
      Groups.GroupVocabVertices(ast,root_fallback,attachments),
      Groups.GroupVocabEdges(ast,root_fallback,attachments),
      Groups.group_vocab_arity(ast,root_fallback,attachments),
      Occurrence.At(ast),
      FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
      Vertex.Code<U>,Arrow.Code<U>,
      Gluing.graph(Occurrence.At(ast),Occurrence.At(ast),Context.DeclId,
        FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
        Occurrence.At(ast),
        FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
        CompileFamily.family_code(ast,root_fallback),
        CompileFamily.roles_code(ast,root_fallback),
        Groups.group_image_code(ast,root_fallback)),
      BankCode.Member(Occurrence.At(ast),Occurrence.At(ast),
        FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
        Groups.CompleteFormulaId(ast,root_fallback),
        Groups.GroupSymbols(ast,root_fallback),
        Groups.GroupVocabVertices(ast,root_fallback,attachments),
        Groups.GroupVocabEdges(ast,root_fallback,attachments),
        Groups.glued_bank_code(ast,root_fallback,hnodup,attachments)),
      Groups.group_meaning(ast,root_fallback,attachments,U,authored),
      descend_groups(ast,root_fallback,U,s))) ->
    (@+q: Compile.FormulaId(ast,root_fallback) ->
      FormulaSatisfaction.At(
        Groups.GroupSymbols(ast,root_fallback),
        Groups.GroupVocabVertices(ast,root_fallback,attachments),
        Groups.GroupVocabEdges(ast,root_fallback,attachments),
        Occurrence.At(ast),
        FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
        Vertex.Code<U>,Arrow.Code<U>,
        Groups.group_meaning(ast,root_fallback,attachments,U,authored),
        Bridge.interpret_ast_code(ast,root_fallback,U,s),
        Groups.promote(ast,root_fallback,attachments,Occurrence.At(ast),
          FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
          Compile.formula_at(ast,root_fallback,hnodup,attachments,q)))) &
    (@+gid: Groups.GroupId(ast,root_fallback) ->
      FormulaSatisfaction.At(
        Groups.GroupSymbols(ast,root_fallback),
        Groups.GroupVocabVertices(ast,root_fallback,attachments),
        Groups.GroupVocabEdges(ast,root_fallback,attachments),
        Occurrence.At(ast),
        FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
        Vertex.Code<U>,Arrow.Code<U>,
        Groups.group_meaning(ast,root_fallback,attachments,U,authored),
        Bridge.interpret_ast_code(ast,root_fallback,U,s),
        Groups.generated_group(ast,root_fallback,attachments,gid))):
  descended_model_to_split(ast,root_fallback,hnodup,attachments,U,authored,authored_ext1,authored_ext2,s,
    Groups.glued_model_to(ast,root_fallback,hnodup,attachments,
      Vertex.Code<U>,Arrow.Code<U>,
      Groups.group_meaning(ast,root_fallback,attachments,U,authored),
      descend_groups(ast,root_fallback,U,s),hm1,hm2))

# [proof->req~clafer-gluing-declarations~1]
# [proof->req~clafer-compile-groups~1]
def descended_model_of(+ast: Traversal.AST, +root_fallback: Occurrence.At(ast),
    +hnodup: {Lookup.is_nodup_ids(Traversal.ast_entries(ast)) == True{} : Bool},
    +attachments: CompileInput.Attachments(ast), -U: Data,
    -authored: @q: CompileInput.ConstraintId<ast> ->
      @b: Graph.Code<Compile.extra_vertices(ast,attachments,q),Compile.extra_edges(ast,attachments,q),Vertex.Code<U>,Arrow.Code<U>> -> Type,
    authored_ext1: Diagram.Extensional(CompileInput.ConstraintId<ast>,
      Compile.extra_vertices(ast,attachments),Compile.extra_edges(ast,attachments),
      Vertex.Code<U>,Arrow.Code<U>,authored),
    authored_ext2: Diagram.Extensional(CompileInput.ConstraintId<ast>,
      Compile.extra_vertices(ast,attachments),Compile.extra_edges(ast,attachments),
      Vertex.Code<U>,Arrow.Code<U>,authored),
    authored_ext3: Diagram.Extensional(CompileInput.ConstraintId<ast>,
      Compile.extra_vertices(ast,attachments),Compile.extra_edges(ast,attachments),
      Vertex.Code<U>,Arrow.Code<U>,authored),
    +s: Structural.Configuration<Core.entry_count(ast),U>,
    sat_orig: @+q: Compile.FormulaId(ast,root_fallback) ->
      FormulaSatisfaction.At(
        Groups.GroupSymbols(ast,root_fallback),
        Groups.GroupVocabVertices(ast,root_fallback,attachments),
        Groups.GroupVocabEdges(ast,root_fallback,attachments),
        Occurrence.At(ast),
        FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
        Vertex.Code<U>,Arrow.Code<U>,
        Groups.group_meaning(ast,root_fallback,attachments,U,authored),
        Bridge.interpret_ast_code(ast,root_fallback,U,s),
        Groups.promote(ast,root_fallback,attachments,Occurrence.At(ast),
          FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
          Compile.formula_at(ast,root_fallback,hnodup,attachments,q))),
    bcts: @+gid: Groups.GroupId(ast,root_fallback) ->
      BatchChildTyped(Core.entry_count(ast),U,CompileFamily.family_code(ast,root_fallback),s,
        Support.id_val(Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback),gid)),
    holds_grp: @+gid: Groups.GroupId(ast,root_fallback) ->
      Support.Holds(Core.entry_count(ast),U,CompileFamily.family_code(ast,root_fallback),s,
        Support.id_val(Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback),gid))) ->
    Model.IsModel(
      Groups.GroupSymbols(ast,root_fallback),
      Groups.GroupVocabVertices(ast,root_fallback,attachments),
      Groups.GroupVocabEdges(ast,root_fallback,attachments),
      Groups.group_vocab_arity(ast,root_fallback,attachments),
      Occurrence.At(ast),
      FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
      Vertex.Code<U>,Arrow.Code<U>,
      Gluing.graph(Occurrence.At(ast),Occurrence.At(ast),Context.DeclId,
        FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
        Occurrence.At(ast),
        FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
        CompileFamily.family_code(ast,root_fallback),
        CompileFamily.roles_code(ast,root_fallback),
        Groups.group_image_code(ast,root_fallback)),
      BankCode.Member(Occurrence.At(ast),Occurrence.At(ast),
        FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
        Groups.CompleteFormulaId(ast,root_fallback),
        Groups.GroupSymbols(ast,root_fallback),
        Groups.GroupVocabVertices(ast,root_fallback,attachments),
        Groups.GroupVocabEdges(ast,root_fallback,attachments),
        Groups.glued_bank_code(ast,root_fallback,hnodup,attachments)),
      Groups.group_meaning(ast,root_fallback,attachments,U,authored),
      descend_groups(ast,root_fallback,U,s)):
  Groups.glued_model_of(ast,root_fallback,hnodup,attachments,
    Vertex.Code<U>,Arrow.Code<U>,
    Groups.group_meaning(ast,root_fallback,attachments,U,authored),
    group_meaning_respects(ast,root_fallback,attachments,U,authored,authored_ext1),
    descend_groups(ast,root_fallback,U,s),
    q => formula_sat_reduct_of(ast,root_fallback,hnodup,attachments,U,authored,authored_ext2,s,Inl{q},
      Groups.promote(ast,root_fallback,attachments,Occurrence.At(ast),
        FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
        Compile.formula_at(ast,root_fallback,hnodup,attachments,q)),
      {==},sat_orig(q)),
    gid => formula_sat_reduct_of(ast,root_fallback,hnodup,attachments,U,authored,authored_ext3,s,Inr{gid},
      Groups.generated_group(ast,root_fallback,attachments,gid),
      {==},generated_group_of(ast,root_fallback,attachments,U,authored,s,gid,bcts(gid),holds_grp(gid))))
