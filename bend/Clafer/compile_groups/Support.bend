import Base
import ../structural_semantics/Core.bend as Core
import ../structural_semantics/Structural.bend as Structural
import ../structural_semantics/Interpret.bend as Interpret
import ../structural_semantics/Normalization.bend as Normalization
import ../compile_basic/Binding.bend as CompileBinding
import ../compile_structure/Lookup.bend as Lookup
import ../syntax/Data.bend as Syntax
import ../syntax/Defaults.bend as Defaults
import ../shape/Slots.bend as Slots
import ../mcs_family/Reference.bend as FamilyRef
import ../mcs_family/Family.bend as Family
import ../mcs_family/Shared.bend as Shared
import ../mcs_family/Occurrence.bend as FamOcc
import ../mcs_family/Roles.bend as Roles
import ../mcs_family/Canonical.bend as Canonical
import ../../FormalCD/vocabulary/Formula.bend as Formula
import ../../DPGraph/ambient/Vertex.bend as Vertex
import ../../DPGraph/ambient/Arrow.bend as Arrow
import ../../DPGraph/ambient/Binding.bend as Ambient
import ../../DPGraph/admitted/Pair.bend as Pair
import ../../DPGraph/interpretation/Witness.bend as Witness
import ../../DPGraph/multiplicity/Range.bend as Range
import ../../DPGraph/semantic/Diagram.bend as Diagram
import ../../DPGraph/semantic/Fixture.bend as Logic
import ../../DPGraph/semantic/Function.bend as Fn
import ../../DPGraph/semantic/Graph.bend as Graph
import ../../DPGraph/semantic/Semantics.bend as Semantics
import ../../DPGraph/signature/Index.bend as Index
import ../../DPGraph/signature/Vocabulary.bend as Builtin

# SoSyM §4.2.1, §6.2.2, B.4 Definition 8 and Appendix 3; accepted D6 rule
# (docs/group-compilation.md): independent effective group meaning (own +
# super-hierarchy child-head union by ambient identity, zero-count empty
# inventories) and group arity/binding/interpretation support.

# ============================================================================
# Section 1: Reflexive Super Ancestry & Independent Group Meaning
# ============================================================================

# Reflexive-transitive super hierarchy over arbitrary carrier C (Groups.Ancestor).
# Unindexed SuperChain<C,family> keeps structural recursion strictly decreasing left-to-right.
type SuperChain<-C: Data, -family: Family.Code<C>> is Data:
  ChainEnd{+node: C}
  ChainTail{
    +prev: SuperChain<C,family>,
    +next_node: C,
    +edge: Family.SuperAt(C,family,chain_end(C,family,prev),Some{next_node})
  }

def chain_start(-C: Data, -family: Family.Code<C>, ch: SuperChain<C,family>) -> C:
  match ch:
    case ChainEnd{node}: node
    case ChainTail{prev,nxt,edge}: chain_start(C,family,prev)

def chain_end(-C: Data, -family: Family.Code<C>, ch: SuperChain<C,family>) -> C:
  match ch:
    case ChainEnd{node}: node
    case ChainTail{prev,nxt,edge}: nxt

def chain_append_step(-C: Data, +family: Family.Code<C>,
    +prev: SuperChain<C,family>, +nxt: C,
    +edge: Family.SuperAt(C,family,chain_end(C,family,prev),Some{nxt}),
    +c1: SuperChain<C,family>,
    sub: &res: SuperChain<C,family> ->
      ({chain_start(C,family,res) == chain_start(C,family,c1) : C} &
       {chain_end(C,family,res) == chain_end(C,family,prev) : C})) ->
    (&res: SuperChain<C,family> ->
      ({chain_start(C,family,res) == chain_start(C,family,c1) : C} &
       {chain_end(C,family,res) == nxt : C})):
  match sub:
    case (mid_ch,(hs,he)):
      +mid_ch: SuperChain<C,family> = mid_ch
      +edge_cast: Family.SuperAt(C,family,chain_end(C,family,mid_ch),Some{nxt}) =
        %he_sym@Equal.sym(C,chain_end(C,family,mid_ch),chain_end(C,family,prev),he) :
          Family.SuperAt(C,family,_,Some{nxt})
        edge
      (ChainTail{mid_ch,nxt,edge_cast},(hs,{==}))

def chain_append(-C: Data, +family: Family.Code<C>,
    +c2: SuperChain<C,family>, +c1: SuperChain<C,family>,
    +hjoin: {chain_end(C,family,c1) == chain_start(C,family,c2) : C}) ->
    (&res: SuperChain<C,family> ->
      ({chain_start(C,family,res) == chain_start(C,family,c1) : C} &
       {chain_end(C,family,res) == chain_end(C,family,c2) : C})):
  match c2:
    case ChainEnd{node}:
      (c1,({==},hjoin))
    case ChainTail{prev,nxt,edge}:
      +prev: SuperChain<C,family> = prev
      +nxt: C = nxt
      chain_append_step(C,family,prev,nxt,edge,c1,chain_append(C,family,prev,c1,hjoin))

type Ancestor<-C: Data, -family: Family.Code<C>, -p: C, -s: C> is Data:
  Ancestor{
    +chain: SuperChain<C,family>,
    +start_eq: {chain_start(C,family,chain) == p : C},
    +end_eq: {chain_end(C,family,chain) == s : C}
  }

def ancestor_refl(-C: Data, -family: Family.Code<C>, +p: C) -> Ancestor<C,family,p,p>:
  Ancestor{ChainEnd{p},{==},{==}}

def ancestor_tail(-C: Data, +family: Family.Code<C>, +p: C, +b: C, +s: C,
    +prev: Ancestor<C,family,p,b>,
    +edge: Family.SuperAt(C,family,b,Some{s})) -> Ancestor<C,family,p,s>:
  match prev:
    case Ancestor{ch,hs,he}:
      +ch: SuperChain<C,family> = ch
      +edge_ch: Family.SuperAt(C,family,chain_end(C,family,ch),Some{s}) =
        %he_sym@Equal.sym(C,chain_end(C,family,ch),b,he) : Family.SuperAt(C,family,_,Some{s})
        edge
      Ancestor{ChainTail{ch,s,edge_ch},hs,{==}}

def ancestor_single(-C: Data, +family: Family.Code<C>, +p: C, +s: C,
    +edge: Family.SuperAt(C,family,p,Some{s})) -> Ancestor<C,family,p,s>:
  ancestor_tail(C,family,p,p,s,ancestor_refl(C,family,p),edge)

def ancestor_trans_step(-C: Data, +family: Family.Code<C>, +a: C, +c: C,
    +ch1: SuperChain<C,family>, +ch2: SuperChain<C,family>,
    +hs1: {chain_start(C,family,ch1) == a : C},
    +he2: {chain_end(C,family,ch2) == c : C},
    sub: &res: SuperChain<C,family> ->
      ({chain_start(C,family,res) == chain_start(C,family,ch1) : C} &
       {chain_end(C,family,res) == chain_end(C,family,ch2) : C})) ->
    Ancestor<C,family,a,c>:
  match sub:
    case (res,(hrs,hre)):
      +res: SuperChain<C,family> = res
      Ancestor{
        res,
        Equal.trans(C,chain_start(C,family,res),chain_start(C,family,ch1),a,hrs,hs1),
        Equal.trans(C,chain_end(C,family,res),chain_end(C,family,ch2),c,hre,he2)
      }

def ancestor_trans(-C: Data, +family: Family.Code<C>, +a: C, +b: C, +c: C,
    +p1: Ancestor<C,family,a,b>, +p2: Ancestor<C,family,b,c>) -> Ancestor<C,family,a,c>:
  match p1 p2:
    case Ancestor{ch1,hs1,he1} Ancestor{ch2,hs2,he2}:
      +ch1: SuperChain<C,family> = ch1
      +ch2: SuperChain<C,family> = ch2
      +hjoin: {chain_end(C,family,ch1) == chain_start(C,family,ch2) : C} =
        Equal.trans(C,chain_end(C,family,ch1),b,chain_start(C,family,ch2),
          he1,Equal.sym(C,chain_start(C,family,ch2),b,hs2))
      ancestor_trans_step(C,family,a,c,ch1,ch2,hs1,he2,chain_append(C,family,ch2,ch1,hjoin))

type GroupRangeBox<-C: Data, -H: Data, -U: Data, -lookup: C -> Family.Row<C>, -p: C, -key: Fn.Code<H,U>> is Type:
  GroupRangeBox{
    bounds: Range.InRange(H,U,key,Defaults.group_range(Syntax.effective_group(Family.group(C,lookup(p)))))
  }

def GroupInRange(-C: Data, -H: Data, -U: Data, family: Family.Code<C>, -p: C, -key: Fn.Code<H,U>) -> Type:
  match family:
    case Family.Code{root,Fn.Code{lookup}}:
      GroupRangeBox<C,H,U,lookup,p,key>

# [impl->req~clafer-compile-groups~1]
# Set union of containment fibers at one actual parent over Structural.Configuration<n,U>.
# Multiple own/inherited paths to the same ambient child object share its U key and count once;
# distinct bag-reference occurrences with equal target have distinct U keys and count separately.
type ChildObjectsFiber<-n: Nat, -U: Data, -family: Family.Code<Index.At(n)>,
    -s: Structural.Configuration<n,U>, -p: Index.At(n), -x: U> is Data:
  ChildObjectWitness{
    +anc_decl: Index.At(n),
    +anc_path: Ancestor<Index.At(n),family,p,anc_decl>,
    +child_decl: Index.At(n),
    +parent_eq: Family.ParentAt(Index.At(n),family,child_decl,Some{anc_decl}),
    +obj: U,
    +mem: Structural.InContains(n,U,s,child_decl,x,obj)
  }

def child_objects_obj(-n: Nat, -U: Data, -family: Family.Code<Index.At(n)>,
    -s: Structural.Configuration<n,U>, -p: Index.At(n), -x: U,
    w: ChildObjectsFiber<n,U,family,s,p,x>) -> U:
  match w:
    case ChildObjectWitness{a,ha,c,hc,obj,mem}: obj

def child_objects_key(-n: Nat, -U: Data, -family: Family.Code<Index.At(n)>,
    -s: Structural.Configuration<n,U>, -p: Index.At(n), -x: U) ->
    Fn.Code<ChildObjectsFiber<n,U,family,s,p,x>,U>:
  Fn.Code{child_objects_obj(n,U,family,s,p,x)}

def ChildObjects(+n: Nat, -U: Data, +family: Family.Code<Index.At(n)>,
    +s: Structural.Configuration<n,U>, +p: Index.At(n), +x: U, +y: U) -> Type:
  &w: ChildObjectsFiber<n,U,family,s,p,x> -> {child_objects_obj(n,U,family,s,p,x,w) == y : U}

# [impl->req~clafer-compile-groups~1]
def Holds(+n: Nat, -U: Data, +family: Family.Code<Index.At(n)>,
    +s: Structural.Configuration<n,U>, +p: Index.At(n)) -> Type:
  @+x: U -> Structural.InHead(n,U,s,p,x) ->
    GroupInRange(Index.At(n),ChildObjectsFiber<n,U,family,s,p,x>,U,family,p,
      child_objects_key(n,U,family,s,p,x))

# ============================================================================
# Section 2: Group Arities, Full Canonical-Role Bindings & Concrete-Owner Bank
# ============================================================================

type Ancestors<-C: Data, -family: Family.Code<C>, -p: C> is Data:
  AncNode{+val: C, +anc: Ancestor<C,family,p,val>}

def anc_val(-C: Data, -family: Family.Code<C>, -p: C, a: Ancestors<C,family,p>) -> C:
  match a:
    case AncNode{val,anc}: val

def anc_proof(-C: Data, -family: Family.Code<C>, -p: C, +a: Ancestors<C,family,p>) ->
    Ancestor<C,family,p,anc_val(C,family,p,a)>:
  match a:
    case AncNode{val,anc}: anc

# Each inventory entry is a declaration head, never its reference target.
type Child<-C: Data, -family: Family.Code<C>, -p: C> is Data:
  ChildNode{
    +anc: Ancestors<C,family,p>,
    +decl: C,
    +parent_eq: Family.ParentAt(C,family,decl,Some{anc_val(C,family,p,anc)})
  }

def child_anc(-C: Data, -family: Family.Code<C>, -p: C, c: Child<C,family,p>) -> Ancestors<C,family,p>:
  match c:
    case ChildNode{anc,decl,pe}: anc

def child_decl(-C: Data, -family: Family.Code<C>, -p: C, c: Child<C,family,p>) -> C:
  match c:
    case ChildNode{anc,decl,pe}: decl

def child_parent_eq(-C: Data, -family: Family.Code<C>, -p: C, +c: Child<C,family,p>) ->
    Family.ParentAt(C,family,child_decl(C,family,p,c),Some{anc_val(C,family,p,child_anc(C,family,p,c))}):
  match c:
    case ChildNode{anc,decl,pe}: pe

def Vertex(-C: Data, -family: Family.Code<C>, -p: C) -> Data:
  Either<&2,&2,Ancestors<C,family,p>,Child<C,family,p>>

type Edge<-C: Data, -family: Family.Code<C>, -p: C> is Data:
  HeadEdge{+child: Child<C,family,p>}
  InclusionEdge{
    +sub: Ancestors<C,family,p>,
    +sup: Ancestors<C,family,p>,
    +super_eq: Family.SuperAt(C,family,anc_val(C,family,p,sub),Some{anc_val(C,family,p,sup)})
  }

def edge_source(-C: Data, -family: Family.Code<C>, -p: C, e: Edge<C,family,p>) -> Vertex(C,family,p):
  match e:
    case HeadEdge{c}: Inl{child_anc(C,family,p,c)}
    case InclusionEdge{s,t,h}: Inl{s}

def edge_target(-C: Data, -family: Family.Code<C>, -p: C, e: Edge<C,family,p>) -> Vertex(C,family,p):
  match e:
    case HeadEdge{c}: Inr{c}
    case InclusionEdge{s,t,h}: Inl{t}

def arity_shape(-C: Data, +family: Family.Code<C>, +p: C) ->
    Graph.Shape<Vertex(C,family,p),Edge<C,family,p>>:
  Graph.Shape{
    Fn.Code{e => edge_source(C,family,p,e)},
    Fn.Code{e => edge_target(C,family,p,e)}
  }

def arity_shape_valid(-C: Data, +family: Family.Code<C>, +p: C) ->
    Graph.ShapeValid(Vertex(C,family,p),Edge<C,family,p>,arity_shape(C,family,p)):
  (e => (edge_source(C,family,p,e),{==}),
   e => (edge_target(C,family,p,e),{==}))

def context(-C: Data, -family: Family.Code<C>, +p: C) -> Vertex(C,family,p):
  Inl{AncNode{p,ancestor_refl(C,family,p)}}

def bound_vertex(-C: Data, -family: Family.Code<C>, -p: C, v: Vertex(C,family,p)) -> C:
  match v:
    case Inl{s}: anc_val(C,family,p,s)
    case Inr{c}: child_decl(C,family,p,c)

def enabled_of_true(-b: Bool, hb: {b == True{} : Bool}) -> Slots.Enabled(b):
  %hs@Equal.sym(Bool,b,True{},hb) : Slots.Enabled(_)
  Unit{}

def head_selected_of_some(-C: Data, -lookup: C -> Family.Row<C>, -c: C,
    -m: Maybe<&2,C>, -y: C, hs: {Some{y} == m : Maybe<&2,C>}) ->
    FamOcc.Selected(C,lookup,c,m):
  %hs : FamOcc.Selected(C,lookup,c,_)
  Shared.Head{}

def head_selected_source(-C: Data, -root: C, -lookup: C -> Family.Row<C>, +c: C,
    -m: Maybe<&2,C>, -y: C, +hs: {Some{y} == m : Maybe<&2,C>}) ->
    {Roles.source_inclusion(C,C,root,lookup,
      x => slot => Canonical.vertex(C,root,lookup,x,slot),
      c,m,head_selected_of_some(C,lookup,c,m,y,hs)) == c : C}:
  %h@hs :
    {Roles.source_inclusion(C,C,root,lookup,
      x => slot => Canonical.vertex(C,root,lookup,x,slot),
      c,_,head_selected_of_some(C,lookup,c,_,y,h)) == c : C}
  {==}

def head_selected_target(-C: Data, -root: C, -lookup: C -> Family.Row<C>, +c: C,
    -m: Maybe<&2,C>, +y: C, +hs: {Some{y} == m : Maybe<&2,C>}) ->
    {Roles.target_inclusion(C,C,root,lookup,
      x => slot => Canonical.vertex(C,root,lookup,x,slot),
      c,m,head_selected_of_some(C,lookup,c,m,y,hs)) == y : C}:
  %h@hs :
    {Roles.target_inclusion(C,C,root,lookup,
      x => slot => Canonical.vertex(C,root,lookup,x,slot),
      c,_,head_selected_of_some(C,lookup,c,_,y,h)) == y : C}
  {==}

def head_arrow_for_family(-C: Data, +family: Family.Code<C>, +p: C, +c: Child<C,family,p>) ->
    FamOcc.MapId<C,family>:
  match family:
    case Family.Code{root,Fn.Code{lookup}}:
      match c:
        case ChildNode{anc,decl,pe}:
          +fam: Family.Code<C> = Family.Code{root,Fn.Code{lookup}}
          +decl: C = decl
          +a: C = anc_val(C,fam,p,anc)
          FamOcc.Ordinary{
            decl,
            Family.MapBox{Slots.HeadMap{
              enabled_of_true(
                FamilyRef.present(C,Family.parent(C,lookup(decl))),
                Equal.cong(Maybe<&2,C>,Bool,FamilyRef.present(C),Family.parent(C,lookup(decl)),Some{a},pe))
            }}
          }

def inclusion_arrow_for_family(-C: Data, +family: Family.Code<C>, +p: C,
    +s: Ancestors<C,family,p>, +t: Ancestors<C,family,p>,
    +h: Family.SuperAt(C,family,anc_val(C,family,p,s),Some{anc_val(C,family,p,t)})) ->
    FamOcc.MapId<C,family>:
  match family:
    case Family.Code{root,Fn.Code{lookup}}:
      +fam: Family.Code<C> = Family.Code{root,Fn.Code{lookup}}
      +sv: C = anc_val(C,fam,p,s)
      +tv: C = anc_val(C,fam,p,t)
      FamOcc.Inclusion{
        sv,
        FamOcc.SelectedBox{
          head_selected_of_some(C,lookup,sv,Family.super(C,lookup(sv)),tv,
            Equal.sym(Maybe<&2,C>,Family.super(C,lookup(sv)),Some{tv},h))
        }
      }

def bound_edge(-C: Data, +family: Family.Code<C>, +p: C, +e: Edge<C,family,p>) ->
    FamOcc.MapId<C,family>:
  match e:
    case HeadEdge{c}: head_arrow_for_family(C,family,p,c)
    case InclusionEdge{s,t,h}: inclusion_arrow_for_family(C,family,p,s,t,h)

def binding_code(-C: Data, +family: Family.Code<C>, +p: C) ->
    Graph.Code<Vertex(C,family,p),Edge<C,family,p>,C,FamOcc.MapId<C,family>>:
  Graph.Code{
    Fn.Code{v => bound_vertex(C,family,p,v)},
    Fn.Code{e => bound_edge(C,family,p,e)}
  }

def binding_context(-C: Data, +family: Family.Code<C>, +p: C) ->
    {bound_vertex(C,family,p,context(C,family,p)) == p : C}:
  {==}

def binding_edge_valid_at(-C: Data, +family: Family.Code<C>, +p: C, +e: Edge<C,family,p>) ->
    Graph.EdgeAt(Vertex(C,family,p),Edge<C,family,p>,C,FamOcc.MapId<C,family>,
      arity_shape(C,family,p),
      Roles.graph(C,C,family,Canonical.code(C,family)),
      binding_code(C,family,p),e):
  match family:
    case Family.Code{root,Fn.Code{lookup}}:
      match e:
        case HeadEdge{ChildNode{anc,decl,pe}}:
          +fam: Family.Code<C> = Family.Code{root,Fn.Code{lookup}}
          +anc: Ancestors<C,fam,p> = anc
          +decl: C = decl
          +a: C = anc_val(C,fam,p,anc)
          +pe: {Family.parent(C,lookup(decl)) == Some{a} : Maybe<&2,C>} = pe
          +arr: FamOcc.MapId<C,fam> = head_arrow_for_family(C,fam,p,ChildNode{anc,decl,pe})
          (arr,
           ({==},
            (Equal.cong(Maybe<&2,C>,C,opt => FamilyRef.get(C,opt,decl),Family.parent(C,lookup(decl)),Some{a},pe),
             {==})))
        case InclusionEdge{s,t,h}:
          +fam: Family.Code<C> = Family.Code{root,Fn.Code{lookup}}
          +s: Ancestors<C,fam,p> = s
          +t: Ancestors<C,fam,p> = t
          +sv: C = anc_val(C,fam,p,s)
          +tv: C = anc_val(C,fam,p,t)
          +h: {Family.super(C,lookup(sv)) == Some{tv} : Maybe<&2,C>} = h
          +hs: {Some{tv} == Family.super(C,lookup(sv)) : Maybe<&2,C>} =
            Equal.sym(Maybe<&2,C>,Family.super(C,lookup(sv)),Some{tv},h)
          +arr: FamOcc.MapId<C,fam> = inclusion_arrow_for_family(C,fam,p,s,t,h)
          (arr,
           ({==},
            (head_selected_source(C,root,lookup,sv,Family.super(C,lookup(sv)),tv,hs),
             head_selected_target(C,root,lookup,sv,Family.super(C,lookup(sv)),tv,hs))))

def binding_valid(-C: Data, +family: Family.Code<C>, +p: C) ->
    Graph.Valid(Vertex(C,family,p),Edge<C,family,p>,C,FamOcc.MapId<C,family>,
      arity_shape(C,family,p),
      Roles.graph(C,C,family,Canonical.code(C,family)),
      binding_code(C,family,p)):
  (v => (bound_vertex(C,family,p,v),{==}),
   e => binding_edge_valid_at(C,family,p,e))

# [proof->req~clafer-compile-groups~1]
def child_to(-C: Data, +family: Family.Code<C>, +p: C, +c: C,
    ex: &k: Child<C,family,p> -> {child_decl(C,family,p,k) == c : C}) ->
    (&s: C -> (Ancestor<C,family,p,s> & Family.ParentAt(C,family,c,Some{s}))):
  match ex:
    case (ChildNode{AncNode{s,hs},c_prime,hc},heq):
      +s: C = s
      +hs: Ancestor<C,family,p,s> = hs
      +c_prime: C = c_prime
      +hc_c: Family.ParentAt(C,family,c,Some{s}) =
        %heq : Family.ParentAt(C,family,_,Some{s})
        hc
      (s,(hs,hc_c))

# [proof->req~clafer-compile-groups~1]
def child_of(-C: Data, +family: Family.Code<C>, +p: C, +c: C,
    ex: &s: C -> (Ancestor<C,family,p,s> & Family.ParentAt(C,family,c,Some{s}))) ->
    (&k: Child<C,family,p> -> {child_decl(C,family,p,k) == c : C}):
  match ex:
    case (s,(hs,hc)):
      (ChildNode{AncNode{s,hs},c,hc},{==})

# One generated symbol for every concrete context, including empty groups.
type Id<-C: Data, -family: Family.Code<C>> is Data:
  GroupId{+val: C, +concrete: Family.AbstractAt(C,family,val,False{})}

def id_val(-C: Data, -family: Family.Code<C>, gid: Id<C,family>) -> C:
  match gid:
    case GroupId{val,concrete}: val

def id_concrete(-C: Data, -family: Family.Code<C>, +gid: Id<C,family>) ->
    Family.AbstractAt(C,family,id_val(C,family,gid),False{}):
  match gid:
    case GroupId{val,concrete}: concrete

def id_vertices(-C: Data, +family: Family.Code<C>, gid: Id<C,family>) -> Data:
  Vertex(C,family,id_val(C,family,gid))

def id_edges(-C: Data, +family: Family.Code<C>, gid: Id<C,family>) -> Data:
  Edge<C,family,id_val(C,family,gid)>

def id_arity(-C: Data, +family: Family.Code<C>, gid: Id<C,family>) ->
    Graph.Shape<id_vertices(C,family,gid),id_edges(C,family,gid)>:
  arity_shape(C,family,id_val(C,family,gid))

def signature(-C: Data, +family: Family.Code<C>) ->
    Diagram.Signature<Id<C,family>,id_vertices(C,family),id_edges(C,family),id_arity(C,family)>:
  Diagram.Signature{
    gid => (arity_shape(C,family,id_val(C,family,gid)),
      ({==},arity_shape_valid(C,family,id_val(C,family,gid))))
  }

# [impl->req~clafer-compile-formulas~1]
def formula(-C: Data, +family: Family.Code<C>, +gid: Id<C,family>) ->
    Formula.Code<Id<C,family>,id_vertices(C,family),id_edges(C,family),
      C,FamOcc.MapId<C,family>>:
  Formula.Formula{gid,binding_code(C,family,id_val(C,family,gid))}

def formula_valid(-C: Data, +family: Family.Code<C>, +gid: Id<C,family>) ->
    Formula.Valid(Id<C,family>,id_vertices(C,family),id_edges(C,family),id_arity(C,family),
      C,FamOcc.MapId<C,family>,
      Roles.graph(C,C,family,Canonical.code(C,family)),
      formula(C,family,gid)):
  binding_valid(C,family,id_val(C,family,gid))

# ============================================================================
# Section 3: Ambient Child-Object Union & Extensional Group Interpretation
# ============================================================================

def FnAtData(-A: Data, -B: Data, code: Fn.Code<A,B>, -x: A, -y: B) -> Data:
  match code:
    case Fn.Code{f}:
      {y == f(x) : B}

type ContextMember<-C: Data, -U: Data, -family: Family.Code<C>, -p: C,
    -d: Graph.Code<Vertex(C,family,p),Edge<C,family,p>,Vertex.Code<U>,Arrow.Code<U>>, -x: U> is Data:
  ContextWitness{
    +vtx: Vertex.Code<U>,
    +vtx_at: FnAtData(Vertex(C,family,p),Vertex.Code<U>,
      Graph.vertex_code(Vertex(C,family,p),Edge<C,family,p>,Vertex.Code<U>,Arrow.Code<U>,d),
      context(C,family,p),vtx),
    +mem: Structural.Member<U,vtx,x>
  }

type ObjectsFiber<-C: Data, -U: Data, -family: Family.Code<C>, -p: C,
    -d: Graph.Code<Vertex(C,family,p),Edge<C,family,p>,Vertex.Code<U>,Arrow.Code<U>>, -x: U> is Data:
  ObjectsWitness{
    +child: Child<C,family,p>,
    +obj: U,
    +arrow: Arrow.Code<U>,
    +arrow_at: FnAtData(Edge<C,family,p>,Arrow.Code<U>,
      Graph.edge_code(Vertex(C,family,p),Edge<C,family,p>,Vertex.Code<U>,Arrow.Code<U>,d),
      HeadEdge{child},arrow),
    +mem: Structural.Member<Pair.LinkPair<U,U>,
      Normalization.ambient_vertex(U,arrow),
      Pair.LinkPair{x,obj}>
  }

def objects_fiber_obj(-C: Data, -U: Data, -family: Family.Code<C>, -p: C,
    -d: Graph.Code<Vertex(C,family,p),Edge<C,family,p>,Vertex.Code<U>,Arrow.Code<U>>, -x: U,
    w: ObjectsFiber<C,U,family,p,d,x>) -> U:
  match w:
    case ObjectsWitness{c,obj,arr,arr_at,mem}: obj

def objects_fiber_key(-C: Data, -U: Data, -family: Family.Code<C>, -p: C,
    -d: Graph.Code<Vertex(C,family,p),Edge<C,family,p>,Vertex.Code<U>,Arrow.Code<U>>, -x: U) ->
    Fn.Code<ObjectsFiber<C,U,family,p,d,x>,U>:
  Fn.Code{objects_fiber_obj(C,U,family,p,d,x)}

def Objects(-C: Data, -U: Data, +family: Family.Code<C>, +p: C,
    +d: Graph.Code<Vertex(C,family,p),Edge<C,family,p>,Vertex.Code<U>,Arrow.Code<U>>,
    +x: U, +y: U) -> Type:
  &w: ObjectsFiber<C,U,family,p,d,x> -> {objects_fiber_obj(C,U,family,p,d,x,w) == y : U}

# [impl->req~clafer-compile-groups~1]
def raw_meaning_at(-C: Data, -U: Data, +family: Family.Code<C>, -p: C,
    -d: Graph.Code<Vertex(C,family,p),Edge<C,family,p>,Vertex.Code<U>,Arrow.Code<U>>) -> Type:
  @+x: U -> ContextMember<C,U,family,p,d,x> ->
    GroupInRange(C,ObjectsFiber<C,U,family,p,d,x>,U,family,p,
      objects_fiber_key(C,U,family,p,d,x))

# [impl->req~clafer-compile-groups~1]
def raw_meaning(-C: Data, -U: Data, +family: Family.Code<C>,
    gid: Id<C,family>,
    d: Graph.Code<id_vertices(C,family,gid),id_edges(C,family,gid),Vertex.Code<U>,Arrow.Code<U>>) -> Type:
  raw_meaning_at(C,U,family,id_val(C,family,gid),d)

# [impl->req~clafer-compile-groups~1]
def meaning(-C: Data, -U: Data, +family: Family.Code<C>,
    gid: Id<C,family>,
    d: Graph.Code<id_vertices(C,family,gid),id_edges(C,family,gid),Vertex.Code<U>,Arrow.Code<U>>) -> Type:
  Witness.Evidence<Id<C,family>,id_vertices(C,family),id_edges(C,family),
    Vertex.Code<U>,Arrow.Code<U>,raw_meaning(C,U,family),gid,d>

def introduce_meaning(-C: Data, -U: Data, +family: Family.Code<C>,
    +gid: Id<C,family>,
    +d: Graph.Code<id_vertices(C,family,gid),id_edges(C,family,gid),Vertex.Code<U>,Arrow.Code<U>>,
    raw: raw_meaning(C,U,family,gid,d)) ->
    meaning(C,U,family,gid,d):
  Witness.introduce(Id<C,family>,id_vertices(C,family),id_edges(C,family),
    Vertex.Code<U>,Arrow.Code<U>,raw_meaning(C,U,family),gid,d,raw)

def meaning_respects(-C: Data, -U: Data, +family: Family.Code<C>) ->
    Diagram.Extensional(Id<C,family>,id_vertices(C,family),id_edges(C,family),
      Vertex.Code<U>,Arrow.Code<U>,meaning(C,U,family)):
  Witness.respects(Id<C,family>,id_vertices(C,family),id_edges(C,family),
    Vertex.Code<U>,Arrow.Code<U>,raw_meaning(C,U,family))

def interpretation(-C: Data, +family: Family.Code<C>, -U: Data) ->
    Semantics.Interpretation<Id<C,family>,id_vertices(C,family),id_edges(C,family),
      Vertex.Code<U>,Arrow.Code<U>>:
  Witness.interpretation(Id<C,family>,id_vertices(C,family),id_edges(C,family),
    Vertex.Code<U>,Arrow.Code<U>,Ambient.shape(U),Ambient.shape_valid(U),raw_meaning(C,U,family))
