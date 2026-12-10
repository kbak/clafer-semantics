import Base
import ../syntax/Context.bend as Context
import ../syntax/Lists.bend as Lists
import ../../FormalCD/structure/Name.bend as Name
import ../../DPGraph/semantic/Function.bend as Fn
import ../../DPGraph/semantic/Graph.bend as Graph
import ../../DPGraph/signature/Index.bend as Index

# Copyable finite dependent tables over list positions, avoiding affine proof
# duplication across support vertices, map references and boundary occurrences.
type PairD<-A: Data, -B: Data> is Data:
  PairD{+fst: A, +snd: B}

def AllD(-A: Data, -P: A -> Data, xs: List<&2,A>) -> Data:
  match xs:
    case []: Unit
    case x <> rest: PairD<P(x),AllD(A,P,rest)>

def pair_fst(-A: Data, -B: Data, p: PairD<A,B>) -> A:
  match p:
    case PairD{a,b}: a

def pair_snd(-A: Data, -B: Data, p: PairD<A,B>) -> B:
  match p:
    case PairD{a,b}: b

def all_d_at(-A: Data, +xs: List<&2,A>, -P: A -> Data, +i: Lists.At(A,xs), +all: AllD(A,P,xs)) -> P(Lists.get(A,xs,i)):
  match xs:
    case []: Index.absurd(P(Lists.get(A,[],i)),i)
    case x <> rest:
      match i:
        case Index.ZeroIndex{}: pair_fst(P(x),AllD(A,P,rest),all)
        case Index.NextIndex{j}: all_d_at(A,rest,P,j,pair_snd(P(x),AllD(A,P,rest),all))

# SoSyM §6.2.2/Figure 22 and D.2–D.3.2: finite occurrence graph of resolved
# class and map references, keeping repeated IDs, isolated vertices and
# zero-arrow supports distinct from display names and semantic interpretations.
type MapKind is Data:
  HeadKind{}
  ParentKind{}
  DereferenceKind{}
  TargetKind{}
  InclusionKind{}

type MapRef<-n: Nat> is Data:
  MapRef{
    +owner: Context.DeclId,
    +kind: MapKind,
    +source: Index.At(n),
    +target: Index.At(n),
    +name: Name.Name
  }

def ref_owner(-n: Nat, r: MapRef<n>) -> Context.DeclId:
  match r:
    case MapRef{owner,kind,source,target,name}: owner

def ref_kind(-n: Nat, r: MapRef<n>) -> MapKind:
  match r:
    case MapRef{owner,kind,source,target,name}: kind

def ref_source(-n: Nat, r: MapRef<n>) -> Index.At(n):
  match r:
    case MapRef{owner,kind,source,target,name}: source

def ref_target(-n: Nat, r: MapRef<n>) -> Index.At(n):
  match r:
    case MapRef{owner,kind,source,target,name}: target

def ref_name(-n: Nat, r: MapRef<n>) -> Name.Name:
  match r:
    case MapRef{owner,kind,source,target,name}: name

# [impl->req~clafer-integer-extraction~1]
type ClassNode is Data:
  ClassNode{+id: Context.DeclId, +integer: Bool}

def node_id(node: ClassNode) -> Context.DeclId:
  match node:
    case ClassNode{id,integer}: id

def node_integer(node: ClassNode) -> Bool:
  match node:
    case ClassNode{id,integer}: integer

# [impl->req~clafer-core-support~1]
type Support is Data:
  Support{
    +classes: List<&2,ClassNode>,
    +maps: List<&2,MapRef<List.length(&2,ClassNode,classes)>>,
    +context: Index.At(List.length(&2,ClassNode,classes))
  }

def classes(s: Support) -> List<&2,ClassNode>:
  match s:
    case Support{cs,ms,ctx}: cs

def class_count(s: Support) -> Nat:
  List.length(&2,ClassNode,classes(s))

def maps(+s: Support) -> List<&2,MapRef<class_count(s)>>:
  match s:
    case Support{cs,ms,ctx}: ms

def map_count(+s: Support) -> Nat:
  List.length(&2,MapRef<class_count(s)>,maps(s))

def Vertex(s: Support) -> Data:
  Index.At(class_count(s))

def Edge(+s: Support) -> Data:
  Index.At(map_count(s))

def context(+s: Support) -> Vertex(s):
  match s:
    case Support{cs,ms,ctx}: ctx

def node_at(+s: Support, v: Vertex(s)) -> ClassNode:
  Lists.get(ClassNode,classes(s),v)

def class_id(+s: Support, v: Vertex(s)) -> Context.DeclId:
  node_id(node_at(s,v))

def is_integer(+s: Support, v: Vertex(s)) -> Bool:
  node_integer(node_at(s,v))

def map_ref(+s: Support, e: Edge(s)) -> MapRef<class_count(s)>:
  Lists.get(MapRef<class_count(s)>,maps(s),e)

def map_owner(+s: Support, e: Edge(s)) -> Context.DeclId:
  ref_owner(class_count(s),map_ref(s,e))

def map_kind(+s: Support, e: Edge(s)) -> MapKind:
  ref_kind(class_count(s),map_ref(s,e))

def map_source(+s: Support, e: Edge(s)) -> Vertex(s):
  ref_source(class_count(s),map_ref(s,e))

def map_target(+s: Support, e: Edge(s)) -> Vertex(s):
  ref_target(class_count(s),map_ref(s,e))

def map_name(+s: Support, e: Edge(s)) -> Name.Name:
  ref_name(class_count(s),map_ref(s,e))

def shape(+s: Support) -> Graph.Shape<Vertex(s),Edge(s)>:
  Graph.Shape{Fn.Code{e => map_source(s,e)},Fn.Code{e => map_target(s,e)}}

# [proof->req~clafer-core-support~1]
def shape_valid(+s: Support) -> Graph.ShapeValid(Vertex(s),Edge(s),shape(s)):
  (e => (map_source(s,e),{==}),e => (map_target(s,e),{==}))

type Arrow<+s: Support, -x: Vertex(s), -y: Vertex(s)> is Data:
  Arrow{
    +edge: Edge(s),
    +source_eq: {map_source(s,edge) == x : Vertex(s)},
    +target_eq: {map_target(s,edge) == y : Vertex(s)}
  }

def arrow(+s: Support, +e: Edge(s)) -> Arrow<s,map_source(s,e),map_target(s,e)>:
  Arrow{e,{==},{==}}

def arrow_edge(+s: Support, -x: Vertex(s), -y: Vertex(s), a: Arrow<s,x,y>) -> Edge(s):
  match a:
    case Arrow{edge,src,dst}: edge

# [proof->req~clafer-core-support~1]
def incidence(+s: Support, -x: Vertex(s), -y: Vertex(s), +a: Arrow<s,x,y>) ->
    PairD<{map_source(s,arrow_edge(s,x,y,a)) == x : Vertex(s)},{map_target(s,arrow_edge(s,x,y,a)) == y : Vertex(s)}>:
  match a:
    case Arrow{edge,src,dst}: PairD{src,dst}
