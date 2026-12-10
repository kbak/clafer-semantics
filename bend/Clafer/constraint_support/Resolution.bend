import Base
import ./Support.bend as Support
import ../syntax/Context.bend as Context
import ../syntax/Data.bend as Syntax
import ../syntax/Traversal.bend as Traversal
import ../validity/Occurrence.bend as Occurrence
import ../../DPGraph/semantic/Fixture.bend as Logic
import ../../DPGraph/signature/Index.bend as Index

# Copyable resolved-declaration witnesses and endpoint checks against the AST.
type KnownAt<+ast: Traversal.AST, -value: Context.DeclId> is Data:
  KnownAt{+at: Occurrence.At(ast), +id_eq: {Occurrence.id(ast,at) == value : Context.DeclId}}

def known_at(+ast: Traversal.AST, -value: Context.DeclId, k: KnownAt<ast,value>) -> Occurrence.At(ast):
  match k:
    case KnownAt{at,id_eq}: at

def known_id_eq(+ast: Traversal.AST, -value: Context.DeclId, +k: KnownAt<ast,value>) ->
    {Occurrence.id(ast,known_at(ast,value,k)) == value : Context.DeclId}:
  match k:
    case KnownAt{at,id_eq}: id_eq

def to_occurrence_known(+ast: Traversal.AST, -value: Context.DeclId, k: KnownAt<ast,value>) -> Occurrence.Known(ast,value):
  match k:
    case KnownAt{at,id_eq}: (at,id_eq)

def of_occurrence_known(+ast: Traversal.AST, -value: Context.DeclId, k: Occurrence.Known(ast,value)) -> KnownAt<ast,value>:
  match k:
    case (at,id_eq): KnownAt{at,id_eq}

# Map roles are checked against actual resolved declarations; target maps span
# parent to reference target, and inclusions follow actual super edges.
def KindEndpoints(+ast: Traversal.AST, +s: Support.Support, +i: Occurrence.At(ast), +r: Support.MapRef<Support.class_count(s)>) -> Data:
  match r:
    case Support.MapRef{owner,kind,src,dst,name}:
      match kind:
        case Support.HeadKind{}:
          Support.PairD<
            {Occurrence.parent(ast,i) == Some{Support.class_id(s,src)} : Maybe<&2,Context.DeclId>},
            {Occurrence.id(ast,i) == Support.class_id(s,dst) : Context.DeclId}>
        case Support.ParentKind{}:
          Support.PairD<
            {Occurrence.id(ast,i) == Support.class_id(s,src) : Context.DeclId},
            {Occurrence.parent(ast,i) == Some{Support.class_id(s,dst)} : Maybe<&2,Context.DeclId>}>
        case Support.DereferenceKind{}:
          Support.PairD<
            {Occurrence.id(ast,i) == Support.class_id(s,src) : Context.DeclId},
            {Syntax.target(Syntax.reference(Occurrence.declaration(ast,i))) == Some{Support.class_id(s,dst)} : Maybe<&2,Context.DeclId>}>
        case Support.TargetKind{}:
          Support.PairD<
            {Occurrence.parent(ast,i) == Some{Support.class_id(s,src)} : Maybe<&2,Context.DeclId>},
            {Syntax.target(Syntax.reference(Occurrence.declaration(ast,i))) == Some{Support.class_id(s,dst)} : Maybe<&2,Context.DeclId>}>
        case Support.InclusionKind{}:
          Support.PairD<
            {Occurrence.id(ast,i) == Support.class_id(s,src) : Context.DeclId},
            {Syntax.super(Occurrence.declaration(ast,i)) == Some{Support.class_id(s,dst)} : Maybe<&2,Context.DeclId>}>

type MapRefResolved<+ast: Traversal.AST, +s: Support.Support, +r: Support.MapRef<Support.class_count(s)>> is Data:
  MapRefResolved{
    +at: Occurrence.At(ast),
    +owner_eq: {Occurrence.id(ast,at) == Support.ref_owner(Support.class_count(s),r) : Context.DeclId},
    +endpoints: KindEndpoints(ast,s,at,r)
  }

def MapResolved(+ast: Traversal.AST, +s: Support.Support, +e: Support.Edge(s)) -> Data:
  MapRefResolved<ast,s,Support.map_ref(s,e)>

type IntOrigin<+ast: Traversal.AST, -value: Context.DeclId> is Data:
  IntOrigin{
    +at: Occurrence.At(ast),
    +id_eq: {Occurrence.id(ast,at) == value : Context.DeclId},
    +origin_eq: {Syntax.origin(Occurrence.declaration(ast,at)) == Syntax.Primitive{Syntax.IntDomain{}} : Syntax.Origin}
  }

def NodeIntegerResolved(+ast: Traversal.AST, node: Support.ClassNode) -> Data:
  match node:
    case Support.ClassNode{id,flag}:
      match flag:
        case False{}: Unit
        case True{}: IntOrigin<ast,id>

# [impl->req~clafer-core-support~1]
type Resolved<+ast: Traversal.AST, +s: Support.Support> is Data:
  Resolved{
    +classes: Support.AllD(Support.ClassNode,n => KnownAt<ast,Support.node_id(n)>,Support.classes(s)),
    +maps: Support.AllD(Support.MapRef<Support.class_count(s)>,r => MapRefResolved<ast,s,r>,Support.maps(s)),
    +integers: Support.AllD(Support.ClassNode,n => NodeIntegerResolved(ast,n),Support.classes(s))
  }

def class_known(+ast: Traversal.AST, +s: Support.Support, +v: Support.Vertex(s), +res: Resolved<ast,s>) ->
    KnownAt<ast,Support.class_id(s,v)>:
  match res:
    case Resolved{cs,ms,ints}:
      Support.all_d_at(Support.ClassNode,Support.classes(s),n => KnownAt<ast,Support.node_id(n)>,v,cs)

def map_resolved(+ast: Traversal.AST, +s: Support.Support, +e: Support.Edge(s), +res: Resolved<ast,s>) ->
    MapResolved(ast,s,e):
  match res:
    case Resolved{cs,ms,ints}:
      Support.all_d_at(Support.MapRef<Support.class_count(s)>,Support.maps(s),r => MapRefResolved<ast,s,r>,e,ms)

def ref_owner_known(+ast: Traversal.AST, +s: Support.Support,
    +r: Support.MapRef<Support.class_count(s)>, +mr: MapRefResolved<ast,s,r>) ->
    KnownAt<ast,Support.ref_owner(Support.class_count(s),r)>:
  match mr:
    case MapRefResolved{at,owner_eq,endpoints}:
      KnownAt{at,owner_eq}

def map_owner_known(+ast: Traversal.AST, +s: Support.Support, +e: Support.Edge(s), +res: Resolved<ast,s>) ->
    KnownAt<ast,Support.map_owner(s,e)>:
  ref_owner_known(ast,s,Support.map_ref(s,e),map_resolved(ast,s,e,res))

def extract_int_node(+ast: Traversal.AST, +node: Support.ClassNode,
    +cert: NodeIntegerResolved(ast,node),
    +is_int: {Support.node_integer(node) == True{} : Bool}) ->
    IntOrigin<ast,Support.node_id(node)>:
  match node:
    case Support.ClassNode{id,flag}:
      match flag:
        case True{}: cert
        case False{}:
          Index.absurd(IntOrigin<ast,id>,Logic.false_true(is_int))

def integer_resolved(+ast: Traversal.AST, +s: Support.Support, +v: Support.Vertex(s), +res: Resolved<ast,s>,
    +is_int: {Support.is_integer(s,v) == True{} : Bool}) ->
    IntOrigin<ast,Support.class_id(s,v)>:
  match res:
    case Resolved{cs,ms,ints}:
      extract_int_node(ast,Support.node_at(s,v),
        Support.all_d_at(Support.ClassNode,Support.classes(s),n => NodeIntegerResolved(ast,n),v,ints),is_int)
