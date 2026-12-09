import Base
import ./Shape.bend as Shape
import ./Vocabulary.bend as Meta
import ./Declarations.bend as Declarations
import ../vocabulary/Extension.bend as Extension
import ../vocabulary/Formula.bend as Formula
import ../../DPGraph/signature/Vocabulary.bend as Builtin
import ../../DPGraph/signature/Arity.bend as Arity
import ../../DPGraph/semantic/Function.bend as Fn
import ../../DPGraph/semantic/Graph.bend as Graph
import ./Observation.bend as Observation
import ./Basic.bend as Basic
import ./Metadata.bend as MetaData
import ./Bindings.bend as Bindings
import ../structure/Metadata.bend as Metadata
import ../structure/Name.bend as Name
import ../structure/Raw.bend as Raw
import ../structure/Supported.bend as Supported
import ../../DPGraph/semantic/Diagram.bend as Diagram
import ../../DPGraph/semantic/Fixture.bend as Logic

# SoSyM Figure 21c: the finite inventory belongs to this particular diagram.
# [impl->req~formalcd-metamodel-shape~1]
def nodes() -> List<&2,Shape.Node>:
  [Shape.Classifier{},Shape.Class{},Shape.Map{},Shape.Incl{},Shape.Predef{},Shape.Sing{},Shape.Dom{},Shape.StringClass{},Shape.PredefStr{},Shape.Formula{},Shape.Signature{}]

def edges() -> List<&2,Shape.Edge>:
  [Shape.PredefStrIn{},Shape.ClassIn{},Shape.MapIn{},Shape.PredefIn{},Shape.SingIn{},Shape.DomIn{},Shape.InclIn{},Shape.Name{},Shape.PredefName{},Shape.So{},Shape.Ta{},Shape.Args{},Shape.Pred{}]

def inventory() -> List<&2,Declarations.Declaration>:
  [Declarations.PredefStrIn{},Declarations.ClassIn{},Declarations.MapIn{},Declarations.PredefIn{},Declarations.SingIn{},Declarations.DomIn{},Declarations.InclIn{},Declarations.NameSet{},Declarations.PredefNameSet{},Declarations.SoSet{},Declarations.TaSet{},Declarations.PredSet{},Declarations.NameTotal{},Declarations.NameSingle{},Declarations.PredefNameTotal{},Declarations.PredefNameSingle{},Declarations.SoTotal{},Declarations.SoSingle{},Declarations.TaTotal{},Declarations.TaSingle{},Declarations.ArgsTotal{},Declarations.PredTotal{},Declarations.PredSingle{},Declarations.ClassifiersCover{},Declarations.ClassifiersDisjoint{},Declarations.PredefinedCover{},Declarations.PredefinedDisjoint{},Declarations.LiteralKey{},Declarations.Nd{},Declarations.Ad{}]

def contains(-A: Data, +x: A, xs: List<&2,A>) -> Type:
  match xs:
    case Nil{}: Empty
    case Con{y,ys}: Either<{x == y : A},contains(A,x,ys)>

# [proof->req~formalcd-metamodel-shape~1]
def nodes_complete(+x: Shape.Node) -> contains(Shape.Node,x,nodes()):
  match x:
    case Shape.Classifier{}: Inl{{==}}
    case Shape.Class{}: Inr{Inl{{==}}}
    case Shape.Map{}: Inr{Inr{Inl{{==}}}}
    case Shape.Incl{}: Inr{Inr{Inr{Inl{{==}}}}}
    case Shape.Predef{}: Inr{Inr{Inr{Inr{Inl{{==}}}}}}
    case Shape.Sing{}: Inr{Inr{Inr{Inr{Inr{Inl{{==}}}}}}}
    case Shape.Dom{}: Inr{Inr{Inr{Inr{Inr{Inr{Inl{{==}}}}}}}}
    case Shape.StringClass{}: Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inl{{==}}}}}}}}}
    case Shape.PredefStr{}: Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inl{{==}}}}}}}}}}
    case Shape.Formula{}: Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inl{{==}}}}}}}}}}}
    case Shape.Signature{}: Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inl{{==}}}}}}}}}}}}

# [proof->req~formalcd-metamodel-shape~1]
def edges_complete(+x: Shape.Edge) -> contains(Shape.Edge,x,edges()):
  match x:
    case Shape.PredefStrIn{}: Inl{{==}}
    case Shape.ClassIn{}: Inr{Inl{{==}}}
    case Shape.MapIn{}: Inr{Inr{Inl{{==}}}}
    case Shape.PredefIn{}: Inr{Inr{Inr{Inl{{==}}}}}
    case Shape.SingIn{}: Inr{Inr{Inr{Inr{Inl{{==}}}}}}
    case Shape.DomIn{}: Inr{Inr{Inr{Inr{Inr{Inl{{==}}}}}}}
    case Shape.InclIn{}: Inr{Inr{Inr{Inr{Inr{Inr{Inl{{==}}}}}}}}
    case Shape.Name{}: Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inl{{==}}}}}}}}}
    case Shape.PredefName{}: Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inl{{==}}}}}}}}}}
    case Shape.So{}: Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inl{{==}}}}}}}}}}}
    case Shape.Ta{}: Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inl{{==}}}}}}}}}}}}
    case Shape.Args{}: Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inl{{==}}}}}}}}}}}}}
    case Shape.Pred{}: Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inl{{==}}}}}}}}}}}}}}

# [proof->req~formalcd-metamodel-shape~1]
def inventory_complete(+x: Declarations.Declaration) -> contains(Declarations.Declaration,x,inventory()):
  match x:
    case Declarations.PredefStrIn{}: Inl{{==}}
    case Declarations.ClassIn{}: Inr{Inl{{==}}}
    case Declarations.MapIn{}: Inr{Inr{Inl{{==}}}}
    case Declarations.PredefIn{}: Inr{Inr{Inr{Inl{{==}}}}}
    case Declarations.SingIn{}: Inr{Inr{Inr{Inr{Inl{{==}}}}}}
    case Declarations.DomIn{}: Inr{Inr{Inr{Inr{Inr{Inl{{==}}}}}}}
    case Declarations.InclIn{}: Inr{Inr{Inr{Inr{Inr{Inr{Inl{{==}}}}}}}}
    case Declarations.NameSet{}: Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inl{{==}}}}}}}}}
    case Declarations.PredefNameSet{}: Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inl{{==}}}}}}}}}}
    case Declarations.SoSet{}: Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inl{{==}}}}}}}}}}}
    case Declarations.TaSet{}: Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inl{{==}}}}}}}}}}}}
    case Declarations.PredSet{}: Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inl{{==}}}}}}}}}}}}}
    case Declarations.NameTotal{}: Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inl{{==}}}}}}}}}}}}}}
    case Declarations.NameSingle{}: Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inl{{==}}}}}}}}}}}}}}}
    case Declarations.PredefNameTotal{}: Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inl{{==}}}}}}}}}}}}}}}}
    case Declarations.PredefNameSingle{}: Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inl{{==}}}}}}}}}}}}}}}}}
    case Declarations.SoTotal{}: Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inl{{==}}}}}}}}}}}}}}}}}}
    case Declarations.SoSingle{}: Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inl{{==}}}}}}}}}}}}}}}}}}}
    case Declarations.TaTotal{}: Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inl{{==}}}}}}}}}}}}}}}}}}}}
    case Declarations.TaSingle{}: Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inl{{==}}}}}}}}}}}}}}}}}}}}}
    case Declarations.ArgsTotal{}: Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inl{{==}}}}}}}}}}}}}}}}}}}}}}
    case Declarations.PredTotal{}: Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inl{{==}}}}}}}}}}}}}}}}}}}}}}}
    case Declarations.PredSingle{}: Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inl{{==}}}}}}}}}}}}}}}}}}}}}}}}
    case Declarations.ClassifiersCover{}: Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inl{{==}}}}}}}}}}}}}}}}}}}}}}}}}
    case Declarations.ClassifiersDisjoint{}: Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inl{{==}}}}}}}}}}}}}}}}}}}}}}}}}}
    case Declarations.PredefinedCover{}: Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inl{{==}}}}}}}}}}}}}}}}}}}}}}}}}}}
    case Declarations.PredefinedDisjoint{}: Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inl{{==}}}}}}}}}}}}}}}}}}}}}}}}}}}}
    case Declarations.LiteralKey{}: Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inl{{==}}}}}}}}}}}}}}}}}}}}}}}}}}}}}
    case Declarations.Nd{}: Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inl{{==}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}
    case Declarations.Ad{}: Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inl{{==}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}

# The actual supported diagram exposes exactly the original full bank.
def actual_raw() -> Raw.Raw<Meta.Symbol(),Extension.vertices(Meta.Discipline,Meta.extra_vertices),Extension.edges(Meta.Discipline,Meta.extra_edges),Shape.Node,Shape.Edge,Unit>:
  Supported.forget(Meta.Symbol(),Extension.vertices(Meta.Discipline,Meta.extra_vertices),Extension.edges(Meta.Discipline,Meta.extra_edges),Extension.shape(Meta.Discipline,Meta.extra_vertices,Meta.extra_edges,Meta.extra()),Extension.include(Meta.Discipline),Shape.Node,Shape.Edge,Unit,MetaData.registry(),Meta.code(),Basic.diagram())

def member(raw: Raw.Raw<Meta.Symbol(),Extension.vertices(Meta.Discipline,Meta.extra_vertices),Extension.edges(Meta.Discipline,Meta.extra_edges),Shape.Node,Shape.Edge,Unit>, f: Formula.Code<Meta.Symbol(),Extension.vertices(Meta.Discipline,Meta.extra_vertices),Extension.edges(Meta.Discipline,Meta.extra_edges),Shape.Node,Shape.Edge>) -> Type:
  match raw f:
    case Raw.Raw{Diagram.Object{shape,live,P,respects},metadata} Formula.Formula{p,b}: Diagram.Declared(Meta.Symbol(),Extension.vertices(Meta.Discipline,Meta.extra_vertices),Extension.edges(Meta.Discipline,Meta.extra_edges),Extension.shape(Meta.Discipline,Meta.extra_vertices,Meta.extra_edges,Meta.extra()),Shape.Node,Shape.Edge,shape,P,p,b)

def indexed_member(+f: Formula.Code<Meta.Symbol(),Extension.vertices(Meta.Discipline,Meta.extra_vertices),Extension.edges(Meta.Discipline,Meta.extra_edges),Shape.Node,Shape.Edge>, valid: Formula.Valid(Meta.Symbol(),Extension.vertices(Meta.Discipline,Meta.extra_vertices),Extension.edges(Meta.Discipline,Meta.extra_edges),Extension.shape(Meta.Discipline,Meta.extra_vertices,Meta.extra_edges,Meta.extra()),Shape.Node,Shape.Edge,Shape.shape(),f), entry: Declarations.Entry<f>) -> member(actual_raw(),f):
  match f:
    case Formula.Formula{p,b}: (valid,entry)

# [proof->req~formalcd-metamodel-shape~1]
def actual_member(+d: Declarations.Declaration) -> member(actual_raw(),Declarations.declaration(d)):
  indexed_member(Declarations.declaration(d),Declarations.valid(d),Declarations.indexed(d))

def reflected(+f: Formula.Code<Meta.Symbol(),Extension.vertices(Meta.Discipline,Meta.extra_vertices),Extension.edges(Meta.Discipline,Meta.extra_edges),Shape.Node,Shape.Edge>, mem: member(actual_raw(),f)) -> Declarations.Entry<f>:
  match f:
    case Formula.Formula{p,b}:
      match mem:
        case (valid,entry): entry

def returned_metadata(raw: Raw.Raw<Meta.Symbol(),Extension.vertices(Meta.Discipline,Meta.extra_vertices),Extension.edges(Meta.Discipline,Meta.extra_edges),Shape.Node,Shape.Edge,Unit>) -> Metadata.Code<Shape.Node,Shape.Edge,Unit>:
  match raw:
    case Raw.Raw{object,metadata}: metadata

def actual_metadata() -> Metadata.Code<Shape.Node,Shape.Edge,Unit>:
  returned_metadata(actual_raw())

# [proof->req~formalcd-metamodel-shape~1]
def metadata_live() -> Metadata.Live(Shape.Node,Shape.Edge,Unit,actual_metadata()):
  MetaData.live()

def vertex_value(-V: Data, -E: Data, +source: Graph.Shape<V,E>, +code: Graph.Code<V,E,Shape.Node,Shape.Edge>, +v: V,
                 valid: Graph.Valid(V,E,Shape.Node,Shape.Edge,source,Shape.shape(),code)) -> Shape.Node:
  match code:
    case Graph.Code{vc,ec}:
      match valid:
        case (vertices,edges): Fn.observe(V,Shape.Node,vc,v,vertices)

def edge_at_value(-V: Data, -E: Data, +source: Graph.Shape<V,E>, +code: Graph.Code<V,E,Shape.Node,Shape.Edge>, -e: E,
                  value: Graph.EdgeAt(V,E,Shape.Node,Shape.Edge,source,Shape.shape(),code,e)) -> Shape.Edge:
  match value:
    case (actual,evidence): actual

def edge_value(-V: Data, -E: Data, +source: Graph.Shape<V,E>, +code: Graph.Code<V,E,Shape.Node,Shape.Edge>, +e: E,
               valid: Graph.Valid(V,E,Shape.Node,Shape.Edge,source,Shape.shape(),code)) -> Shape.Edge:
  match valid:
    case (vertices,edges): edge_at_value(V,E,source,code,e,edges(e))

def nd_vertex(+x: Shape.NameNode) -> Shape.Node:
  vertex_value(Shape.NameNode,Shape.NameEdge,Shape.name_shape(),Formula.binding(Meta.Symbol(),Extension.vertices(Meta.Discipline,Meta.extra_vertices),Extension.edges(Meta.Discipline,Meta.extra_edges),Shape.Node,Shape.Edge,Meta.nd()),x,Meta.nd_valid())

# [proof->req~formalcd-metamodel-shape~1]
def nd_vertex_action(+x: Shape.NameNode) -> {nd_vertex(x) == Shape.name_vertex(x) : Shape.Node}:
  {==}

def nd_edge(+x: Shape.NameEdge) -> Shape.Edge:
  edge_value(Shape.NameNode,Shape.NameEdge,Shape.name_shape(),Formula.binding(Meta.Symbol(),Extension.vertices(Meta.Discipline,Meta.extra_vertices),Extension.edges(Meta.Discipline,Meta.extra_edges),Shape.Node,Shape.Edge,Meta.nd()),x,Meta.nd_valid())

# [proof->req~formalcd-metamodel-shape~1]
def nd_edge_action(+x: Shape.NameEdge) -> {nd_edge(x) == Shape.name_edge(x) : Shape.Edge}:
  {==}

def ad_vertex(+x: Shape.ArityNode) -> Shape.Node:
  vertex_value(Shape.ArityNode,Shape.ArityEdge,Shape.arity_shape(),Formula.binding(Meta.Symbol(),Extension.vertices(Meta.Discipline,Meta.extra_vertices),Extension.edges(Meta.Discipline,Meta.extra_edges),Shape.Node,Shape.Edge,Meta.ad()),x,Meta.ad_valid())

# [proof->req~formalcd-metamodel-shape~1]
def ad_vertex_action(+x: Shape.ArityNode) -> {ad_vertex(x) == Shape.arity_vertex(x) : Shape.Node}:
  {==}

def ad_edge(+x: Shape.ArityEdge) -> Shape.Edge:
  edge_value(Shape.ArityNode,Shape.ArityEdge,Shape.arity_shape(),Formula.binding(Meta.Symbol(),Extension.vertices(Meta.Discipline,Meta.extra_vertices),Extension.edges(Meta.Discipline,Meta.extra_edges),Shape.Node,Shape.Edge,Meta.ad()),x,Meta.ad_valid())

# [proof->req~formalcd-metamodel-shape~1]
def ad_edge_action(+x: Shape.ArityEdge) -> {ad_edge(x) == Shape.arity_edge(x) : Shape.Edge}:
  {==}

def symbol_total(p: Meta.Symbol()) -> Nat:
  match p:
    case Inl{q}:
      match q:
        case Builtin.Inverse{}: 0n
        case Builtin.Commutation{}: 0n
        case Builtin.KeyFamily{n}: 0n
        case Builtin.Cover{n}: 0n
        case Builtin.Disjoint{n}: 0n
        case Builtin.SetValued{}: 0n
        case Builtin.Total{}: 1n
        case Builtin.SingleValued{}: 0n
        case Builtin.Inclusion{}: 0n
        case Builtin.TargetMultiplicity{range}: 0n
        case Builtin.SourceMultiplicity{range}: 0n
    case Inr{q}: 0n

def is_total(f: Formula.Code<Meta.Symbol(),Extension.vertices(Meta.Discipline,Meta.extra_vertices),Extension.edges(Meta.Discipline,Meta.extra_edges),Shape.Node,Shape.Edge>) -> Nat:
  symbol_total(Formula.symbol(Meta.Symbol(),Extension.vertices(Meta.Discipline,Meta.extra_vertices),Extension.edges(Meta.Discipline,Meta.extra_edges),Shape.Node,Shape.Edge,f))

# [proof->req~formalcd-metamodel-shape~1]
def name_distinct(h: {Shape.Name{} == Shape.PredefName{} : Shape.Edge}) -> Empty:
  Logic.false_true(Equal.cong(Shape.Edge,Bool,x => Nat.is_eq(Observation.edge_index(x),9n),Shape.Name{},Shape.PredefName{},h))

def actual_map_name(+e: Shape.Edge) -> Name.Name:
  Metadata.observe_map(Shape.Node,Shape.Edge,Unit,actual_metadata(),metadata_live(),e)

# [proof->req~formalcd-metamodel-shape~1]
def same_name() -> Name.Same(actual_map_name(Shape.Name{}),actual_map_name(Shape.PredefName{})):
  {==}

def args_bag() -> Metadata.ModeAt(Shape.Node,Shape.Edge,Unit,actual_metadata(),Shape.Args{},Metadata.Bag{}):
  {==}

def sing_annotation() -> Metadata.PredefinedAt(Shape.Node,Shape.Edge,Unit,actual_metadata(),Shape.Sing{},Unit{}):
  {==}

def main() -> List<&2,Nat>:
  [List.length(&2,Shape.Node,nodes()),List.length(&2,Shape.Edge,edges()),List.length(&2,Declarations.Declaration,inventory()),
   is_total(Declarations.declaration(Declarations.ArgsTotal{})),Observation.edge_index(ad_edge(Shape.AArgs{})),
   Observation.node_index(nd_vertex(Shape.NClassifier{})),Observation.edge_index(nd_edge(Shape.NPredefName{})),
   Observation.node_index(ad_vertex(Shape.AFormula{})),Observation.node_index(ad_vertex(Shape.ASignature{})),
   Observation.edge_index(Shape.Name{}),Observation.edge_index(Shape.PredefName{})]
