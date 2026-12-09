import Base
import ../vc/Graph.bend as Shape
import ../vc/Shape.bend as VC
import ../vc/Vocabulary.bend as Meta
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

# The finite inventory belongs to this particular Figure 21b diagram.

def nodes() -> List<&2,VC.Node>:
  [VC.Comp{},VC.ECU{},VC.Display{},VC.Int{}]

def edges() -> List<&2,Shape.Edge>:
  [Shape.I1{},Shape.I2{},Shape.Server{},Shape.Display{},Shape.Version{}]

def inventory() -> List<&2,Declarations.Declaration>:
  [Declarations.Disjoint{},Declarations.Cover{},Declarations.Inverse{},Declarations.I1{},Declarations.I2{},Declarations.DisplayMult{},Declarations.VersionMult{},Declarations.ServerMult{},Declarations.VCDeclaration{},Declarations.VersionSet{},Declarations.ServerSet{},Declarations.DisplaySet{}]

def contains(-A: Data, +x: A, xs: List<&2,A>) -> Type:
  match xs:
    case Nil{}: Empty
    case Con{y,ys}: Either<{x == y : A},contains(A,x,ys)>

# [proof->req~formalcd-figure21-example~1]
def nodes_complete(+x: VC.Node) -> contains(VC.Node,x,nodes()):
  match x:
    case VC.Comp{}: Inl{{==}}
    case VC.ECU{}: Inr{Inl{{==}}}
    case VC.Display{}: Inr{Inr{Inl{{==}}}}
    case VC.Int{}: Inr{Inr{Inr{Inl{{==}}}}}

# [proof->req~formalcd-figure21-example~1]
def edges_complete(+x: Shape.Edge) -> contains(Shape.Edge,x,edges()):
  match x:
    case Shape.I1{}: Inl{{==}}
    case Shape.I2{}: Inr{Inl{{==}}}
    case Shape.Server{}: Inr{Inr{Inl{{==}}}}
    case Shape.Display{}: Inr{Inr{Inr{Inl{{==}}}}}
    case Shape.Version{}: Inr{Inr{Inr{Inr{Inl{{==}}}}}}

# [proof->req~formalcd-figure21-example~1]
def inventory_complete(+x: Declarations.Declaration) -> contains(Declarations.Declaration,x,inventory()):
  match x:
    case Declarations.Disjoint{}: Inl{{==}}
    case Declarations.Cover{}: Inr{Inl{{==}}}
    case Declarations.Inverse{}: Inr{Inr{Inl{{==}}}}
    case Declarations.I1{}: Inr{Inr{Inr{Inl{{==}}}}}
    case Declarations.I2{}: Inr{Inr{Inr{Inr{Inl{{==}}}}}}
    case Declarations.DisplayMult{}: Inr{Inr{Inr{Inr{Inr{Inl{{==}}}}}}}
    case Declarations.VersionMult{}: Inr{Inr{Inr{Inr{Inr{Inr{Inl{{==}}}}}}}}
    case Declarations.ServerMult{}: Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inl{{==}}}}}}}}}
    case Declarations.VCDeclaration{}: Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inl{{==}}}}}}}}}}
    case Declarations.VersionSet{}: Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inl{{==}}}}}}}}}}}
    case Declarations.ServerSet{}: Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inl{{==}}}}}}}}}}}}
    case Declarations.DisplaySet{}: Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inl{{==}}}}}}}}}}}}}

def actual_raw() -> Raw.Raw<Meta.Symbol(),Extension.vertices(Meta.Extra,Meta.vertices),Extension.edges(Meta.Extra,Meta.edges),VC.Node,Shape.Edge,Unit>:
  Supported.forget(Meta.Symbol(),Extension.vertices(Meta.Extra,Meta.vertices),Extension.edges(Meta.Extra,Meta.edges),Extension.shape(Meta.Extra,Meta.vertices,Meta.edges,Meta.extra()),Extension.include(Meta.Extra),VC.Node,Shape.Edge,Unit,MetaData.registry(),Meta.code(),Basic.diagram())

def member(raw: Raw.Raw<Meta.Symbol(),Extension.vertices(Meta.Extra,Meta.vertices),Extension.edges(Meta.Extra,Meta.edges),VC.Node,Shape.Edge,Unit>, f: Formula.Code<Meta.Symbol(),Extension.vertices(Meta.Extra,Meta.vertices),Extension.edges(Meta.Extra,Meta.edges),VC.Node,Shape.Edge>) -> Type:
  match raw f:
    case Raw.Raw{Diagram.Object{shape,live,P,respects},metadata} Formula.Formula{p,b}: Diagram.Declared(Meta.Symbol(),Extension.vertices(Meta.Extra,Meta.vertices),Extension.edges(Meta.Extra,Meta.edges),Extension.shape(Meta.Extra,Meta.vertices,Meta.edges,Meta.extra()),VC.Node,Shape.Edge,shape,P,p,b)

def indexed_member(+f: Formula.Code<Meta.Symbol(),Extension.vertices(Meta.Extra,Meta.vertices),Extension.edges(Meta.Extra,Meta.edges),VC.Node,Shape.Edge>, valid: Formula.Valid(Meta.Symbol(),Extension.vertices(Meta.Extra,Meta.vertices),Extension.edges(Meta.Extra,Meta.edges),Extension.shape(Meta.Extra,Meta.vertices,Meta.edges,Meta.extra()),VC.Node,Shape.Edge,Shape.shape(),f), entry: Declarations.Entry<f>) -> member(actual_raw(),f):
  match f:
    case Formula.Formula{p,b}: (valid,entry)

# [proof->req~formalcd-figure21-example~1]
def actual_member(+d: Declarations.Declaration) -> member(actual_raw(),Declarations.declaration(d)):
  indexed_member(Declarations.declaration(d),Declarations.valid(d),Declarations.indexed(d))

def reflected(+f: Formula.Code<Meta.Symbol(),Extension.vertices(Meta.Extra,Meta.vertices),Extension.edges(Meta.Extra,Meta.edges),VC.Node,Shape.Edge>, mem: member(actual_raw(),f)) -> Declarations.Entry<f>:
  match f:
    case Formula.Formula{p,b}:
      match mem:
        case (valid,entry): entry

def returned_metadata(raw: Raw.Raw<Meta.Symbol(),Extension.vertices(Meta.Extra,Meta.vertices),Extension.edges(Meta.Extra,Meta.edges),VC.Node,Shape.Edge,Unit>) -> Metadata.Code<VC.Node,Shape.Edge,Unit>:
  match raw:
    case Raw.Raw{object,metadata}: metadata

def actual_metadata() -> Metadata.Code<VC.Node,Shape.Edge,Unit>:
  returned_metadata(actual_raw())

# [proof->req~formalcd-figure21-example~1]
def metadata_live() -> Metadata.Live(VC.Node,Shape.Edge,Unit,actual_metadata()):
  MetaData.live()

def vertex_value(-V: Data, -E: Data, +source: Graph.Shape<V,E>, +code: Graph.Code<V,E,VC.Node,Shape.Edge>, +v: V,
                 valid: Graph.Valid(V,E,VC.Node,Shape.Edge,source,Shape.shape(),code)) -> VC.Node:
  match code:
    case Graph.Code{vc,ec}:
      match valid:
        case (vertices,edges): Fn.observe(V,VC.Node,vc,v,vertices)

def edge_at_value(-V: Data, -E: Data, +source: Graph.Shape<V,E>, +code: Graph.Code<V,E,VC.Node,Shape.Edge>, -e: E,
                  value: Graph.EdgeAt(V,E,VC.Node,Shape.Edge,source,Shape.shape(),code,e)) -> Shape.Edge:
  match value:
    case (actual,evidence): actual

def edge_value(-V: Data, -E: Data, +source: Graph.Shape<V,E>, +code: Graph.Code<V,E,VC.Node,Shape.Edge>, +e: E,
               valid: Graph.Valid(V,E,VC.Node,Shape.Edge,source,Shape.shape(),code)) -> Shape.Edge:
  match valid:
    case (vertices,edges): edge_at_value(V,E,source,code,e,edges(e))

def vc_vertex(+x: VC.Node) -> VC.Node:
  vertex_value(VC.Node,VC.Edge,VC.shape(),Formula.binding(Meta.Symbol(),Extension.vertices(Meta.Extra,Meta.vertices),Extension.edges(Meta.Extra,Meta.edges),VC.Node,Shape.Edge,Meta.formula()),x,Meta.formula_valid())

# [proof->req~formalcd-figure21-example~1]
def vc_vertex_action(+x: VC.Node) -> {vc_vertex(x) == x : VC.Node}:
  {==}

def vc_edge(+x: VC.Edge) -> Shape.Edge:
  edge_value(VC.Node,VC.Edge,VC.shape(),Formula.binding(Meta.Symbol(),Extension.vertices(Meta.Extra,Meta.vertices),Extension.edges(Meta.Extra,Meta.edges),VC.Node,Shape.Edge,Meta.formula()),x,Meta.formula_valid())

# [proof->req~formalcd-figure21-example~1]
def vc_edge_action(+x: VC.Edge) -> {vc_edge(x) == Shape.binding_edge(x) : Shape.Edge}:
  {==}

# [proof->req~formalcd-figure21-example~1]
def inclusions_distinct(h: {Shape.I1{} == Shape.I2{} : Shape.Edge}) -> Empty:
  Logic.false_true(Equal.cong(Shape.Edge,Bool,x => Nat.is_eq(Observation.edge_index(x),1n),Shape.I1{},Shape.I2{},h))

def actual_map_name(+e: Shape.Edge) -> Name.Name:
  Metadata.observe_map(VC.Node,Shape.Edge,Unit,actual_metadata(),metadata_live(),e)

# [proof->req~formalcd-figure21-example~1]
def same_name() -> Name.Same(actual_map_name(Shape.I1{}),actual_map_name(Shape.I2{})):
  {==}

def int_annotation() -> Metadata.PredefinedAt(VC.Node,Shape.Edge,Unit,actual_metadata(),VC.Int{},Unit{}):
  {==}

def lower(r: Builtin.Range) -> Nat:
  match r:
    case Builtin.Range{lower,upper}: lower

def bound_lower(p: Meta.Symbol()) -> Nat:
  match p:
    case Inl{q}:
      match q:
        case Builtin.Inverse{}: 0n
        case Builtin.Commutation{}: 0n
        case Builtin.KeyFamily{n}: 0n
        case Builtin.Cover{n}: 0n
        case Builtin.Disjoint{n}: 0n
        case Builtin.SetValued{}: 0n
        case Builtin.Total{}: 0n
        case Builtin.SingleValued{}: 0n
        case Builtin.Inclusion{}: 0n
        case Builtin.TargetMultiplicity{range}: lower(range)
        case Builtin.SourceMultiplicity{range}: 0n
    case Inr{q}: 0n

def server_lower() -> Nat:
  bound_lower(Formula.symbol(Meta.Symbol(),Extension.vertices(Meta.Extra,Meta.vertices),Extension.edges(Meta.Extra,Meta.edges),VC.Node,Shape.Edge,Declarations.declaration(Declarations.ServerMult{})))

def main() -> List<&2,Nat>:
  [List.length(&2,VC.Node,nodes()),List.length(&2,Shape.Edge,edges()),List.length(&2,Declarations.Declaration,inventory()),
   server_lower(),Observation.edge_index(vc_edge(VC.Version{})),Observation.node_index(vc_vertex(VC.Int{})),
   Observation.edge_index(Shape.I1{}),Observation.edge_index(Shape.I2{})]
