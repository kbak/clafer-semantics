import Base
import ../../DPGraph/semantic/Diagram.bend as Diagram
import ../../DPGraph/semantic/Fixture.bend as Logic
import ../../DPGraph/semantic/Function.bend as Fn
import ../../DPGraph/semantic/Graph.bend as Graph
import ../../DPGraph/signature/Arity.bend as Arity
import ../../DPGraph/signature/Index.bend as Index
import ../../DPGraph/signature/Vocabulary.bend as Builtin
import ../structure/Arrow.bend as Arrow
import ../structure/Metadata.bend as Metadata
import ../structure/Name.bend as Name
import ../structure/Raw.bend as Raw
import ../structure/Supported.bend as Supported
import ../vc/Graph.bend as Shape
import ../vc/Shape.bend as VC
import ../vc/Vocabulary.bend as Meta
import ../vocabulary/Extension.bend as Extension
import ../vocabulary/Formula.bend as Formula
import ../vocabulary/FormulaEquality.bend as FormulaEquality
import ./Basic.bend as Basic
import ./Bindings.bend as Bindings
import ./Candidate.bend as Candidate
import ./Declarations.bend as Declarations
import ./Fixture.bend as Fixture
import ./Metadata.bend as MetaData
import ./Observation.bend as Observation

law candidate_server_bound:
  ({Fixture.server_lower() == 0n : Nat})

law metadata_naming:
  (Metadata.Naming<VC.Node,Shape.Edge,Unit,MetaData.registry(),MetaData.code()>)

law metadata_live:
  (Metadata.Live(VC.Node,Shape.Edge,Unit,MetaData.code()))

law bindings_inclusions_valid:
  (Graph.Valid(Arity.Fan<Index.At(2n)>,Index.At(2n),VC.Node,Shape.Edge,Arity.fan_in(2n),Shape.shape(),Bindings.inclusions()))

law bindings_opposite_valid:
  (Graph.Valid(Arity.Opposite,Bool,VC.Node,Shape.Edge,Arity.opposite(),Shape.shape(),Bindings.opposite()))

law declarations_valid:
  for +d: Declarations.Declaration
  (Formula.Valid(Meta.Symbol(),Extension.vertices(Meta.Extra,Meta.vertices),Extension.edges(Meta.Extra,Meta.edges),Extension.shape(Meta.Extra,Meta.vertices,Meta.edges,Meta.extra()),VC.Node,Shape.Edge,Shape.shape(),Declarations.declaration(d)))

law declarations_indexed:
  for +d: Declarations.Declaration
  (Declarations.Entry<Declarations.declaration(d)>)

law declarations_respects:
  for +p: Meta.Symbol()
  for +b: Graph.Code<Extension.vertices(Meta.Extra,Meta.vertices)(p),Extension.edges(Meta.Extra,Meta.edges)(p),VC.Node,Shape.Edge>
  for +c: Graph.Code<Extension.vertices(Meta.Extra,Meta.vertices)(p),Extension.edges(Meta.Extra,Meta.edges)(p),VC.Node,Shape.Edge>
  for same: Graph.Same(Extension.vertices(Meta.Extra,Meta.vertices)(p),Extension.edges(Meta.Extra,Meta.edges)(p),VC.Node,Shape.Edge,b,c)
  for mem: Declarations.declarations(p,b)
  (Declarations.declarations(p,c))

law basic_well_formed:
  (Raw.WellFormed(Meta.Symbol(),Extension.vertices(Meta.Extra,Meta.vertices),Extension.edges(Meta.Extra,Meta.edges),Extension.shape(Meta.Extra,Meta.vertices,Meta.edges,Meta.extra()),Extension.include(Meta.Extra),VC.Node,Shape.Edge,Unit,MetaData.registry(),Meta.code(),Basic.raw()))

law basic_diagram:
  (Supported.CD<Meta.Symbol(),Extension.vertices(Meta.Extra,Meta.vertices),Extension.edges(Meta.Extra,Meta.edges),Extension.shape(Meta.Extra,Meta.vertices,Meta.edges,Meta.extra()),Extension.include(Meta.Extra),VC.Node,Shape.Edge,Unit,MetaData.registry(),Meta.code()>)

law observation_respects:
  for +f: Formula.Code<Meta.Symbol(),Extension.vertices(Meta.Extra,Meta.vertices),Extension.edges(Meta.Extra,Meta.edges),VC.Node,Shape.Edge>
  for +g: Formula.Code<Meta.Symbol(),Extension.vertices(Meta.Extra,Meta.vertices),Extension.edges(Meta.Extra,Meta.edges),VC.Node,Shape.Edge>
  for same: Formula.Same(Meta.Symbol(),Extension.vertices(Meta.Extra,Meta.vertices),Extension.edges(Meta.Extra,Meta.edges),VC.Node,Shape.Edge,f,g)
  (Fn.Same(Unit,Nat,Observation.observe(f),Observation.observe(g)))

law observation_declaration_exact:
  for +d: Declarations.Declaration
  (Fn.Same(Unit,Nat,Observation.observe(Declarations.declaration(d)),Fn.Code{x => Observation.declaration_index(d)}))

law observation_declaration_injective:
  for +a: Declarations.Declaration
  for +b: Declarations.Declaration
  for same: Formula.Same(Meta.Symbol(),Extension.vertices(Meta.Extra,Meta.vertices),Extension.edges(Meta.Extra,Meta.edges),VC.Node,Shape.Edge,Declarations.declaration(a),Declarations.declaration(b))
  ({a == b : Declarations.Declaration})

law fixture_nodes_complete:
  for +x: VC.Node
  (Fixture.contains(VC.Node,x,Fixture.nodes()))

law fixture_edges_complete:
  for +x: Shape.Edge
  (Fixture.contains(Shape.Edge,x,Fixture.edges()))

law fixture_inventory_complete:
  for +x: Declarations.Declaration
  (Fixture.contains(Declarations.Declaration,x,Fixture.inventory()))

law fixture_indexed_member:
  for +f: Formula.Code<Meta.Symbol(),Extension.vertices(Meta.Extra,Meta.vertices),Extension.edges(Meta.Extra,Meta.edges),VC.Node,Shape.Edge>
  for valid: Formula.Valid(Meta.Symbol(),Extension.vertices(Meta.Extra,Meta.vertices),Extension.edges(Meta.Extra,Meta.edges),Extension.shape(Meta.Extra,Meta.vertices,Meta.edges,Meta.extra()),VC.Node,Shape.Edge,Shape.shape(),f)
  for entry: Declarations.Entry<f>
  (Fixture.member(Fixture.actual_raw(),f))

law fixture_actual_member:
  for +d: Declarations.Declaration
  (Fixture.member(Fixture.actual_raw(),Declarations.declaration(d)))

law fixture_reflected:
  for +f: Formula.Code<Meta.Symbol(),Extension.vertices(Meta.Extra,Meta.vertices),Extension.edges(Meta.Extra,Meta.edges),VC.Node,Shape.Edge>
  for mem: Fixture.member(Fixture.actual_raw(),f)
  (Declarations.Entry<f>)

law fixture_metadata_live:
  (Metadata.Live(VC.Node,Shape.Edge,Unit,Fixture.actual_metadata()))

law fixture_vc_vertex_action:
  for +x: VC.Node
  ({Fixture.vc_vertex(x) == x : VC.Node})

law fixture_vc_edge_action:
  for +x: VC.Edge
  ({Fixture.vc_edge(x) == Shape.binding_edge(x) : Shape.Edge})

law fixture_inclusions_distinct:
  for h: {Shape.I1{} == Shape.I2{} : Shape.Edge}
  (Empty)

law fixture_same_name:
  (Name.Same(Fixture.actual_map_name(Shape.I1{}),Fixture.actual_map_name(Shape.I2{})))

law fixture_int_annotation:
  (Metadata.PredefinedAt(VC.Node,Shape.Edge,Unit,Fixture.actual_metadata(),VC.Int{},Unit{}))

law observations:
  ({Fixture.main() == [4n,5n,12n,0n,4n,3n,0n,1n] : List<&2,Nat>})
