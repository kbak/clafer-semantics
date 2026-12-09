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
import ../vocabulary/Code.bend as Vocabulary
import ../vocabulary/Extension.bend as Extension
import ../vocabulary/Formula.bend as Formula
import ../vocabulary/FormulaEquality.bend as FormulaEquality
import ./Basic.bend as Basic
import ./Bindings.bend as Bindings
import ./Candidate.bend as Candidate
import ./Declarations.bend as Declarations
import ./Facts.bend as Facts
import ./Fixture.bend as Fixture
import ./Metadata.bend as MetaData
import ./Observation.bend as Observation
import ./Shape.bend as Shape
import ./Vocabulary.bend as Meta

law candidate_args_total:
  (Formula.Same(Meta.Symbol(),Extension.vertices(Meta.Discipline,Meta.extra_vertices),Extension.edges(Meta.Discipline,Meta.extra_edges),Shape.Node,Shape.Edge,Declarations.declaration(Declarations.ArgsTotal{}),Declarations.args_formula(True{})))

law actual_args_total:
  (Fixture.member(Fixture.actual_raw(),Declarations.args_formula(True{})))

law no_args_set:
  for member: Fixture.member(Fixture.actual_raw(),Declarations.args_formula(False{}))
  (Empty)

law shape_valid:
  (Graph.ShapeValid(Shape.Node,Shape.Edge,Shape.shape()))

law shape_name_valid:
  (Graph.ShapeValid(Shape.NameNode,Shape.NameEdge,Shape.name_shape()))

law shape_name_source_law:
  for +e: Shape.NameEdge
  ({Shape.source(Shape.name_edge(e)) == Shape.name_vertex(Shape.name_source(e)) : Shape.Node})

law shape_name_target_law:
  for +e: Shape.NameEdge
  ({Shape.target(Shape.name_edge(e)) == Shape.name_vertex(Shape.name_target(e)) : Shape.Node})

law shape_name_binding_valid:
  (Graph.Valid(Shape.NameNode,Shape.NameEdge,Shape.Node,Shape.Edge,Shape.name_shape(),Shape.shape(),Shape.name_binding()))

law shape_arity_valid:
  (Graph.ShapeValid(Shape.ArityNode,Shape.ArityEdge,Shape.arity_shape()))

law shape_arity_source_law:
  for +e: Shape.ArityEdge
  ({Shape.source(Shape.arity_edge(e)) == Shape.arity_vertex(Shape.arity_source(e)) : Shape.Node})

law shape_arity_target_law:
  for +e: Shape.ArityEdge
  ({Shape.target(Shape.arity_edge(e)) == Shape.arity_vertex(Shape.arity_target(e)) : Shape.Node})

law shape_arity_binding_valid:
  (Graph.Valid(Shape.ArityNode,Shape.ArityEdge,Shape.Node,Shape.Edge,Shape.arity_shape(),Shape.shape(),Shape.arity_binding()))

law shape_star_has_sing_class:
  ({Shape.object_class(Shape.Star{}) == Shape.ModeledSing{} : Shape.SingletonClass})

law vocabulary_signature:
  (Diagram.Signature<Meta.Symbol(),Extension.vertices(Meta.Discipline,Meta.extra_vertices),Extension.edges(Meta.Discipline,Meta.extra_edges),Extension.shape(Meta.Discipline,Meta.extra_vertices,Meta.extra_edges,Meta.extra())>)

law vocabulary_valid:
  (Vocabulary.Valid<Meta.Symbol(),Extension.vertices(Meta.Discipline,Meta.extra_vertices),Extension.edges(Meta.Discipline,Meta.extra_edges),Extension.shape(Meta.Discipline,Meta.extra_vertices,Meta.extra_edges,Meta.extra()),Extension.include(Meta.Discipline),Meta.code()>)

law vocabulary_nd_valid:
  (Formula.Valid(Meta.Symbol(),Extension.vertices(Meta.Discipline,Meta.extra_vertices),Extension.edges(Meta.Discipline,Meta.extra_edges),Extension.shape(Meta.Discipline,Meta.extra_vertices,Meta.extra_edges,Meta.extra()),Shape.Node,Shape.Edge,Shape.shape(),Meta.nd()))

law vocabulary_ad_valid:
  (Formula.Valid(Meta.Symbol(),Extension.vertices(Meta.Discipline,Meta.extra_vertices),Extension.edges(Meta.Discipline,Meta.extra_edges),Extension.shape(Meta.Discipline,Meta.extra_vertices,Meta.extra_edges,Meta.extra()),Shape.Node,Shape.Edge,Shape.shape(),Meta.ad()))

law metadata_naming:
  (Metadata.Naming<Shape.Node,Shape.Edge,Unit,MetaData.registry(),MetaData.code()>)

law metadata_live:
  (Metadata.Live(Shape.Node,Shape.Edge,Unit,MetaData.code()))

law bindings_classifiers_valid:
  (Graph.Valid(Arity.Fan<Index.At(2n)>,Index.At(2n),Shape.Node,Shape.Edge,Arity.fan_in(2n),Shape.shape(),Bindings.classifiers()))

law bindings_predefined_valid:
  (Graph.Valid(Arity.Fan<Index.At(2n)>,Index.At(2n),Shape.Node,Shape.Edge,Arity.fan_in(2n),Shape.shape(),Bindings.predefined()))

law bindings_key_valid:
  (Graph.Valid(Arity.Fan<Index.At(2n)>,Index.At(2n),Shape.Node,Shape.Edge,Arity.fan_out(2n),Shape.shape(),Bindings.key()))

law declarations_valid:
  for +d: Declarations.Declaration
  (Formula.Valid(Meta.Symbol(),Extension.vertices(Meta.Discipline,Meta.extra_vertices),Extension.edges(Meta.Discipline,Meta.extra_edges),Extension.shape(Meta.Discipline,Meta.extra_vertices,Meta.extra_edges,Meta.extra()),Shape.Node,Shape.Edge,Shape.shape(),Declarations.declaration(d)))

law declarations_indexed:
  for +d: Declarations.Declaration
  (Declarations.Entry<Declarations.declaration(d)>)

law declarations_respects:
  for +p: Meta.Symbol()
  for +b: Graph.Code<Extension.vertices(Meta.Discipline,Meta.extra_vertices)(p),Extension.edges(Meta.Discipline,Meta.extra_edges)(p),Shape.Node,Shape.Edge>
  for +c: Graph.Code<Extension.vertices(Meta.Discipline,Meta.extra_vertices)(p),Extension.edges(Meta.Discipline,Meta.extra_edges)(p),Shape.Node,Shape.Edge>
  for same: Graph.Same(Extension.vertices(Meta.Discipline,Meta.extra_vertices)(p),Extension.edges(Meta.Discipline,Meta.extra_edges)(p),Shape.Node,Shape.Edge,b,c)
  for mem: Declarations.declarations(p,b)
  (Declarations.declarations(p,c))

law basic_inclusion:
  for +e: Shape.Edge
  for h: {MetaData.mode(e) == Metadata.Inclusion{} : Metadata.Mode}
  (Diagram.Declared(Meta.Symbol(),Extension.vertices(Meta.Discipline,Meta.extra_vertices),Extension.edges(Meta.Discipline,Meta.extra_edges),Extension.shape(Meta.Discipline,Meta.extra_vertices,Meta.extra_edges,Meta.extra()),Shape.Node,Shape.Edge,Shape.shape(),Declarations.declarations,Inl{Builtin.Inclusion{}},Arrow.inclusion(Meta.Symbol(),Extension.vertices(Meta.Discipline,Meta.extra_vertices),Extension.edges(Meta.Discipline,Meta.extra_edges),Extension.include(Meta.Discipline),Shape.Node,Shape.Edge,Meta.code(),Shape.shape(),e)))

law basic_ordinary:
  for +e: Shape.Edge
  for h: {MetaData.mode(e) == Metadata.Ordinary{} : Metadata.Mode}
  (Diagram.Declared(Meta.Symbol(),Extension.vertices(Meta.Discipline,Meta.extra_vertices),Extension.edges(Meta.Discipline,Meta.extra_edges),Extension.shape(Meta.Discipline,Meta.extra_vertices,Meta.extra_edges,Meta.extra()),Shape.Node,Shape.Edge,Shape.shape(),Declarations.declarations,Inl{Builtin.SetValued{}},Arrow.set_valued(Meta.Symbol(),Extension.vertices(Meta.Discipline,Meta.extra_vertices),Extension.edges(Meta.Discipline,Meta.extra_edges),Extension.include(Meta.Discipline),Shape.Node,Shape.Edge,Meta.code(),Shape.shape(),e)))

law basic_defaults:
  (Raw.Defaults<Meta.Symbol(),Extension.vertices(Meta.Discipline,Meta.extra_vertices),Extension.edges(Meta.Discipline,Meta.extra_edges),Extension.shape(Meta.Discipline,Meta.extra_vertices,Meta.extra_edges,Meta.extra()),Extension.include(Meta.Discipline),Shape.Node,Shape.Edge,Unit,Meta.code(),Shape.shape(),Declarations.declarations,MetaData.code()>)

law basic_well_formed:
  (Raw.WellFormed(Meta.Symbol(),Extension.vertices(Meta.Discipline,Meta.extra_vertices),Extension.edges(Meta.Discipline,Meta.extra_edges),Extension.shape(Meta.Discipline,Meta.extra_vertices,Meta.extra_edges,Meta.extra()),Extension.include(Meta.Discipline),Shape.Node,Shape.Edge,Unit,MetaData.registry(),Meta.code(),Basic.raw()))

law basic_diagram:
  (Supported.CD<Meta.Symbol(),Extension.vertices(Meta.Discipline,Meta.extra_vertices),Extension.edges(Meta.Discipline,Meta.extra_edges),Extension.shape(Meta.Discipline,Meta.extra_vertices,Meta.extra_edges,Meta.extra()),Extension.include(Meta.Discipline),Shape.Node,Shape.Edge,Unit,MetaData.registry(),Meta.code()>)

law observation_respects:
  for +f: Formula.Code<Meta.Symbol(),Extension.vertices(Meta.Discipline,Meta.extra_vertices),Extension.edges(Meta.Discipline,Meta.extra_edges),Shape.Node,Shape.Edge>
  for +g: Formula.Code<Meta.Symbol(),Extension.vertices(Meta.Discipline,Meta.extra_vertices),Extension.edges(Meta.Discipline,Meta.extra_edges),Shape.Node,Shape.Edge>
  for same: Formula.Same(Meta.Symbol(),Extension.vertices(Meta.Discipline,Meta.extra_vertices),Extension.edges(Meta.Discipline,Meta.extra_edges),Shape.Node,Shape.Edge,f,g)
  (Fn.Same(Unit,Bool,Observation.observe(f),Observation.observe(g)))

law fixture_nodes_complete:
  for +x: Shape.Node
  (Fixture.contains(Shape.Node,x,Fixture.nodes()))

law fixture_edges_complete:
  for +x: Shape.Edge
  (Fixture.contains(Shape.Edge,x,Fixture.edges()))

law fixture_inventory_complete:
  for +x: Declarations.Declaration
  (Fixture.contains(Declarations.Declaration,x,Fixture.inventory()))

law fixture_actual_member:
  for +d: Declarations.Declaration
  (Fixture.member(Fixture.actual_raw(),Declarations.declaration(d)))

law fixture_reflected:
  for +f: Formula.Code<Meta.Symbol(),Extension.vertices(Meta.Discipline,Meta.extra_vertices),Extension.edges(Meta.Discipline,Meta.extra_edges),Shape.Node,Shape.Edge>
  for mem: Fixture.member(Fixture.actual_raw(),f)
  (Declarations.Entry<f>)

law fixture_metadata_live:
  (Metadata.Live(Shape.Node,Shape.Edge,Unit,Fixture.actual_metadata()))

law fixture_nd_vertex_action:
  for +x: Shape.NameNode
  ({Fixture.nd_vertex(x) == Shape.name_vertex(x) : Shape.Node})

law fixture_nd_edge_action:
  for +x: Shape.NameEdge
  ({Fixture.nd_edge(x) == Shape.name_edge(x) : Shape.Edge})

law fixture_ad_vertex_action:
  for +x: Shape.ArityNode
  ({Fixture.ad_vertex(x) == Shape.arity_vertex(x) : Shape.Node})

law fixture_ad_edge_action:
  for +x: Shape.ArityEdge
  ({Fixture.ad_edge(x) == Shape.arity_edge(x) : Shape.Edge})

law fixture_name_distinct:
  for h: {Shape.Name{} == Shape.PredefName{} : Shape.Edge}
  (Empty)

law fixture_same_name:
  (Name.Same(Fixture.actual_map_name(Shape.Name{}),Fixture.actual_map_name(Shape.PredefName{})))

law fixture_args_bag:
  (Metadata.ModeAt(Shape.Node,Shape.Edge,Unit,Fixture.actual_metadata(),Shape.Args{},Metadata.Bag{}))

law fixture_sing_annotation:
  (Metadata.PredefinedAt(Shape.Node,Shape.Edge,Unit,Fixture.actual_metadata(),Shape.Sing{},Unit{}))

law observations:
  ({Fixture.main() == [11n,13n,30n,1n,12n,1n,9n,10n,11n,8n,9n] : List<&2,Nat>})
