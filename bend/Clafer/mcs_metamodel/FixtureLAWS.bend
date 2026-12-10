import Base
import ../../DPGraph/semantic/Diagram.bend as Diagram
import ../../DPGraph/semantic/Fixture.bend as Logic
import ../../DPGraph/semantic/Function.bend as Fn
import ../../DPGraph/semantic/Graph.bend as Graph
import ../../DPGraph/signature/Index.bend as Index
import ../../DPGraph/signature/Vocabulary.bend as Builtin
import ../../FormalCD/structure/Arrow.bend as Arrow
import ../../FormalCD/structure/Metadata.bend as Metadata
import ../../FormalCD/structure/Name.bend as Name
import ../../FormalCD/structure/Supported.bend as Supported
import ../../FormalCD/vocabulary/Extension.bend as Extension
import ../../FormalCD/vocabulary/Formula.bend as Formula
import ../syntax/Defaults.bend as Defaults
import ./Basic.bend as Basic
import ./Candidate.bend as Candidate
import ./Comparison.bend as Comparison
import ./Declarations.bend as Declarations
import ./Fixture.bend as Fixture
import ./Indexing.bend as Indexing
import ./Metadata.bend as MetaData
import ./NegativeFixture.bend as NegativeFixture
import ./ObservationFixture.bend as ObservationFixture
import ./Shape.bend as Shape
import ./Vocabulary.bend as Meta

law candidate_corrected:
  (Declarations.Entry<Candidate.formula()>)

law candidate_valid:
  (Formula.Valid(Meta.Symbol(),Extension.vertices(Meta.Discipline,Meta.extra_vertices),Extension.edges(Meta.Discipline,Meta.extra_edges),Extension.shape(Meta.Discipline,Meta.extra_vertices,Meta.extra_edges,Meta.extra()),Shape.Node,Shape.Edge,Shape.shape(),Candidate.formula()))

law observationfixture_set_args_respects:
  for +f: Formula.Code<Meta.Symbol(),Extension.vertices(Meta.Discipline,Meta.extra_vertices),Extension.edges(Meta.Discipline,Meta.extra_edges),Shape.Node,Shape.Edge>
  for +g: Formula.Code<Meta.Symbol(),Extension.vertices(Meta.Discipline,Meta.extra_vertices),Extension.edges(Meta.Discipline,Meta.extra_edges),Shape.Node,Shape.Edge>
  for same: Formula.Same(Meta.Symbol(),Extension.vertices(Meta.Discipline,Meta.extra_vertices),Extension.edges(Meta.Discipline,Meta.extra_edges),Shape.Node,Shape.Edge,f,g)
  (Fn.Same(Unit,Bool,ObservationFixture.set_args_observe(f),ObservationFixture.set_args_observe(g)))

law observationfixture_source_parent_respects:
  for +f: Formula.Code<Meta.Symbol(),Extension.vertices(Meta.Discipline,Meta.extra_vertices),Extension.edges(Meta.Discipline,Meta.extra_edges),Shape.Node,Shape.Edge>
  for +g: Formula.Code<Meta.Symbol(),Extension.vertices(Meta.Discipline,Meta.extra_vertices),Extension.edges(Meta.Discipline,Meta.extra_edges),Shape.Node,Shape.Edge>
  for same: Formula.Same(Meta.Symbol(),Extension.vertices(Meta.Discipline,Meta.extra_vertices),Extension.edges(Meta.Discipline,Meta.extra_edges),Shape.Node,Shape.Edge,f,g)
  (Fn.Same(Unit,Bool,ObservationFixture.source_parent_observe(f),ObservationFixture.source_parent_observe(g)))

law negativefixture_one_parent_rejected:
  for member: Declarations.Entry<NegativeFixture.one_parent()>
  (Empty)

law negativefixture_args_set_rejected:
  for member: Declarations.Entry<NegativeFixture.args_set()>
  (Empty)

law fixture_nodes_complete:
  for +x: Shape.Node
  ({Fixture.contains(Index.value(9n,Indexing.node_index(x)),Fixture.nodes_numbers(Fixture.nodes())) == True{} : Bool})

law fixture_nodes_unique:
  ({Fixture.unique(Fixture.nodes_numbers(Fixture.nodes())) == True{} : Bool})

law fixture_edges_complete:
  for +x: Shape.Edge
  ({Fixture.contains(Index.value(20n,Indexing.edge_index(x)),Fixture.edges_numbers(Fixture.edges())) == True{} : Bool})

law fixture_edges_unique:
  ({Fixture.unique(Fixture.edges_numbers(Fixture.edges())) == True{} : Bool})

law fixture_seven_corrected:
  ({Fixture.corrected_count(Fixture.edges()) == 7n : Nat})

law fixture_declared:
  for +item: Declarations.Declaration
  (Diagram.Declared(Meta.Symbol(),Extension.vertices(Meta.Discipline,Meta.extra_vertices),Extension.edges(Meta.Discipline,Meta.extra_edges),Extension.shape(Meta.Discipline,Meta.extra_vertices,Meta.extra_edges,Meta.extra()),Shape.Node,Shape.Edge,Shape.shape(),Declarations.declarations, Formula.symbol(Meta.Symbol(),Extension.vertices(Meta.Discipline,Meta.extra_vertices),Extension.edges(Meta.Discipline,Meta.extra_edges),Shape.Node,Shape.Edge,Declarations.declaration(item)), Formula.binding(Meta.Symbol(),Extension.vertices(Meta.Discipline,Meta.extra_vertices),Extension.edges(Meta.Discipline,Meta.extra_edges),Shape.Node,Shape.Edge,Declarations.declaration(item))))

law fixture_parent_corrected:
  (Declarations.Entry<Formula.Formula{Inl{Builtin.SourceMultiplicity{Builtin.Range{0n,Builtin.Finite{1n}}}},Arrow.binding(Shape.Node,Shape.Edge,Shape.shape(),Shape.ParentMap{})}>)

law fixture_head_name_equal:
  (Name.Same(Fixture.observed_name(Shape.HeadClass{}),Fixture.observed_name(Shape.HeadMap{})))

law fixture_head_identity_distinct:
  for same: {Shape.HeadClass{} == Shape.HeadMap{} : Shape.Edge}
  (Empty)

law fixture_args_bag:
  ({Fixture.observed_mode(Shape.Args{}) == Metadata.Bag{} : Metadata.Mode})

law observations:
  ({Comparison.main() == [9n,20n,7n,1n,1n,2n,1n,1n,0n,0n,1n,1n,0n] : List<&2,Nat>})
