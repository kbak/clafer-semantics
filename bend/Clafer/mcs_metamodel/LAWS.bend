import Base
import ./Shape.bend as ImplShape
import ../../DPGraph/semantic/Graph.bend as ShapeGraph
import ./Indexing.bend as ImplIndexing
import ../../DPGraph/signature/Index.bend as IndexingIndex
import ./Vocabulary.bend as ImplVocabulary
import ../../FormalCD/vocabulary/Extension.bend as VocabularyExtension
import ../../FormalCD/vocabulary/Code.bend as VocabularyVocabulary
import ../../FormalCD/vocabulary/Formula.bend as VocabularyFormula
import ../../DPGraph/semantic/Diagram.bend as VocabularyDiagram
import ./Bindings.bend as ImplBindings
import ../../DPGraph/signature/Arity.bend as BindingsArity
import ./Metadata.bend as ImplMetadata
import ../../FormalCD/structure/Metadata.bend as MetadataMetadata
import ./Declarations.bend as ImplDeclarations
import ../syntax/Defaults.bend as DeclarationsDefaults
import ../../FormalCD/structure/Arrow.bend as DeclarationsArrow
import ../../DPGraph/signature/Vocabulary.bend as DeclarationsBuiltin
import ./Basic.bend as ImplBasic
import ../../FormalCD/structure/Raw.bend as BasicRaw
import ../../FormalCD/structure/Supported.bend as BasicSupported
import ../../DPGraph/semantic/Function.bend as FactsFn
import ../../DPGraph/semantic/Fixture.bend as Logic
import ../../FormalCD/structure/Name.bend as Name
import ./Candidate.bend as Candidate
import ./Comparison.bend as Comparison
import ./Fixture.bend as Fixture
import ./NegativeFixture.bend as NegativeFixture
import ./ObservationFixture.bend as ObservationFixture


# Exact Figure 23 identities, full declarations and corrected ownership bounds.
# [proof->req~clafer-mcs-metamodel~1]
law shape_valid:
  (ShapeGraph.ShapeValid(ImplShape.Node,ImplShape.Edge,ImplShape.shape()))

# [proof->req~clafer-mcs-metamodel~1]
law indexing_node_roundtrip:
  for +x: ImplShape.Node
  ({ImplIndexing.node_at(ImplIndexing.node_index(x)) == x : ImplShape.Node})

# [proof->req~clafer-mcs-metamodel~1]
law indexing_node_position:
  for +i: IndexingIndex.At(9n)
  ({ImplIndexing.node_index(ImplIndexing.node_at(i)) == i : IndexingIndex.At(9n)})

# [proof->req~clafer-mcs-metamodel~1]
law indexing_node_injective:
  for +x: ImplShape.Node
  for +y: ImplShape.Node
  for h: {ImplIndexing.node_index(x) == ImplIndexing.node_index(y) : IndexingIndex.At(9n)}
  ({x == y : ImplShape.Node})

# [proof->req~clafer-mcs-metamodel~1]
law indexing_edge_roundtrip:
  for +x: ImplShape.Edge
  ({ImplIndexing.edge_at(ImplIndexing.edge_index(x)) == x : ImplShape.Edge})

# [proof->req~clafer-mcs-metamodel~1]
law indexing_edge_position:
  for +i: IndexingIndex.At(20n)
  ({ImplIndexing.edge_index(ImplIndexing.edge_at(i)) == i : IndexingIndex.At(20n)})

# [proof->req~clafer-mcs-metamodel~1]
law indexing_edge_injective:
  for +x: ImplShape.Edge
  for +y: ImplShape.Edge
  for h: {ImplIndexing.edge_index(x) == ImplIndexing.edge_index(y) : IndexingIndex.At(20n)}
  ({x == y : ImplShape.Edge})

# [proof->req~clafer-mcs-metamodel~1]
law vocabulary_signature:
  (VocabularyDiagram.Signature<ImplVocabulary.Symbol(),VocabularyExtension.vertices(ImplVocabulary.Discipline,ImplVocabulary.extra_vertices),VocabularyExtension.edges(ImplVocabulary.Discipline,ImplVocabulary.extra_edges),VocabularyExtension.shape(ImplVocabulary.Discipline,ImplVocabulary.extra_vertices,ImplVocabulary.extra_edges,ImplVocabulary.extra())>)

# [proof->req~clafer-mcs-metamodel~1]
law vocabulary_valid:
  (VocabularyVocabulary.Valid<ImplVocabulary.Symbol(),VocabularyExtension.vertices(ImplVocabulary.Discipline,ImplVocabulary.extra_vertices),VocabularyExtension.edges(ImplVocabulary.Discipline,ImplVocabulary.extra_edges),VocabularyExtension.shape(ImplVocabulary.Discipline,ImplVocabulary.extra_vertices,ImplVocabulary.extra_edges,ImplVocabulary.extra()),VocabularyExtension.include(ImplVocabulary.Discipline),ImplVocabulary.code()>)

# [proof->req~clafer-mcs-metamodel~1]
law vocabulary_discipline_valid:
  for +p: ImplVocabulary.Discipline
  (VocabularyFormula.Valid(ImplVocabulary.Symbol(),VocabularyExtension.vertices(ImplVocabulary.Discipline,ImplVocabulary.extra_vertices),VocabularyExtension.edges(ImplVocabulary.Discipline,ImplVocabulary.extra_edges),VocabularyExtension.shape(ImplVocabulary.Discipline,ImplVocabulary.extra_vertices,ImplVocabulary.extra_edges,ImplVocabulary.extra()),ImplShape.Node,ImplShape.Edge,ImplShape.shape(),ImplVocabulary.discipline(p)))

# [proof->req~clafer-mcs-metamodel~1]
law bindings_partition_valid:
  (ShapeGraph.Valid(BindingsArity.Fan<IndexingIndex.At(2n)>,IndexingIndex.At(2n),ImplShape.Node,ImplShape.Edge,BindingsArity.fan_in(2n),ImplShape.shape(),ImplBindings.partition()))

# [proof->req~clafer-mcs-metamodel~1]
law bindings_key_valid:
  (ShapeGraph.Valid(BindingsArity.Fan<IndexingIndex.At(2n)>,IndexingIndex.At(2n),ImplShape.Node,ImplShape.Edge,BindingsArity.fan_out(2n),ImplShape.shape(),ImplBindings.key()))

# [proof->req~clafer-mcs-metamodel~1]
law metadata_naming:
  (MetadataMetadata.Naming<ImplShape.Node,ImplShape.Edge,Empty,ImplMetadata.registry(),ImplMetadata.code()>)

# [proof->req~clafer-mcs-metamodel~1]
law metadata_live:
  (MetadataMetadata.Live(ImplShape.Node,ImplShape.Edge,Empty,ImplMetadata.code()))

# [proof->req~clafer-mcs-metamodel~1]
law metadata_correction_boundary:
  ((({ImplMetadata.corrected(ImplShape.HeadClass{}) == False{} : Bool} & {ImplMetadata.corrected(ImplShape.Formulas{}) == False{} : Bool}) &
     ({ImplMetadata.corrected(ImplShape.ParentMap{}) == True{} : Bool} & ({ImplMetadata.corrected(ImplShape.SuperH{}) == True{} : Bool} & {ImplMetadata.is_total(ImplShape.HeadClass{}) == True{} : Bool}))))

# [proof->req~clafer-mcs-metamodel~1]
law metadata_args_flags:
  ((({ImplMetadata.mode(ImplShape.Args{}) == MetadataMetadata.Bag{} : MetadataMetadata.Mode} & {ImplMetadata.is_total(ImplShape.Args{}) == True{} : Bool}) &
    ({ImplMetadata.is_single(ImplShape.Args{}) == False{} : Bool} & {ImplMetadata.is_owned(ImplShape.Args{}) == False{} : Bool})))

# [proof->req~clafer-mcs-metamodel~1]
law declarations_valid:
  for +item: ImplDeclarations.Declaration
  (VocabularyFormula.Valid(ImplVocabulary.Symbol(),VocabularyExtension.vertices(ImplVocabulary.Discipline,ImplVocabulary.extra_vertices),VocabularyExtension.edges(ImplVocabulary.Discipline,ImplVocabulary.extra_edges),VocabularyExtension.shape(ImplVocabulary.Discipline,ImplVocabulary.extra_vertices,ImplVocabulary.extra_edges,ImplVocabulary.extra()),ImplShape.Node,ImplShape.Edge,ImplShape.shape(),ImplDeclarations.declaration(item)))

# [proof->req~clafer-mcs-metamodel~1]
law declarations_indexed:
  for +item: ImplDeclarations.Declaration
  (ImplDeclarations.Entry<ImplDeclarations.declaration(item)>)

# [proof->req~clafer-mcs-metamodel~1]
law declarations_respects:
  for +p: ImplVocabulary.Symbol()
  for +b: ShapeGraph.Code<VocabularyExtension.vertices(ImplVocabulary.Discipline,ImplVocabulary.extra_vertices)(p),VocabularyExtension.edges(ImplVocabulary.Discipline,ImplVocabulary.extra_edges)(p),ImplShape.Node,ImplShape.Edge>
  for +c: ShapeGraph.Code<VocabularyExtension.vertices(ImplVocabulary.Discipline,ImplVocabulary.extra_vertices)(p),VocabularyExtension.edges(ImplVocabulary.Discipline,ImplVocabulary.extra_edges)(p),ImplShape.Node,ImplShape.Edge>
  for same: ShapeGraph.Same(VocabularyExtension.vertices(ImplVocabulary.Discipline,ImplVocabulary.extra_vertices)(p),VocabularyExtension.edges(ImplVocabulary.Discipline,ImplVocabulary.extra_edges)(p),ImplShape.Node,ImplShape.Edge,b,c)
  for member: ImplDeclarations.declarations(p,b)
  (ImplDeclarations.declarations(p,c))

# [proof->req~clafer-mcs-metamodel~1]
law declarations_corrected_declared:
  for +edge: ImplShape.Edge
  for +enabled: {ImplMetadata.corrected(edge) == True{} : Bool}
  (ImplDeclarations.Entry<VocabularyFormula.Formula{Inl{DeclarationsBuiltin.SourceMultiplicity{DeclarationsDefaults.optional()}},DeclarationsArrow.binding(ImplShape.Node,ImplShape.Edge,ImplShape.shape(),edge)}>)

# [proof->req~clafer-mcs-metamodel~1]
law declarations_ownership_declared:
  for +edge: ImplShape.Edge
  for +enabled: {ImplMetadata.is_owned(edge) == True{} : Bool}
  (ImplDeclarations.Entry<VocabularyFormula.Formula{Inl{DeclarationsBuiltin.SourceMultiplicity{DeclarationsDefaults.one()}},DeclarationsArrow.binding(ImplShape.Node,ImplShape.Edge,ImplShape.shape(),edge)}>)

# [proof->req~clafer-mcs-metamodel~1]
law declarations_args_total_declared:
  (ImplDeclarations.Entry<VocabularyFormula.Formula{Inl{DeclarationsBuiltin.Total{}},DeclarationsArrow.binding(ImplShape.Node,ImplShape.Edge,ImplShape.shape(),ImplShape.Args{})}>)

# [proof->req~clafer-mcs-metamodel~1]
law declarations_literal_key_declared:
  (ImplDeclarations.Entry<VocabularyFormula.Formula{Inl{DeclarationsBuiltin.KeyFamily{2n}},ImplBindings.key()}>)

# [proof->req~clafer-mcs-metamodel~1]
law basic_inclusion:
  for +edge: ImplShape.Edge
  for proof: MetadataMetadata.ModeAt(ImplShape.Node,ImplShape.Edge,Empty,ImplMetadata.code(),edge,MetadataMetadata.Inclusion{})
  (VocabularyDiagram.Declared(ImplVocabulary.Symbol(),VocabularyExtension.vertices(ImplVocabulary.Discipline,ImplVocabulary.extra_vertices),VocabularyExtension.edges(ImplVocabulary.Discipline,ImplVocabulary.extra_edges),VocabularyExtension.shape(ImplVocabulary.Discipline,ImplVocabulary.extra_vertices,ImplVocabulary.extra_edges,ImplVocabulary.extra()),ImplShape.Node,ImplShape.Edge,ImplShape.shape(),ImplDeclarations.declarations,Inl{DeclarationsBuiltin.Inclusion{}},
      DeclarationsArrow.inclusion(ImplVocabulary.Symbol(),VocabularyExtension.vertices(ImplVocabulary.Discipline,ImplVocabulary.extra_vertices),VocabularyExtension.edges(ImplVocabulary.Discipline,ImplVocabulary.extra_edges),VocabularyExtension.include(ImplVocabulary.Discipline),ImplShape.Node,ImplShape.Edge,ImplVocabulary.code(),ImplShape.shape(),edge)))

# [proof->req~clafer-mcs-metamodel~1]
law basic_ordinary:
  for +edge: ImplShape.Edge
  for proof: MetadataMetadata.ModeAt(ImplShape.Node,ImplShape.Edge,Empty,ImplMetadata.code(),edge,MetadataMetadata.Ordinary{})
  (VocabularyDiagram.Declared(ImplVocabulary.Symbol(),VocabularyExtension.vertices(ImplVocabulary.Discipline,ImplVocabulary.extra_vertices),VocabularyExtension.edges(ImplVocabulary.Discipline,ImplVocabulary.extra_edges),VocabularyExtension.shape(ImplVocabulary.Discipline,ImplVocabulary.extra_vertices,ImplVocabulary.extra_edges,ImplVocabulary.extra()),ImplShape.Node,ImplShape.Edge,ImplShape.shape(),ImplDeclarations.declarations,Inl{DeclarationsBuiltin.SetValued{}},
      DeclarationsArrow.set_valued(ImplVocabulary.Symbol(),VocabularyExtension.vertices(ImplVocabulary.Discipline,ImplVocabulary.extra_vertices),VocabularyExtension.edges(ImplVocabulary.Discipline,ImplVocabulary.extra_edges),VocabularyExtension.include(ImplVocabulary.Discipline),ImplShape.Node,ImplShape.Edge,ImplVocabulary.code(),ImplShape.shape(),edge)))

# [proof->req~clafer-mcs-metamodel~1]
law basic_well_formed:
  (BasicRaw.WellFormed(ImplVocabulary.Symbol(),VocabularyExtension.vertices(ImplVocabulary.Discipline,ImplVocabulary.extra_vertices),VocabularyExtension.edges(ImplVocabulary.Discipline,ImplVocabulary.extra_edges),VocabularyExtension.shape(ImplVocabulary.Discipline,ImplVocabulary.extra_vertices,ImplVocabulary.extra_edges,ImplVocabulary.extra()),VocabularyExtension.include(ImplVocabulary.Discipline),ImplShape.Node,ImplShape.Edge,Empty,ImplMetadata.registry(),ImplVocabulary.code(),ImplBasic.raw()))

# [proof->req~clafer-mcs-metamodel~1]
law basic_diagram:
  (BasicSupported.CD<ImplVocabulary.Symbol(),VocabularyExtension.vertices(ImplVocabulary.Discipline,ImplVocabulary.extra_vertices),VocabularyExtension.edges(ImplVocabulary.Discipline,ImplVocabulary.extra_edges),VocabularyExtension.shape(ImplVocabulary.Discipline,ImplVocabulary.extra_vertices,ImplVocabulary.extra_edges,ImplVocabulary.extra()),VocabularyExtension.include(ImplVocabulary.Discipline),ImplShape.Node,ImplShape.Edge,Empty,ImplMetadata.registry(),ImplVocabulary.code()>)

# [proof->req~clafer-mcs-metamodel~1]
law facts_partition_vertex_center:
  (FactsFn.At(BindingsArity.Fan<IndexingIndex.At(2n)>,ImplShape.Node,ShapeGraph.vertex_code(BindingsArity.Fan<IndexingIndex.At(2n)>,IndexingIndex.At(2n),ImplShape.Node,ImplShape.Edge,ImplBindings.partition()),BindingsArity.Center{},ImplShape.Role{}))

# [proof->req~clafer-mcs-metamodel~1]
law facts_partition_vertex_class:
  (FactsFn.At(BindingsArity.Fan<IndexingIndex.At(2n)>,ImplShape.Node,ShapeGraph.vertex_code(BindingsArity.Fan<IndexingIndex.At(2n)>,IndexingIndex.At(2n),ImplShape.Node,ImplShape.Edge,ImplBindings.partition()),BindingsArity.Member{IndexingIndex.ZeroIndex{}},ImplShape.ClassRole{}))

# [proof->req~clafer-mcs-metamodel~1]
law facts_partition_vertex_map:
  (FactsFn.At(BindingsArity.Fan<IndexingIndex.At(2n)>,ImplShape.Node,ShapeGraph.vertex_code(BindingsArity.Fan<IndexingIndex.At(2n)>,IndexingIndex.At(2n),ImplShape.Node,ImplShape.Edge,ImplBindings.partition()),BindingsArity.Member{IndexingIndex.NextIndex{IndexingIndex.ZeroIndex{}}},ImplShape.MapRole{}))

# [proof->req~clafer-mcs-metamodel~1]
law facts_partition_edge_class:
  (FactsFn.At(IndexingIndex.At(2n),ImplShape.Edge,ShapeGraph.edge_code(BindingsArity.Fan<IndexingIndex.At(2n)>,IndexingIndex.At(2n),ImplShape.Node,ImplShape.Edge,ImplBindings.partition()),IndexingIndex.ZeroIndex{},ImplShape.ClassIn{}))

# [proof->req~clafer-mcs-metamodel~1]
law facts_partition_edge_map:
  (FactsFn.At(IndexingIndex.At(2n),ImplShape.Edge,ShapeGraph.edge_code(BindingsArity.Fan<IndexingIndex.At(2n)>,IndexingIndex.At(2n),ImplShape.Node,ImplShape.Edge,ImplBindings.partition()),IndexingIndex.NextIndex{IndexingIndex.ZeroIndex{}},ImplShape.MapIn{}))

# [proof->req~clafer-mcs-metamodel~1]
law facts_key_vertex_center:
  (FactsFn.At(BindingsArity.Fan<IndexingIndex.At(2n)>,ImplShape.Node,ShapeGraph.vertex_code(BindingsArity.Fan<IndexingIndex.At(2n)>,IndexingIndex.At(2n),ImplShape.Node,ImplShape.Edge,ImplBindings.key()),BindingsArity.Center{},ImplShape.Formula{}))

# [proof->req~clafer-mcs-metamodel~1]
law facts_key_vertex_map:
  (FactsFn.At(BindingsArity.Fan<IndexingIndex.At(2n)>,ImplShape.Node,ShapeGraph.vertex_code(BindingsArity.Fan<IndexingIndex.At(2n)>,IndexingIndex.At(2n),ImplShape.Node,ImplShape.Edge,ImplBindings.key()),BindingsArity.Member{IndexingIndex.ZeroIndex{}},ImplShape.MapRole{}))

# [proof->req~clafer-mcs-metamodel~1]
law facts_key_vertex_signature:
  (FactsFn.At(BindingsArity.Fan<IndexingIndex.At(2n)>,ImplShape.Node,ShapeGraph.vertex_code(BindingsArity.Fan<IndexingIndex.At(2n)>,IndexingIndex.At(2n),ImplShape.Node,ImplShape.Edge,ImplBindings.key()),BindingsArity.Member{IndexingIndex.NextIndex{IndexingIndex.ZeroIndex{}}},ImplShape.Signature{}))

# [proof->req~clafer-mcs-metamodel~1]
law facts_key_edge_args:
  (FactsFn.At(IndexingIndex.At(2n),ImplShape.Edge,ShapeGraph.edge_code(BindingsArity.Fan<IndexingIndex.At(2n)>,IndexingIndex.At(2n),ImplShape.Node,ImplShape.Edge,ImplBindings.key()),IndexingIndex.ZeroIndex{},ImplShape.Args{}))

# [proof->req~clafer-mcs-metamodel~1]
law facts_key_edge_pred:
  (FactsFn.At(IndexingIndex.At(2n),ImplShape.Edge,ShapeGraph.edge_code(BindingsArity.Fan<IndexingIndex.At(2n)>,IndexingIndex.At(2n),ImplShape.Node,ImplShape.Edge,ImplBindings.key()),IndexingIndex.NextIndex{IndexingIndex.ZeroIndex{}},ImplShape.Pred{}))

# [proof->req~clafer-mcs-metamodel~1]
law facts_discipline_vertex:
  for +p: ImplVocabulary.Discipline
  for +x: ImplShape.Node
  (FactsFn.At(ImplShape.Node,ImplShape.Node,ShapeGraph.vertex_code(ImplShape.Node,ImplShape.Edge,ImplShape.Node,ImplShape.Edge,VocabularyFormula.binding(ImplVocabulary.Symbol(),VocabularyExtension.vertices(ImplVocabulary.Discipline,ImplVocabulary.extra_vertices),VocabularyExtension.edges(ImplVocabulary.Discipline,ImplVocabulary.extra_edges),ImplShape.Node,ImplShape.Edge,ImplVocabulary.discipline(p))),x,x))

# [proof->req~clafer-mcs-metamodel~1]
law facts_discipline_edge:
  for +p: ImplVocabulary.Discipline
  for +x: ImplShape.Edge
  (FactsFn.At(ImplShape.Edge,ImplShape.Edge,ShapeGraph.edge_code(ImplShape.Node,ImplShape.Edge,ImplShape.Node,ImplShape.Edge,VocabularyFormula.binding(ImplVocabulary.Symbol(),VocabularyExtension.vertices(ImplVocabulary.Discipline,ImplVocabulary.extra_vertices),VocabularyExtension.edges(ImplVocabulary.Discipline,ImplVocabulary.extra_edges),ImplShape.Node,ImplShape.Edge,ImplVocabulary.discipline(p))),x,x))

# [proof->req~clafer-mcs-metamodel~1]
law facts_corrected_headmap:
  ({ImplMetadata.corrected(ImplShape.HeadMap{}) == True{} : Bool})

# [proof->req~clafer-mcs-metamodel~1]
law facts_corrected_parentmap:
  ({ImplMetadata.corrected(ImplShape.ParentMap{}) == True{} : Bool})

# [proof->req~clafer-mcs-metamodel~1]
law facts_corrected_drefmap:
  ({ImplMetadata.corrected(ImplShape.DrefMap{}) == True{} : Bool})

# [proof->req~clafer-mcs-metamodel~1]
law facts_corrected_targetmap:
  ({ImplMetadata.corrected(ImplShape.TargetMap{}) == True{} : Bool})

# [proof->req~clafer-mcs-metamodel~1]
law facts_corrected_supers:
  ({ImplMetadata.corrected(ImplShape.SuperS{}) == True{} : Bool})

# [proof->req~clafer-mcs-metamodel~1]
law facts_corrected_superh:
  ({ImplMetadata.corrected(ImplShape.SuperH{}) == True{} : Bool})

# [proof->req~clafer-mcs-metamodel~1]
law facts_corrected_supert:
  ({ImplMetadata.corrected(ImplShape.SuperT{}) == True{} : Bool})

# [proof->req~clafer-mcs-metamodel~1]
law facts_ownership_headclass:
  (({ImplMetadata.is_owned(ImplShape.HeadClass{}) == True{} : Bool} & {ImplMetadata.corrected(ImplShape.HeadClass{}) == False{} : Bool}))

# [proof->req~clafer-mcs-metamodel~1]
law facts_ownership_formulas:
  (({ImplMetadata.is_owned(ImplShape.Formulas{}) == True{} : Bool} & {ImplMetadata.corrected(ImplShape.Formulas{}) == False{} : Bool}))



law candidate_corrected:
  (ImplDeclarations.Entry<Candidate.formula()>)

law candidate_valid:
  (VocabularyFormula.Valid(ImplVocabulary.Symbol(),VocabularyExtension.vertices(ImplVocabulary.Discipline,ImplVocabulary.extra_vertices),VocabularyExtension.edges(ImplVocabulary.Discipline,ImplVocabulary.extra_edges),VocabularyExtension.shape(ImplVocabulary.Discipline,ImplVocabulary.extra_vertices,ImplVocabulary.extra_edges,ImplVocabulary.extra()),ImplShape.Node,ImplShape.Edge,ImplShape.shape(),Candidate.formula()))

law observationfixture_set_args_respects:
  for +f: VocabularyFormula.Code<ImplVocabulary.Symbol(),VocabularyExtension.vertices(ImplVocabulary.Discipline,ImplVocabulary.extra_vertices),VocabularyExtension.edges(ImplVocabulary.Discipline,ImplVocabulary.extra_edges),ImplShape.Node,ImplShape.Edge>
  for +g: VocabularyFormula.Code<ImplVocabulary.Symbol(),VocabularyExtension.vertices(ImplVocabulary.Discipline,ImplVocabulary.extra_vertices),VocabularyExtension.edges(ImplVocabulary.Discipline,ImplVocabulary.extra_edges),ImplShape.Node,ImplShape.Edge>
  for same: VocabularyFormula.Same(ImplVocabulary.Symbol(),VocabularyExtension.vertices(ImplVocabulary.Discipline,ImplVocabulary.extra_vertices),VocabularyExtension.edges(ImplVocabulary.Discipline,ImplVocabulary.extra_edges),ImplShape.Node,ImplShape.Edge,f,g)
  (FactsFn.Same(Unit,Bool,ObservationFixture.set_args_observe(f),ObservationFixture.set_args_observe(g)))

law observationfixture_source_parent_respects:
  for +f: VocabularyFormula.Code<ImplVocabulary.Symbol(),VocabularyExtension.vertices(ImplVocabulary.Discipline,ImplVocabulary.extra_vertices),VocabularyExtension.edges(ImplVocabulary.Discipline,ImplVocabulary.extra_edges),ImplShape.Node,ImplShape.Edge>
  for +g: VocabularyFormula.Code<ImplVocabulary.Symbol(),VocabularyExtension.vertices(ImplVocabulary.Discipline,ImplVocabulary.extra_vertices),VocabularyExtension.edges(ImplVocabulary.Discipline,ImplVocabulary.extra_edges),ImplShape.Node,ImplShape.Edge>
  for same: VocabularyFormula.Same(ImplVocabulary.Symbol(),VocabularyExtension.vertices(ImplVocabulary.Discipline,ImplVocabulary.extra_vertices),VocabularyExtension.edges(ImplVocabulary.Discipline,ImplVocabulary.extra_edges),ImplShape.Node,ImplShape.Edge,f,g)
  (FactsFn.Same(Unit,Bool,ObservationFixture.source_parent_observe(f),ObservationFixture.source_parent_observe(g)))

law negativefixture_one_parent_rejected:
  for member: ImplDeclarations.Entry<NegativeFixture.one_parent()>
  (Empty)

law negativefixture_args_set_rejected:
  for member: ImplDeclarations.Entry<NegativeFixture.args_set()>
  (Empty)

law fixture_nodes_complete:
  for +x: ImplShape.Node
  ({Fixture.contains(IndexingIndex.value(9n,ImplIndexing.node_index(x)),Fixture.nodes_numbers(Fixture.nodes())) == True{} : Bool})

law fixture_nodes_unique:
  ({Fixture.unique(Fixture.nodes_numbers(Fixture.nodes())) == True{} : Bool})

law fixture_edges_complete:
  for +x: ImplShape.Edge
  ({Fixture.contains(IndexingIndex.value(20n,ImplIndexing.edge_index(x)),Fixture.edges_numbers(Fixture.edges())) == True{} : Bool})

law fixture_edges_unique:
  ({Fixture.unique(Fixture.edges_numbers(Fixture.edges())) == True{} : Bool})

law fixture_seven_corrected:
  ({Fixture.corrected_count(Fixture.edges()) == 7n : Nat})

law fixture_declared:
  for +item: ImplDeclarations.Declaration
  (VocabularyDiagram.Declared(ImplVocabulary.Symbol(),VocabularyExtension.vertices(ImplVocabulary.Discipline,ImplVocabulary.extra_vertices),VocabularyExtension.edges(ImplVocabulary.Discipline,ImplVocabulary.extra_edges),VocabularyExtension.shape(ImplVocabulary.Discipline,ImplVocabulary.extra_vertices,ImplVocabulary.extra_edges,ImplVocabulary.extra()),ImplShape.Node,ImplShape.Edge,ImplShape.shape(),ImplDeclarations.declarations, VocabularyFormula.symbol(ImplVocabulary.Symbol(),VocabularyExtension.vertices(ImplVocabulary.Discipline,ImplVocabulary.extra_vertices),VocabularyExtension.edges(ImplVocabulary.Discipline,ImplVocabulary.extra_edges),ImplShape.Node,ImplShape.Edge,ImplDeclarations.declaration(item)), VocabularyFormula.binding(ImplVocabulary.Symbol(),VocabularyExtension.vertices(ImplVocabulary.Discipline,ImplVocabulary.extra_vertices),VocabularyExtension.edges(ImplVocabulary.Discipline,ImplVocabulary.extra_edges),ImplShape.Node,ImplShape.Edge,ImplDeclarations.declaration(item))))

law fixture_parent_corrected:
  (ImplDeclarations.Entry<VocabularyFormula.Formula{Inl{DeclarationsBuiltin.SourceMultiplicity{DeclarationsBuiltin.Range{0n,DeclarationsBuiltin.Finite{1n}}}},DeclarationsArrow.binding(ImplShape.Node,ImplShape.Edge,ImplShape.shape(),ImplShape.ParentMap{})}>)

law fixture_head_name_equal:
  (Name.Same(Fixture.observed_name(ImplShape.HeadClass{}),Fixture.observed_name(ImplShape.HeadMap{})))

law fixture_head_identity_distinct:
  for same: {ImplShape.HeadClass{} == ImplShape.HeadMap{} : ImplShape.Edge}
  (Empty)

law fixture_args_bag:
  ({Fixture.observed_mode(ImplShape.Args{}) == MetadataMetadata.Bag{} : MetadataMetadata.Mode})

law observations:
  ({Comparison.main() == [9n,20n,7n,1n,1n,2n,1n,1n,0n,0n,1n,1n,0n] : List<&2,Nat>})
