import Base
import ./Inputs.bend as ImplInputs
import ../metamodel/Shape.bend as InputsShape
import ../metamodel/Vocabulary.bend as InputsMeta
import ../metamodel/Declarations.bend as InputsDeclarations
import ../metamodel/Metadata.bend as InputsMetaData
import ../vocabulary/Extension.bend as InputsExtension
import ../structure/Name.bend as InputsName
import ../reification/Reserved.bend as InputsReserved
import ../canonical_model/Source.bend as InputsSource
import ../self_inventory/Classifier.bend as InputsClassifier
import ../../DPGraph/referent/Image.bend as InputsImage
import ./Construct.bend as ImplConstruct
import ../reification/Tags.bend as ConstructTags
import ../closed_arity/Model.bend as ConstructClosed
import ../closed_arity/Interpretation.bend as ConstructInterpretation
import ../closed_arity/Projection.bend as ConstructProjection
import ../encoding/Construct.bend as ConstructEncoding
import ../../DPGraph/semantic/Graph.bend as ConstructGraph
import ../../DPGraph/ambient/Vertex.bend as ConstructVertex
import ../../DPGraph/ambient/Arrow.bend as ConstructRawArrow
import ../../DPGraph/semantic_views/Arrow.bend as ConstructArrow
import ../../DPGraph/semantic_views/Binding.bend as ConstructBinding
import ../../DPGraph/restriction/Model.bend as ConstructModel
import ./Reconstruction.bend as ImplReconstruction
import ../local_reconstruction/Representation.bend as ReconstructionLocal
import ../reconstruction/Same.bend as ReconstructionSame
import ./Carriers.bend as ImplCarriers
import ../self_inventory/Arity.bend as CarriersArity
import ../self_inventory/Enumeration.bend as CarriersEnumeration
import ../../DPGraph/semantic/Function.bend as CarriersFn
import ../../DPGraph/semantic_views/Span.bend as CarriersSpan
import ../../DPGraph/signature/Index.bend as CarriersIndex
import ./Counts.bend as ImplCounts
import ../../DPGraph/semantic/Diagram.bend as Diagram
import ../closed_arity/ClosedDefault.bend as ClosedDefault
import ../closed_arity/Construct.bend as ClosedConstruct
import ../closed_arity/Context.bend as Context
import ../closed_arity/Default.bend as Default
import ../disciplines/FiberDescriptor.bend as Descriptor
import ../local_reconstruction/Closed.bend as LocalClosed
import ../local_reconstruction/Decode.bend as Decode
import ../self_inventory/Bank.bend as Bank
import ../structure/Raw.bend as Raw
import ../vocabulary/Formula.bend as Formula
import ./Candidate.bend as Candidate
import ./Fixture.bend as Fixture


# The particular closed metamodel model, exact source map and local reconstruction.
# [proof->req~formalcd-metamodel-self-instance~1]
law inputs_image_valid:
  InputsImage.Valid<Unit,InputsName.Name,Unit,InputsReserved.names(Unit,InputsMetaData.registry()),ImplInputs.image()>

# [proof->req~formalcd-metamodel-self-instance~1]
law inputs_source:
  InputsSource.Inputs<InputsShape.Node,InputsShape.Edge,InputsDeclarations.Declaration,InputsMeta.Symbol(),InputsExtension.vertices(InputsMeta.Discipline,InputsMeta.extra_vertices),InputsExtension.edges(InputsMeta.Discipline,InputsMeta.extra_edges),Unit,Unit,InputsMetaData.registry(),InputsMetaData.code(),ImplInputs.image(),InputsShape.shape(),InputsDeclarations.declaration,InputsClassifier.evaluate,InputsExtension.shape(InputsMeta.Discipline,InputsMeta.extra_vertices,InputsMeta.extra_edges,InputsMeta.extra())>

# [proof->req~formalcd-metamodel-self-instance~1]
law inputs_conditions:
  InputsSource.SourceConditions(InputsShape.Node,InputsShape.Edge,InputsDeclarations.Declaration,InputsMeta.Symbol(),InputsExtension.vertices(InputsMeta.Discipline,InputsMeta.extra_vertices),InputsExtension.edges(InputsMeta.Discipline,InputsMeta.extra_edges),InputsDeclarations.declaration,InputsClassifier.evaluate)

# [proof->req~formalcd-metamodel-self-instance~1]
law construct_whole_model:
  ConstructClosed.IsModel(InputsShape.Node,InputsShape.Edge,InputsDeclarations.Declaration,InputsMeta.Symbol(),InputsExtension.vertices(InputsMeta.Discipline,InputsMeta.extra_vertices),InputsExtension.edges(InputsMeta.Discipline,InputsMeta.extra_edges),Unit,Unit,InputsMetaData.registry(),InputsMetaData.code(),ImplInputs.image(),InputsShape.shape(),InputsDeclarations.declaration,InputsClassifier.evaluate,InputsExtension.shape(InputsMeta.Discipline,InputsMeta.extra_vertices,InputsMeta.extra_edges,InputsMeta.extra()),ImplConstruct.code())

# [proof->req~formalcd-metamodel-self-instance~1]
law construct_self_model:
  ConstructModel.Model<InputsMeta.Symbol(),InputsExtension.vertices(InputsMeta.Discipline,InputsMeta.extra_vertices),InputsExtension.edges(InputsMeta.Discipline,InputsMeta.extra_edges),InputsExtension.shape(InputsMeta.Discipline,InputsMeta.extra_vertices,InputsMeta.extra_edges,InputsMeta.extra()),InputsShape.Node,InputsShape.Edge,ConstructVertex.Code<ConstructTags.Object<InputsShape.Node,InputsShape.Edge,InputsDeclarations.Declaration,InputsMeta.Symbol()>>,ConstructArrow.Code<ConstructTags.Object<InputsShape.Node,InputsShape.Edge,InputsDeclarations.Declaration,InputsMeta.Symbol()>>,InputsShape.shape(),ConstructBinding.shape(ConstructTags.Object<InputsShape.Node,InputsShape.Edge,InputsDeclarations.Declaration,InputsMeta.Symbol()>),InputsDeclarations.declarations,ConstructInterpretation.meaning(ConstructTags.Object<InputsShape.Node,InputsShape.Edge,InputsDeclarations.Declaration,InputsMeta.Symbol()>,Unit,InputsMeta.Symbol(),InputsExtension.vertices(InputsMeta.Discipline,InputsMeta.extra_vertices),InputsExtension.edges(InputsMeta.Discipline,InputsMeta.extra_edges),InputsShape.Node,InputsShape.Edge,InputsExtension.shape(InputsMeta.Discipline,InputsMeta.extra_vertices,InputsMeta.extra_edges,InputsMeta.extra()),InputsShape.shape(),InputsMetaData.registry(),ImplConstruct.context())>

# [proof->req~formalcd-metamodel-self-instance~1]
law construct_model_code:
  ConstructGraph.Same(InputsShape.Node,InputsShape.Edge,ConstructVertex.Code<ConstructTags.Object<InputsShape.Node,InputsShape.Edge,InputsDeclarations.Declaration,InputsMeta.Symbol()>>,ConstructArrow.Code<ConstructTags.Object<InputsShape.Node,InputsShape.Edge,InputsDeclarations.Declaration,InputsMeta.Symbol()>>,ConstructModel.underlying(InputsMeta.Symbol(),InputsExtension.vertices(InputsMeta.Discipline,InputsMeta.extra_vertices),InputsExtension.edges(InputsMeta.Discipline,InputsMeta.extra_edges),InputsExtension.shape(InputsMeta.Discipline,InputsMeta.extra_vertices,InputsMeta.extra_edges,InputsMeta.extra()),InputsShape.Node,InputsShape.Edge,ConstructVertex.Code<ConstructTags.Object<InputsShape.Node,InputsShape.Edge,InputsDeclarations.Declaration,InputsMeta.Symbol()>>,ConstructArrow.Code<ConstructTags.Object<InputsShape.Node,InputsShape.Edge,InputsDeclarations.Declaration,InputsMeta.Symbol()>>,InputsShape.shape(),ConstructBinding.shape(ConstructTags.Object<InputsShape.Node,InputsShape.Edge,InputsDeclarations.Declaration,InputsMeta.Symbol()>),InputsDeclarations.declarations,ConstructInterpretation.meaning(ConstructTags.Object<InputsShape.Node,InputsShape.Edge,InputsDeclarations.Declaration,InputsMeta.Symbol()>,Unit,InputsMeta.Symbol(),InputsExtension.vertices(InputsMeta.Discipline,InputsMeta.extra_vertices),InputsExtension.edges(InputsMeta.Discipline,InputsMeta.extra_edges),InputsShape.Node,InputsShape.Edge,InputsExtension.shape(InputsMeta.Discipline,InputsMeta.extra_vertices,InputsMeta.extra_edges,InputsMeta.extra()),InputsShape.shape(),InputsMetaData.registry(),ImplConstruct.context()),ImplConstruct.self_model()),ImplConstruct.code())

# [proof->req~formalcd-metamodel-self-instance~1]
law construct_raw_encoding:
  ConstructGraph.Same(InputsShape.Node,InputsShape.Edge,ConstructVertex.Code<ConstructTags.Object<InputsShape.Node,InputsShape.Edge,InputsDeclarations.Declaration,InputsMeta.Symbol()>>,ConstructRawArrow.Code<ConstructTags.Object<InputsShape.Node,InputsShape.Edge,InputsDeclarations.Declaration,InputsMeta.Symbol()>>,ConstructProjection.binding(ConstructTags.Object<InputsShape.Node,InputsShape.Edge,InputsDeclarations.Declaration,InputsMeta.Symbol()>,InputsShape.Node,InputsShape.Edge,ImplConstruct.code()),ConstructEncoding.code(InputsShape.Node,InputsShape.Edge,InputsDeclarations.Declaration,InputsMeta.Symbol(),InputsExtension.vertices(InputsMeta.Discipline,InputsMeta.extra_vertices),InputsExtension.edges(InputsMeta.Discipline,InputsMeta.extra_edges),Unit,Unit,InputsMetaData.registry(),InputsMetaData.code(),ImplInputs.image(),InputsShape.shape(),InputsDeclarations.declaration,InputsClassifier.evaluate))

# [proof->req~formalcd-metamodel-self-instance~1]
law reconstruction_valid:
  ReconstructionLocal.Valid(ConstructTags.Object<InputsShape.Node,InputsShape.Edge,InputsDeclarations.Declaration,InputsMeta.Symbol()>,Unit,InputsMeta.Symbol(),InputsExtension.vertices(InputsMeta.Discipline,InputsMeta.extra_vertices),InputsExtension.edges(InputsMeta.Discipline,InputsMeta.extra_edges),InputsShape.Node,InputsShape.Edge,ImplReconstruction.representation())

# [proof->req~formalcd-metamodel-self-instance~1]
law reconstruction_roundtrip:
  ReconstructionSame.Same(InputsMeta.Symbol(),InputsExtension.vertices(InputsMeta.Discipline,InputsMeta.extra_vertices),InputsExtension.edges(InputsMeta.Discipline,InputsMeta.extra_edges),InputsExtension.shape(InputsMeta.Discipline,InputsMeta.extra_vertices,InputsMeta.extra_edges,InputsMeta.extra()),InputsShape.Node,InputsShape.Edge,Unit,ImplReconstruction.decoded(),ImplReconstruction.raw())



# Exact finite presentations of actual self-instance objects and original links.
# [proof->req~formalcd-metamodel-self-instance~1]
law carriers_vertex_action:
  for +n: InputsShape.Node
  (CarriersFn.At(InputsShape.Node,ConstructVertex.Code<ImplCarriers.Universe()>,ConstructGraph.vertex_code(InputsShape.Node,InputsShape.Edge,ConstructVertex.Code<ImplCarriers.Universe()>,ConstructArrow.Code<ImplCarriers.Universe()>,ImplCarriers.encoding()),n,ImplCarriers.vertex(n)))

# [proof->req~formalcd-metamodel-self-instance~1]
law carriers_arrow_action:
  for +e: InputsShape.Edge
  (CarriersFn.At(InputsShape.Edge,ConstructArrow.Code<ImplCarriers.Universe()>,ConstructGraph.edge_code(InputsShape.Node,InputsShape.Edge,ConstructVertex.Code<ImplCarriers.Universe()>,ConstructArrow.Code<ImplCarriers.Universe()>,ImplCarriers.encoding()),e,ImplCarriers.arrow(e)))

# [proof->req~formalcd-metamodel-self-instance~1]
law carriers_args_action:
  (CarriersFn.At(InputsShape.Edge,ConstructArrow.Code<ImplCarriers.Universe()>,ConstructGraph.edge_code(InputsShape.Node,InputsShape.Edge,ConstructVertex.Code<ImplCarriers.Universe()>,ConstructArrow.Code<ImplCarriers.Universe()>,ImplCarriers.encoding()),InputsShape.Args{},ImplCarriers.args_arrow()))

# [proof->req~formalcd-metamodel-self-instance~1]
law carriers_formula_index_formula:
  for +i: CarriersIndex.At(30n)
  ({ImplCarriers.formula_index(ImplCarriers.formula(i)) == i : CarriersIndex.At(30n)})

# [proof->req~formalcd-metamodel-self-instance~1]
law carriers_formula_formula_index:
  for +f: ImplCarriers.FormulaCarrier()
  ({ImplCarriers.formula(ImplCarriers.formula_index(f)) == f : ImplCarriers.FormulaCarrier()})

# [proof->req~formalcd-formula-identity~1]
law carriers_formula_embedding:
  for +d: InputsDeclarations.Declaration
  (CarriersFn.At(ImplCarriers.FormulaCarrier(),ImplCarriers.Universe(),ConstructVertex.embedding(ImplCarriers.Universe(),ImplCarriers.formula_vertex()),ConstructVertex.Box{d},ConstructTags.Formula{d}))

# [proof->req~formalcd-metamodel-self-instance~1]
law carriers_occurrence_from:
  for +h: CarriersEnumeration.Occurrence
  ({ImplCarriers.occurrence(ImplCarriers.from_occurrence(h)) == h : CarriersEnumeration.Occurrence})

# [proof->req~formalcd-metamodel-self-instance~1]
law carriers_from_occurrence_roundtrip:
  for +h: ImplCarriers.ArgumentCarrier()
  ({ImplCarriers.from_occurrence(ImplCarriers.occurrence(h)) == h : ImplCarriers.ArgumentCarrier()})

# [proof->req~formalcd-formula-identity~1]
law carriers_argument_owner:
  for +d: InputsDeclarations.Declaration
  for +a: CarriersArity.Arrows(d)
  (CarriersFn.At(ImplCarriers.ArgumentCarrier(),ImplCarriers.Universe(),CarriersSpan.sources(ImplCarriers.Universe(),ConstructArrow.span(ImplCarriers.Universe(),ImplCarriers.args_arrow())),ImplCarriers.argument(d,a),ConstructTags.Formula{d}))

# [proof->req~formalcd-formula-identity~1]
law carriers_argument_target:
  for +d: InputsDeclarations.Declaration
  for +a: CarriersArity.Arrows(d)
  (CarriersFn.At(ImplCarriers.ArgumentCarrier(),ImplCarriers.Universe(),CarriersSpan.targets(ImplCarriers.Universe(),ConstructArrow.span(ImplCarriers.Universe(),ImplCarriers.args_arrow())),ImplCarriers.argument(d,a),ConstructTags.Arrow{InputsClassifier.evaluate(d,a)}))

# [proof->req~formalcd-formula-identity~1]
law carriers_argument_identity:
  for +h: ImplCarriers.ArgumentCarrier()
  (CarriersFn.At(ImplCarriers.ArgumentCarrier(),ImplCarriers.ArgumentCarrier(),ConstructArrow.realize(ImplCarriers.Universe(),ImplCarriers.args_arrow()),h,h))

# [proof->req~formalcd-metamodel-self-instance~1]
law carriers_so_source:
  for +e: InputsShape.Edge
  (CarriersFn.At(CarriersSpan.Head(ImplCarriers.Universe(),ConstructArrow.span(ImplCarriers.Universe(),ImplCarriers.arrow(InputsShape.So{}))),ImplCarriers.Universe(),CarriersSpan.sources(ImplCarriers.Universe(),ConstructArrow.span(ImplCarriers.Universe(),ImplCarriers.arrow(InputsShape.So{}))),ConstructVertex.Box{ConstructVertex.Box{e}},ConstructTags.Arrow{e}))

# [proof->req~formalcd-metamodel-self-instance~1]
law carriers_so_target:
  for +e: InputsShape.Edge
  (CarriersFn.At(CarriersSpan.Head(ImplCarriers.Universe(),ConstructArrow.span(ImplCarriers.Universe(),ImplCarriers.arrow(InputsShape.So{}))),ImplCarriers.Universe(),CarriersSpan.targets(ImplCarriers.Universe(),ConstructArrow.span(ImplCarriers.Universe(),ImplCarriers.arrow(InputsShape.So{}))),ConstructVertex.Box{ConstructVertex.Box{e}},ConstructTags.Vertex{InputsShape.source(e)}))

# [proof->req~formalcd-metamodel-self-instance~1]
law carriers_ta_source:
  for +e: InputsShape.Edge
  (CarriersFn.At(CarriersSpan.Head(ImplCarriers.Universe(),ConstructArrow.span(ImplCarriers.Universe(),ImplCarriers.arrow(InputsShape.Ta{}))),ImplCarriers.Universe(),CarriersSpan.sources(ImplCarriers.Universe(),ConstructArrow.span(ImplCarriers.Universe(),ImplCarriers.arrow(InputsShape.Ta{}))),ConstructVertex.Box{ConstructVertex.Box{e}},ConstructTags.Arrow{e}))

# [proof->req~formalcd-metamodel-self-instance~1]
law carriers_ta_target:
  for +e: InputsShape.Edge
  (CarriersFn.At(CarriersSpan.Head(ImplCarriers.Universe(),ConstructArrow.span(ImplCarriers.Universe(),ImplCarriers.arrow(InputsShape.Ta{}))),ImplCarriers.Universe(),CarriersSpan.targets(ImplCarriers.Universe(),ConstructArrow.span(ImplCarriers.Universe(),ImplCarriers.arrow(InputsShape.Ta{}))),ConstructVertex.Box{ConstructVertex.Box{e}},ConstructTags.Vertex{InputsShape.target(e)}))

# [proof->req~formalcd-metamodel-self-instance~1]
law carriers_formula_surjective:
  for +f: ImplCarriers.FormulaCarrier()
  (&i: CarriersIndex.At(30n) -> {ImplCarriers.formula(i) == f : ImplCarriers.FormulaCarrier()})

# [proof->req~formalcd-formula-identity~1]
law carriers_formula_injective:
  for +i: CarriersIndex.At(30n)
  for +j: CarriersIndex.At(30n)
  for same: {ImplCarriers.formula(i) == ImplCarriers.formula(j) : ImplCarriers.FormulaCarrier()}
  ({i == j : CarriersIndex.At(30n)})

# [proof->req~formalcd-metamodel-self-instance~1]
law counts_position_from:
  for +p: ImplCounts.Position
  ({ImplCounts.to_position(ImplCounts.from_position(p)) == p : ImplCounts.Position})

# [proof->req~formalcd-metamodel-self-instance~1]
law counts_from_position_roundtrip:
  for +h: ImplCarriers.ArgumentCarrier()
  ({ImplCounts.from_position(ImplCounts.to_position(h)) == h : ImplCarriers.ArgumentCarrier()})

# [proof->req~formalcd-metamodel-self-instance~1]
law counts_position_index_position:
  for +i: CarriersIndex.At(46n)
  ({ImplCounts.position_index(ImplCounts.position(i)) == i : CarriersIndex.At(46n)})

# [proof->req~formalcd-metamodel-self-instance~1]
law counts_position_position_index:
  for +p: ImplCounts.Position
  ({ImplCounts.position(ImplCounts.position_index(p)) == p : ImplCounts.Position})

# [proof->req~formalcd-metamodel-self-instance~1]
law counts_argument_index_argument:
  for +i: CarriersIndex.At(46n)
  ({ImplCounts.argument_index(ImplCounts.argument(i)) == i : CarriersIndex.At(46n)})

# [proof->req~formalcd-metamodel-self-instance~1]
law counts_argument_argument_index:
  for +h: ImplCarriers.ArgumentCarrier()
  ({ImplCounts.argument(ImplCounts.argument_index(h)) == h : ImplCarriers.ArgumentCarrier()})

# [proof->req~formalcd-metamodel-self-instance~1]
law counts_thirty_formulas:
  ({ImplCounts.formula_count() == 30n : Nat})

# [proof->req~formalcd-metamodel-self-instance~1]
law counts_forty_six_arguments:
  ({ImplCounts.argument_count() == 46n : Nat})

# [proof->req~formalcd-metamodel-self-instance~1]
law counts_argument_surjective:
  for +h: ImplCarriers.ArgumentCarrier()
  (&i: CarriersIndex.At(46n) -> {ImplCounts.argument(i) == h : ImplCarriers.ArgumentCarrier()})

# [proof->req~formalcd-formula-identity~1]
law counts_argument_injective:
  for +i: CarriersIndex.At(46n)
  for +j: CarriersIndex.At(46n)
  for same: {ImplCounts.argument(i) == ImplCounts.argument(j) : ImplCarriers.ArgumentCarrier()}
  ({i == j : CarriersIndex.At(46n)})

# [proof->req~formalcd-metamodel-self-instance~1]
law counts_formula_at:
  for +i: CarriersIndex.At(30n)
  ({List.get(&2,ImplCarriers.FormulaCarrier(),ImplCounts.formulas(),CarriersIndex.value(30n,i)) == Some{ImplCarriers.formula(i)} : Maybe<&2,ImplCarriers.FormulaCarrier()>})

# [proof->req~formalcd-metamodel-self-instance~1]
law counts_argument_at:
  for +i: CarriersIndex.At(46n)
  ({List.get(&2,ImplCarriers.ArgumentCarrier(),ImplCounts.arguments(),CarriersIndex.value(46n,i)) == Some{ImplCounts.argument(i)} : Maybe<&2,ImplCarriers.ArgumentCarrier()>})



# Satisfaction of the entire original metamodel under the retained descriptor.
law candidate_model:
  (Candidate.IsModel())

law candidate_admitted:
  (ConstructBinding.Valid(ConstructTags.Object<InputsShape.Node,InputsShape.Edge,InputsDeclarations.Declaration,InputsMeta.Symbol()>,InputsShape.Node,InputsShape.Edge,InputsShape.shape(),ImplConstruct.code()))

law candidate_context_valid_at:
  for +flag:Bool
  (Context.Valid(ConstructTags.Object<InputsShape.Node,InputsShape.Edge,InputsDeclarations.Declaration,InputsMeta.Symbol()>,Unit,InputsMeta.Symbol(),InputsExtension.vertices(InputsMeta.Discipline,InputsMeta.extra_vertices),InputsExtension.edges(InputsMeta.Discipline,InputsMeta.extra_edges),InputsShape.Node,InputsShape.Edge,Candidate.context_at(flag)))

law candidate_context_valid:
  (Context.Valid(ConstructTags.Object<InputsShape.Node,InputsShape.Edge,InputsDeclarations.Declaration,InputsMeta.Symbol()>,Unit,InputsMeta.Symbol(),InputsExtension.vertices(InputsMeta.Discipline,InputsMeta.extra_vertices),InputsExtension.edges(InputsMeta.Discipline,InputsMeta.extra_edges),InputsShape.Node,InputsShape.Edge,Candidate.context()))

law candidate_selected_at:
  for +flag:Bool
  for +f:ConstructVertex.Box<InputsDeclarations.Declaration>
  (CarriersFn.RealizationAt(ConstructVertex.Box<InputsDeclarations.Declaration>,Maybe<&2,Formula.Code<InputsMeta.Symbol(),InputsExtension.vertices(InputsMeta.Discipline,InputsMeta.extra_vertices),InputsExtension.edges(InputsMeta.Discipline,InputsMeta.extra_edges),InputsShape.Node,InputsShape.Edge>>,Descriptor.candidates(ConstructTags.Object<InputsShape.Node,InputsShape.Edge,InputsDeclarations.Declaration,InputsMeta.Symbol()>,InputsMeta.Symbol(),InputsExtension.vertices(InputsMeta.Discipline,InputsMeta.extra_vertices),InputsExtension.edges(InputsMeta.Discipline,InputsMeta.extra_edges),InputsShape.Node,InputsShape.Edge,Context.packet(ConstructTags.Object<InputsShape.Node,InputsShape.Edge,InputsDeclarations.Declaration,InputsMeta.Symbol()>,Unit,InputsMeta.Symbol(),InputsExtension.vertices(InputsMeta.Discipline,InputsMeta.extra_vertices),InputsExtension.edges(InputsMeta.Discipline,InputsMeta.extra_edges),InputsShape.Node,InputsShape.Edge,ImplConstruct.context()),Candidate.descriptor_at(flag)),f))

law fixture_self_model:
  (ConstructModel.Model<InputsMeta.Symbol(),InputsExtension.vertices(InputsMeta.Discipline,InputsMeta.extra_vertices),InputsExtension.edges(InputsMeta.Discipline,InputsMeta.extra_edges),InputsExtension.shape(InputsMeta.Discipline,InputsMeta.extra_vertices,InputsMeta.extra_edges,InputsMeta.extra()),InputsShape.Node,InputsShape.Edge,ConstructVertex.Code<ConstructTags.Object<InputsShape.Node,InputsShape.Edge,InputsDeclarations.Declaration,InputsMeta.Symbol()>>,ConstructArrow.Code<ConstructTags.Object<InputsShape.Node,InputsShape.Edge,InputsDeclarations.Declaration,InputsMeta.Symbol()>>,InputsShape.shape(),ConstructBinding.shape(ConstructTags.Object<InputsShape.Node,InputsShape.Edge,InputsDeclarations.Declaration,InputsMeta.Symbol()>),InputsDeclarations.declarations,ConstructInterpretation.meaning(ConstructTags.Object<InputsShape.Node,InputsShape.Edge,InputsDeclarations.Declaration,InputsMeta.Symbol()>,Unit,InputsMeta.Symbol(),InputsExtension.vertices(InputsMeta.Discipline,InputsMeta.extra_vertices),InputsExtension.edges(InputsMeta.Discipline,InputsMeta.extra_edges),InputsShape.Node,InputsShape.Edge,InputsExtension.shape(InputsMeta.Discipline,InputsMeta.extra_vertices,InputsMeta.extra_edges,InputsMeta.extra()),InputsShape.shape(),InputsMetaData.registry(),ImplConstruct.context())>)

law fixture_reconstruction:
  (ReconstructionSame.Same(InputsMeta.Symbol(),InputsExtension.vertices(InputsMeta.Discipline,InputsMeta.extra_vertices),InputsExtension.edges(InputsMeta.Discipline,InputsMeta.extra_edges),InputsExtension.shape(InputsMeta.Discipline,InputsMeta.extra_vertices,InputsMeta.extra_edges,InputsMeta.extra()),InputsShape.Node,InputsShape.Edge,Unit,ImplReconstruction.decoded(),ImplReconstruction.raw()))
