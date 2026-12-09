import Base
import ./Carriers.bend as ImplCarriers
import ../metamodel/Shape.bend as CarriersShape
import ../metamodel/Declarations.bend as CarriersDeclarations
import ../reification/Tags.bend as CarriersTags
import ../self_inventory/Arity.bend as CarriersArity
import ../self_inventory/Enumeration.bend as CarriersEnumeration
import ../self_inventory/Classifier.bend as CarriersClassifier
import ../../DPGraph/semantic/Function.bend as CarriersFn
import ../../DPGraph/semantic/Graph.bend as CarriersGraph
import ../../DPGraph/semantic_views/Arrow.bend as CarriersArrow
import ../../DPGraph/semantic_views/Span.bend as CarriersSpan
import ../../DPGraph/ambient/Vertex.bend as CarriersVertex
import ../../DPGraph/signature/Index.bend as CarriersIndex
import ./Counts.bend as ImplCounts
import ./Carriers.bend as CountsCarriers
import ../../DPGraph/signature/Index.bend as CountsIndex

# Exact finite presentations of actual self-instance objects and original links.
# [proof->req~formalcd-metamodel-self-instance~1]
law carriers_vertex_action:
  for +n: CarriersShape.Node
  (CarriersFn.At(CarriersShape.Node,CarriersVertex.Code<ImplCarriers.Universe()>,CarriersGraph.vertex_code(CarriersShape.Node,CarriersShape.Edge,CarriersVertex.Code<ImplCarriers.Universe()>,CarriersArrow.Code<ImplCarriers.Universe()>,ImplCarriers.encoding()),n,ImplCarriers.vertex(n)))

# [proof->req~formalcd-metamodel-self-instance~1]
law carriers_arrow_action:
  for +e: CarriersShape.Edge
  (CarriersFn.At(CarriersShape.Edge,CarriersArrow.Code<ImplCarriers.Universe()>,CarriersGraph.edge_code(CarriersShape.Node,CarriersShape.Edge,CarriersVertex.Code<ImplCarriers.Universe()>,CarriersArrow.Code<ImplCarriers.Universe()>,ImplCarriers.encoding()),e,ImplCarriers.arrow(e)))

# [proof->req~formalcd-metamodel-self-instance~1]
law carriers_args_action:
  (CarriersFn.At(CarriersShape.Edge,CarriersArrow.Code<ImplCarriers.Universe()>,CarriersGraph.edge_code(CarriersShape.Node,CarriersShape.Edge,CarriersVertex.Code<ImplCarriers.Universe()>,CarriersArrow.Code<ImplCarriers.Universe()>,ImplCarriers.encoding()),CarriersShape.Args{},ImplCarriers.args_arrow()))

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
  for +d: CarriersDeclarations.Declaration
  (CarriersFn.At(ImplCarriers.FormulaCarrier(),ImplCarriers.Universe(),CarriersVertex.embedding(ImplCarriers.Universe(),ImplCarriers.formula_vertex()),CarriersVertex.Box{d},CarriersTags.Formula{d}))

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
  for +d: CarriersDeclarations.Declaration
  for +a: CarriersArity.Arrows(d)
  (CarriersFn.At(ImplCarriers.ArgumentCarrier(),ImplCarriers.Universe(),CarriersSpan.sources(ImplCarriers.Universe(),CarriersArrow.span(ImplCarriers.Universe(),ImplCarriers.args_arrow())),ImplCarriers.argument(d,a),CarriersTags.Formula{d}))

# [proof->req~formalcd-formula-identity~1]
law carriers_argument_target:
  for +d: CarriersDeclarations.Declaration
  for +a: CarriersArity.Arrows(d)
  (CarriersFn.At(ImplCarriers.ArgumentCarrier(),ImplCarriers.Universe(),CarriersSpan.targets(ImplCarriers.Universe(),CarriersArrow.span(ImplCarriers.Universe(),ImplCarriers.args_arrow())),ImplCarriers.argument(d,a),CarriersTags.Arrow{CarriersClassifier.evaluate(d,a)}))

# [proof->req~formalcd-formula-identity~1]
law carriers_argument_identity:
  for +h: ImplCarriers.ArgumentCarrier()
  (CarriersFn.At(ImplCarriers.ArgumentCarrier(),ImplCarriers.ArgumentCarrier(),CarriersArrow.realize(ImplCarriers.Universe(),ImplCarriers.args_arrow()),h,h))

# [proof->req~formalcd-metamodel-self-instance~1]
law carriers_so_source:
  for +e: CarriersShape.Edge
  (CarriersFn.At(CarriersSpan.Head(ImplCarriers.Universe(),CarriersArrow.span(ImplCarriers.Universe(),ImplCarriers.arrow(CarriersShape.So{}))),ImplCarriers.Universe(),CarriersSpan.sources(ImplCarriers.Universe(),CarriersArrow.span(ImplCarriers.Universe(),ImplCarriers.arrow(CarriersShape.So{}))),CarriersVertex.Box{CarriersVertex.Box{e}},CarriersTags.Arrow{e}))

# [proof->req~formalcd-metamodel-self-instance~1]
law carriers_so_target:
  for +e: CarriersShape.Edge
  (CarriersFn.At(CarriersSpan.Head(ImplCarriers.Universe(),CarriersArrow.span(ImplCarriers.Universe(),ImplCarriers.arrow(CarriersShape.So{}))),ImplCarriers.Universe(),CarriersSpan.targets(ImplCarriers.Universe(),CarriersArrow.span(ImplCarriers.Universe(),ImplCarriers.arrow(CarriersShape.So{}))),CarriersVertex.Box{CarriersVertex.Box{e}},CarriersTags.Vertex{CarriersShape.source(e)}))

# [proof->req~formalcd-metamodel-self-instance~1]
law carriers_ta_source:
  for +e: CarriersShape.Edge
  (CarriersFn.At(CarriersSpan.Head(ImplCarriers.Universe(),CarriersArrow.span(ImplCarriers.Universe(),ImplCarriers.arrow(CarriersShape.Ta{}))),ImplCarriers.Universe(),CarriersSpan.sources(ImplCarriers.Universe(),CarriersArrow.span(ImplCarriers.Universe(),ImplCarriers.arrow(CarriersShape.Ta{}))),CarriersVertex.Box{CarriersVertex.Box{e}},CarriersTags.Arrow{e}))

# [proof->req~formalcd-metamodel-self-instance~1]
law carriers_ta_target:
  for +e: CarriersShape.Edge
  (CarriersFn.At(CarriersSpan.Head(ImplCarriers.Universe(),CarriersArrow.span(ImplCarriers.Universe(),ImplCarriers.arrow(CarriersShape.Ta{}))),ImplCarriers.Universe(),CarriersSpan.targets(ImplCarriers.Universe(),CarriersArrow.span(ImplCarriers.Universe(),ImplCarriers.arrow(CarriersShape.Ta{}))),CarriersVertex.Box{CarriersVertex.Box{e}},CarriersTags.Vertex{CarriersShape.target(e)}))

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
  for +h: CountsCarriers.ArgumentCarrier()
  ({ImplCounts.from_position(ImplCounts.to_position(h)) == h : CountsCarriers.ArgumentCarrier()})

# [proof->req~formalcd-metamodel-self-instance~1]
law counts_position_index_position:
  for +i: CountsIndex.At(46n)
  ({ImplCounts.position_index(ImplCounts.position(i)) == i : CountsIndex.At(46n)})

# [proof->req~formalcd-metamodel-self-instance~1]
law counts_position_position_index:
  for +p: ImplCounts.Position
  ({ImplCounts.position(ImplCounts.position_index(p)) == p : ImplCounts.Position})

# [proof->req~formalcd-metamodel-self-instance~1]
law counts_argument_index_argument:
  for +i: CountsIndex.At(46n)
  ({ImplCounts.argument_index(ImplCounts.argument(i)) == i : CountsIndex.At(46n)})

# [proof->req~formalcd-metamodel-self-instance~1]
law counts_argument_argument_index:
  for +h: CountsCarriers.ArgumentCarrier()
  ({ImplCounts.argument(ImplCounts.argument_index(h)) == h : CountsCarriers.ArgumentCarrier()})

# [proof->req~formalcd-metamodel-self-instance~1]
law counts_thirty_formulas:
  ({ImplCounts.formula_count() == 30n : Nat})

# [proof->req~formalcd-metamodel-self-instance~1]
law counts_forty_six_arguments:
  ({ImplCounts.argument_count() == 46n : Nat})

# [proof->req~formalcd-metamodel-self-instance~1]
law counts_argument_surjective:
  for +h: CountsCarriers.ArgumentCarrier()
  (&i: CountsIndex.At(46n) -> {ImplCounts.argument(i) == h : CountsCarriers.ArgumentCarrier()})

# [proof->req~formalcd-formula-identity~1]
law counts_argument_injective:
  for +i: CountsIndex.At(46n)
  for +j: CountsIndex.At(46n)
  for same: {ImplCounts.argument(i) == ImplCounts.argument(j) : CountsCarriers.ArgumentCarrier()}
  ({i == j : CountsIndex.At(46n)})

# [proof->req~formalcd-metamodel-self-instance~1]
law counts_formula_at:
  for +i: CountsIndex.At(30n)
  ({List.get(&2,CountsCarriers.FormulaCarrier(),ImplCounts.formulas(),CountsIndex.value(30n,i)) == Some{CountsCarriers.formula(i)} : Maybe<&2,CountsCarriers.FormulaCarrier()>})

# [proof->req~formalcd-metamodel-self-instance~1]
law counts_argument_at:
  for +i: CountsIndex.At(46n)
  ({List.get(&2,CountsCarriers.ArgumentCarrier(),ImplCounts.arguments(),CountsIndex.value(46n,i)) == Some{ImplCounts.argument(i)} : Maybe<&2,CountsCarriers.ArgumentCarrier()>})
