import Base
import ./Inputs.bend as Inputs
import ../metamodel/Shape.bend as Shape
import ../metamodel/Metadata.bend as MetaData
import ../metamodel/Vocabulary.bend as Meta
import ../metamodel/Declarations.bend as Declarations
import ../vocabulary/Extension.bend as Extension
import ../closed_arity/Default.bend as Default
import ../reification/Extents.bend as Extents
import ../reification/Tags.bend as Tags
import ../self_inventory/Arity.bend as Arity
import ../self_inventory/ArityLaws.bend as ArityLaws
import ../self_inventory/Declarations.bend as Inventory
import ../self_inventory/Enumeration.bend as Enumeration
import ../self_inventory/Classifier.bend as Classifier
import ../../DPGraph/semantic/Function.bend as Fn
import ../../DPGraph/semantic/Graph.bend as Graph
import ../../DPGraph/semantic_views/Arrow.bend as Arrow
import ../../DPGraph/semantic_views/Span.bend as Span
import ../../DPGraph/ambient/Arrow.bend as RawArrow
import ../../DPGraph/ambient/Vertex.bend as Vertex
import ../../DPGraph/family/Dependent.bend as Dependent
import ../../DPGraph/signature/Index.bend as Index

# SoSyM section 6.1.3 Figure 21c, Appendix 2 Definitions 8-10.
# These are the actual carriers of the fixed default self-encoding. All finite
# inventory statements below concern this particular metamodel only.

def Universe() -> Data:
  Tags.Object<Shape.Node,Shape.Edge,Declarations.Declaration,Meta.Symbol()>

# [impl->req~formalcd-metamodel-self-instance~1]
def encoding() -> Graph.Code<Shape.Node,Shape.Edge,Vertex.Code<Universe()>,Arrow.Code<Universe()>>:
  Default.code(Shape.Node,Shape.Edge,Declarations.Declaration,Meta.Symbol(),Extension.vertices(Meta.Discipline,Meta.extra_vertices),Extension.edges(Meta.Discipline,Meta.extra_edges),Unit,Unit,MetaData.registry(),MetaData.code(),Inputs.image(),Shape.shape(),Declarations.declaration,Classifier.evaluate)

def vertex(n: Shape.Node) -> Vertex.Code<Universe()>:
  Extents.vertex(Shape.Node,Shape.Edge,Declarations.Declaration,Meta.Symbol(),Unit,Unit,MetaData.registry(),MetaData.code(),Inputs.image(),n)

def arrow(e: Shape.Edge) -> Arrow.Code<Universe()>:
  Default.arrow(Shape.Node,Shape.Edge,Declarations.Declaration,Meta.Symbol(),Extension.vertices(Meta.Discipline,Meta.extra_vertices),Extension.edges(Meta.Discipline,Meta.extra_edges),Unit,Unit,MetaData.registry(),MetaData.code(),Inputs.image(),Shape.shape(),Declarations.declaration,Classifier.evaluate,e)

# [proof->req~formalcd-metamodel-self-instance~1]
def vertex_action(+n: Shape.Node) -> Fn.At(Shape.Node,Vertex.Code<Universe()>,Graph.vertex_code(Shape.Node,Shape.Edge,Vertex.Code<Universe()>,Arrow.Code<Universe()>,encoding()),n,vertex(n)):
  {==}

# [proof->req~formalcd-metamodel-self-instance~1]
def arrow_action(+e: Shape.Edge) -> Fn.At(Shape.Edge,Arrow.Code<Universe()>,Graph.edge_code(Shape.Node,Shape.Edge,Vertex.Code<Universe()>,Arrow.Code<Universe()>,encoding()),e,arrow(e)):
  {==}

def formula_vertex() -> Vertex.Code<Universe()>:
  vertex(Shape.Formula{})

def FormulaCarrier() -> Data:
  Vertex.Carrier(Universe(),formula_vertex())

def args_arrow() -> Arrow.Code<Universe()>:
  Default.args(Shape.Node,Shape.Edge,Declarations.Declaration,Meta.Symbol(),Arity.Arrows,Classifier.evaluate)

# [proof->req~formalcd-metamodel-self-instance~1]
def args_action() -> Fn.At(Shape.Edge,Arrow.Code<Universe()>,Graph.edge_code(Shape.Node,Shape.Edge,Vertex.Code<Universe()>,Arrow.Code<Universe()>,encoding()),Shape.Args{},args_arrow()):
  {==}

def ArgumentCarrier() -> Data:
  Span.Head(Universe(),Arrow.span(Universe(),args_arrow()))

def formula(i: Index.At(30n)) -> FormulaCarrier():
  Vertex.Box{Inventory.declaration(i)}

def formula_index(f: FormulaCarrier()) -> Index.At(30n):
  Inventory.index(Vertex.unbox(Declarations.Declaration,f))

# [proof->req~formalcd-metamodel-self-instance~1]
def formula_index_formula(+i: Index.At(30n)) -> {formula_index(formula(i)) == i : Index.At(30n)}:
  Inventory.index_declaration(i)

# [proof->req~formalcd-metamodel-self-instance~1]
def formula_formula_index(+f: FormulaCarrier()) -> {formula(formula_index(f)) == f : FormulaCarrier()}:
  match f:
    case Vertex.Box{d}:
      Equal.cong(Declarations.Declaration,FormulaCarrier(),d => Vertex.Box{d},Inventory.declaration(Inventory.index(d)),d,Inventory.declaration_index(d))

# [proof->req~formalcd-formula-identity~1]
def formula_embedding(+d: Declarations.Declaration) -> Fn.At(FormulaCarrier(),Universe(),Vertex.embedding(Universe(),formula_vertex()),Vertex.Box{d},Tags.Formula{d}):
  {==}

# The original dependent pair is the designated semantic head, not its target.
# [impl->req~formalcd-formula-identity~1]
def argument(+d: Declarations.Declaration,a: Arity.Arrows(d)) -> ArgumentCarrier():
  Vertex.Box{Dependent.Head{d,a}}

def occurrence(h: ArgumentCarrier()) -> Enumeration.Occurrence:
  match h:
    case Vertex.Box{Dependent.Head{d,a}}: Enumeration.Occurrence{d,a}

def from_occurrence(h: Enumeration.Occurrence) -> ArgumentCarrier():
  match h:
    case Enumeration.Occurrence{d,a}: argument(d,a)

# [proof->req~formalcd-metamodel-self-instance~1]
def occurrence_from(+h: Enumeration.Occurrence) -> {occurrence(from_occurrence(h)) == h : Enumeration.Occurrence}:
  match h:
    case Enumeration.Occurrence{d,a}: {==}

# [proof->req~formalcd-metamodel-self-instance~1]
def from_occurrence_roundtrip(+h: ArgumentCarrier()) -> {from_occurrence(occurrence(h)) == h : ArgumentCarrier()}:
  match h:
    case Vertex.Box{Dependent.Head{d,a}}: {==}

# [proof->req~formalcd-formula-identity~1]
def argument_owner(+d: Declarations.Declaration,+a: Arity.Arrows(d)) -> Fn.At(ArgumentCarrier(),Universe(),Span.sources(Universe(),Arrow.span(Universe(),args_arrow())),argument(d,a),Tags.Formula{d}):
  {==}

# [proof->req~formalcd-formula-identity~1]
def argument_target(+d: Declarations.Declaration,+a: Arity.Arrows(d)) -> Fn.At(ArgumentCarrier(),Universe(),Span.targets(Universe(),Arrow.span(Universe(),args_arrow())),argument(d,a),Tags.Arrow{Classifier.evaluate(d,a)}):
  {==}

def identity_at(-H: Data,+h: H) -> Fn.At(H,H,Fn.identity(H),h,h):
  {==}

# The fixed support realization is the identity on these original occurrences.
def args_identity(-V:Data,-E:Data,-F:Data,-S:Data,-I:@f:F -> Data,-eval:@f:F -> I(f) -> E,+h:Vertex.Box<Dependent.Head<F,I>>) ->
    Fn.At(Vertex.Box<Dependent.Head<F,I>>,Vertex.Box<Dependent.Head<F,I>>,Arrow.realize(Tags.Object<V,E,F,S>,Default.args(V,E,F,S,I,eval)),h,h):
  {==}

# [proof->req~formalcd-formula-identity~1]
def argument_identity(+h: ArgumentCarrier()) -> Fn.At(ArgumentCarrier(),ArgumentCarrier(),Arrow.realize(Universe(),args_arrow()),h,h):
  args_identity(Shape.Node,Shape.Edge,Declarations.Declaration,Meta.Symbol(),Arity.Arrows,Classifier.evaluate,h)

# [proof->req~formalcd-metamodel-self-instance~1]
def so_source(+e: Shape.Edge) -> Fn.At(Span.Head(Universe(),Arrow.span(Universe(),arrow(Shape.So{}))),Universe(),Span.sources(Universe(),Arrow.span(Universe(),arrow(Shape.So{}))),Vertex.Box{Vertex.Box{e}},Tags.Arrow{e}):
  {==}

# [proof->req~formalcd-metamodel-self-instance~1]
def so_target(+e: Shape.Edge) -> Fn.At(Span.Head(Universe(),Arrow.span(Universe(),arrow(Shape.So{}))),Universe(),Span.targets(Universe(),Arrow.span(Universe(),arrow(Shape.So{}))),Vertex.Box{Vertex.Box{e}},Tags.Vertex{Shape.source(e)}):
  {==}

# [proof->req~formalcd-metamodel-self-instance~1]
def ta_source(+e: Shape.Edge) -> Fn.At(Span.Head(Universe(),Arrow.span(Universe(),arrow(Shape.Ta{}))),Universe(),Span.sources(Universe(),Arrow.span(Universe(),arrow(Shape.Ta{}))),Vertex.Box{Vertex.Box{e}},Tags.Arrow{e}):
  {==}

# [proof->req~formalcd-metamodel-self-instance~1]
def ta_target(+e: Shape.Edge) -> Fn.At(Span.Head(Universe(),Arrow.span(Universe(),arrow(Shape.Ta{}))),Universe(),Span.targets(Universe(),Arrow.span(Universe(),arrow(Shape.Ta{}))),Vertex.Box{Vertex.Box{e}},Tags.Vertex{Shape.target(e)}):
  {==}

# [proof->req~formalcd-metamodel-self-instance~1]
def formula_surjective(+f: FormulaCarrier()) -> &i: Index.At(30n) -> {formula(i) == f : FormulaCarrier()}:
  (formula_index(f),formula_formula_index(f))

# [proof->req~formalcd-formula-identity~1]
def formula_injective(+i: Index.At(30n),+j: Index.At(30n),same: {formula(i) == formula(j) : FormulaCarrier()}) -> {i == j : Index.At(30n)}:
  Equal.trans(Index.At(30n),i,formula_index(formula(j)),j,
    Equal.trans(Index.At(30n),i,formula_index(formula(i)),formula_index(formula(j)),
      Equal.sym(Index.At(30n),formula_index(formula(i)),i,formula_index_formula(i)),
      Equal.cong(FormulaCarrier(),Index.At(30n),formula_index,formula(i),formula(j),same)),
    formula_index_formula(j))
