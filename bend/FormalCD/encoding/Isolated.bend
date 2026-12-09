import Base
import ./Admission.bend as Admission
import ./Construct.bend as Construct
import ./Observation.bend as Observation
import ./Predefined.bend as Predefined
import ../reification/Candidate.bend as Registry
import ../reification/Fixture.bend as RegistryProof
import ../reification/EmptyBank.bend as EmptyBank
import ../reification/Tags.bend as Tags
import ../reification/Subset.bend as Subset
import ../reification/Classification.bend as Classification
import ../realization/Bank.bend as Bank
import ../realization/Arguments.bend as Original
import ../structure/Metadata.bend as Metadata
import ../structure/Name.bend as Name
import ../vocabulary/Formula.bend as Formula
import ../metamodel/Shape.bend as Shape
import ../../DPGraph/signature/Vocabulary.bend as Symbol
import ../../DPGraph/signature/Arity.bend as Arity
import ../../DPGraph/semantic/Function.bend as Fn
import ../../DPGraph/semantic/Graph.bend as Graph
import ../../DPGraph/semantic/Fixture.bend as Logic
import ../../DPGraph/ambient/Binding.bend as Binding
import ../../DPGraph/ambient/Arrow.bend as Arrow
import ../../DPGraph/ambient/Vertex.bend as Vertex
import ../../DPGraph/referent/Image.bend as Image
import ../../DPGraph/family/Dependent.bend as Dependent

def empty(-T: Type, x: Empty) -> T:
  match x:

def shape() -> Graph.Shape<Unit,Empty>:
  Graph.Shape{Fn.Code{empty(Unit)},Fn.Code{empty(Unit)}}

def shape_valid() -> Graph.ShapeValid(Unit,Empty,shape()):
  (e => empty(Fn.RealizationAt(Empty,Unit,Fn.Code{empty(Unit)},e),e),
   e => empty(Fn.RealizationAt(Empty,Unit,Fn.Code{empty(Unit)},e),e))

def metadata() -> Metadata.Code<Unit,Empty,Bool>:
  Metadata.Code{Fn.Code{v => Name.Name{"Reserved",{==}}},Fn.Code{empty(Name.Name)},
    Fn.Code{v => Metadata.Predefined{False{}}},Fn.Code{empty(Metadata.Mode)}}

def metadata_live() -> Metadata.Live(Unit,Empty,Bool,metadata()):
  ((v => (Name.Name{"Reserved",{==}},{==}),e => empty(Fn.RealizationAt(Empty,Name.Name,Fn.Code{empty(Name.Name)},e),e)),
   (v => (Metadata.Predefined{False{}},{==}),e => empty(Fn.RealizationAt(Empty,Metadata.Mode,Fn.Code{empty(Metadata.Mode)},e),e)))

def impossible_user(proof: {Metadata.Predefined{False{}} == Metadata.NoPredefined{} : Metadata.Annotation<Bool>}) -> Empty:
  Logic.false_true(Equal.sym(Bool,True{},False{},Equal.cong(Metadata.Annotation<Bool>,Bool,Classification.annotated(Bool),Metadata.Predefined{False{}},Metadata.NoPredefined{},proof)))

# [proof->req~formalcd-naming~1]
def naming() -> Metadata.Naming<Unit,Empty,Bool,Registry.registry(),metadata()>:
  Metadata.Naming{v => i => h => {==},v => h => i => same => impossible_user(h),
    v => w => i => h => k => Registry.unit_equal(v,w),
    e => h => empty(Metadata.InclusionNameAt(Unit,Empty,Bool,metadata(),e),e)}

def decode(f: Empty) -> Formula.Code<Symbol.Symbol,Arity.vertices,Arity.edges,Unit,Empty>:
  EmptyBank.decode(Symbol.Symbol,Arity.vertices,Arity.edges,Unit,Empty,f)

def evaluate(f: Empty, i: Arity.edges(Formula.symbol(Symbol.Symbol,Arity.vertices,Arity.edges,Unit,Empty,decode(f)))) -> Empty:
  f

def arguments() -> Original.Exact<Empty,Symbol.Symbol,Arity.vertices,Arity.edges,Unit,Empty,decode,evaluate>:
  Original.Exact{f => i => (evaluate(f,i),{==}),f => i => empty(Fn.At(Arity.edges(Formula.symbol(Symbol.Symbol,Arity.vertices,Arity.edges,Unit,Empty,decode(f))),Empty,
    Graph.edge_code(Arity.vertices(Formula.symbol(Symbol.Symbol,Arity.vertices,Arity.edges,Unit,Empty,decode(f))),Arity.edges(Formula.symbol(Symbol.Symbol,Arity.vertices,Arity.edges,Unit,Empty,decode(f))),Unit,Empty,Formula.binding(Symbol.Symbol,Arity.vertices,Arity.edges,Unit,Empty,decode(f))),i,evaluate(f,i)),f)}

def inputs() -> Admission.Inputs<Unit,Empty,Empty,Symbol.Symbol,Arity.vertices,Arity.edges,Bool,Unit,
    Registry.registry(),metadata(),Registry.image(),shape(),decode,evaluate>:
  Admission.Inputs{RegistryProof.exact_image(),RegistryProof.exact_image(),RegistryProof.exact_image(),metadata_live(),shape_valid(),
    f => empty(&c: Formula.Code<Symbol.Symbol,Arity.vertices,Arity.edges,Unit,Empty> -> {c == decode(f) : Formula.Code<Symbol.Symbol,Arity.vertices,Arity.edges,Unit,Empty>},f),arguments()}

# [proof->req~formalcd-realization-boundaries~1]
def bank() -> Bank.Exact<Empty,Symbol.Symbol,Arity.vertices,Arity.edges,Arity.shape,Unit,Empty,shape(),decode,EmptyBank.member(Symbol.Symbol,Arity.vertices,Arity.edges,Unit,Empty)>:
  Bank.Exact{f => empty(&c: Formula.Code<Symbol.Symbol,Arity.vertices,Arity.edges,Unit,Empty> -> {c == decode(f) : Formula.Code<Symbol.Symbol,Arity.vertices,Arity.edges,Unit,Empty>},f),
    f => empty(Formula.Valid(Symbol.Symbol,Arity.vertices,Arity.edges,Arity.shape,Unit,Empty,shape(),decode(f)) & Empty,f),
    c => valid => absent => empty(&f: Empty -> Formula.Same(Symbol.Symbol,Arity.vertices,Arity.edges,Unit,Empty,decode(f),c),absent),
    f => g => same => empty({f == g : Empty},f)}

# All nodes are admitted even though the source has no arrows or declarations.
# [proof->req~formalcd-realization-boundaries~1]
def binding() -> Binding.Binding<Tags.Object<Unit,Empty,Empty,Symbol.Symbol>,Shape.Node,Shape.Edge,Shape.shape()>:
  Admission.binding(Unit,Empty,Empty,Symbol.Symbol,Arity.vertices,Arity.edges,Bool,Unit,
    Registry.registry(),metadata(),Registry.image(),shape(),decode,evaluate,RegistryProof.exact_image(),inputs())

def arrow(e: Shape.Edge) -> Arrow.Code<Tags.Object<Unit,Empty,Empty,Symbol.Symbol>>:
  Construct.arrow(Unit,Empty,Empty,Symbol.Symbol,Arity.vertices,Arity.edges,Bool,Unit,
    Registry.registry(),metadata(),Registry.image(),shape(),decode,evaluate,e)

def endpoint(+e: Shape.Edge, +h: Arrow.Head(Tags.Object<Unit,Empty,Empty,Symbol.Symbol>,arrow(e))) -> Tags.Object<Unit,Empty,Empty,Symbol.Symbol>:
  Observation.target(Tags.Object<Unit,Empty,Empty,Symbol.Symbol>,arrow(e),h,
    Admission.arrow_valid(Unit,Empty,Empty,Symbol.Symbol,Arity.vertices,Arity.edges,Bool,Unit,
      Registry.registry(),metadata(),Registry.image(),shape(),decode,evaluate,inputs(),e))

# [proof->req~formalcd-naming~1]
def canonical_name() -> Predefined.Canonical(Unit,Empty,Bool,Unit,metadata(),Registry.image(),Unit{},{==}):
  Predefined.canonical_at(Unit,Empty,Bool,Unit,Registry.registry(),metadata(),Registry.image(),naming(),Unit{},False{},{==},Image.Factors{{==},{==}},{==})

# [proof->req~formalcd-metamodel-realization~1]
def name_target() -> {endpoint(Shape.PredefName{},Vertex.Box{Vertex.Box{Subset.Member{Unit{},{==}}}}) == Tags.TextValue{Name.Name{"Reserved",{==}}} : Tags.Object<Unit,Empty,Empty,Symbol.Symbol>}:
  {==}

# [proof->req~formalcd-metamodel-realization~1]
def singleton_target() -> {endpoint(Shape.SingIn{},Vertex.Box{Vertex.Box{Subset.Member{Unit{},{==}}}}) == Tags.Vertex{Unit{}} : Tags.Object<Unit,Empty,Empty,Symbol.Symbol>}:
  {==}

# [proof->req~formalcd-realization-boundaries~1]
def empty_arguments(h: Arrow.Head(Tags.Object<Unit,Empty,Empty,Symbol.Symbol>,arrow(Shape.Args{}))) -> Empty:
  match h:
    case Vertex.Box{Dependent.Head{f,i}}: f

def observations() -> List<&2,Nat>:
  [Observation.number(String.eq(Name.text(Tags.read_text(Unit,Empty,Empty,Symbol.Symbol,Name.Name{"",{==}},
     endpoint(Shape.PredefName{},Vertex.Box{Vertex.Box{Subset.Member{Unit{},{==}}}}))),"Reserved")),
   Observation.number(Tags.is_vertex(Unit,Empty,Empty,Symbol.Symbol,
     endpoint(Shape.SingIn{},Vertex.Box{Vertex.Box{Subset.Member{Unit{},{==}}}})))]
