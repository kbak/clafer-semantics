import Base
import ../encoding/Admission.bend as Admission
import ../encoding/Construct.bend as Encoding
import ../encoding/Isolated.bend as Isolated
import ../reification/Candidate.bend as Registry
import ../reification/Fixture.bend as RegistryProof
import ../reification/EmptyBank.bend as EmptyBank
import ../reification/Tags.bend as Tags
import ../reification/Classification.bend as Classification
import ../realization/Arguments.bend as Arguments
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
import ../../DPGraph/referent/Image.bend as Image

# Distinct singleton and primitive identifiers are both realized with one name.
def metadata() -> Metadata.Code<Bool,Empty,Bool>:
  Metadata.Code{Fn.Code{v => Name.Name{"Reserved",{==}}},Fn.Code{Isolated.empty(Name.Name)},
    Fn.Code{v => Metadata.Predefined{v}},Fn.Code{Isolated.empty(Metadata.Mode)}}

def annotations() -> Fn.Realizes(Bool,Metadata.Annotation<Bool>,Metadata.annotations(Bool,Empty,Bool,metadata())):
  v => (Metadata.Predefined{v},{==})

def classes() -> Fn.Realizes(Bool,Name.Name,Metadata.class_names(Bool,Empty,Bool,metadata())):
  v => (Name.Name{"Reserved",{==}},{==})

def modes() -> Fn.Realizes(Empty,Metadata.Mode,Metadata.modes(Bool,Empty,Bool,metadata())):
  e => Isolated.empty(Fn.RealizationAt(Empty,Metadata.Mode,Fn.Code{Isolated.empty(Metadata.Mode)},e),e)

def metadata_live() -> Metadata.Live(Bool,Empty,Bool,metadata()):
  ((classes(),e => Isolated.empty(Fn.RealizationAt(Empty,Name.Name,Fn.Code{Isolated.empty(Name.Name)},e),e)),(annotations(),modes()))

def recover(a: Metadata.Annotation<Bool>) -> Bool:
  match a:
    case Metadata.NoPredefined{}: False{}
    case Metadata.Predefined{i}: i

def impossible_user(+v: Bool, h: {Metadata.Predefined{v} == Metadata.NoPredefined{} : Metadata.Annotation<Bool>}) -> Empty:
  Logic.false_true(Equal.sym(Bool,True{},False{},Equal.cong(Metadata.Annotation<Bool>,Bool,Classification.annotated(Bool),Metadata.Predefined{v},Metadata.NoPredefined{},h)))

def naming() -> Metadata.Naming<Bool,Empty,Bool,Registry.registry(),metadata()>:
  Metadata.Naming{v => i => h => {==},v => h => i => same => impossible_user(v,h),
    v => w => i => h => k => Equal.trans(Bool,v,i,w,Equal.cong(Metadata.Annotation<Bool>,Bool,recover,Metadata.Predefined{v},Metadata.Predefined{i},h),
      Equal.sym(Bool,w,i,Equal.cong(Metadata.Annotation<Bool>,Bool,recover,Metadata.Predefined{w},Metadata.Predefined{i},k))),
    e => h => Isolated.empty(Metadata.InclusionNameAt(Bool,Empty,Bool,metadata(),e),e)}

def shape() -> Graph.Shape<Bool,Empty>:
  Graph.Shape{Fn.Code{Isolated.empty(Bool)},Fn.Code{Isolated.empty(Bool)}}

def shape_valid() -> Graph.ShapeValid(Bool,Empty,shape()):
  (e => Isolated.empty(Fn.RealizationAt(Empty,Bool,Fn.Code{Isolated.empty(Bool)},e),e),
   e => Isolated.empty(Fn.RealizationAt(Empty,Bool,Fn.Code{Isolated.empty(Bool)},e),e))

def decode(f: Empty) -> Formula.Code<Symbol.Symbol,Arity.vertices,Arity.edges,Bool,Empty>:
  EmptyBank.decode(Symbol.Symbol,Arity.vertices,Arity.edges,Bool,Empty,f)

def evaluate(f: Empty, i: Arity.edges(Formula.symbol(Symbol.Symbol,Arity.vertices,Arity.edges,Bool,Empty,decode(f)))) -> Empty:
  f

def arguments() -> Arguments.Exact<Empty,Symbol.Symbol,Arity.vertices,Arity.edges,Bool,Empty,decode,evaluate>:
  Arguments.Exact{f => i => (evaluate(f,i),{==}),f => i => Isolated.empty(Fn.At(Arity.edges(Formula.symbol(Symbol.Symbol,Arity.vertices,Arity.edges,Bool,Empty,decode(f))),Empty,
    Graph.edge_code(Arity.vertices(Formula.symbol(Symbol.Symbol,Arity.vertices,Arity.edges,Bool,Empty,decode(f))),Arity.edges(Formula.symbol(Symbol.Symbol,Arity.vertices,Arity.edges,Bool,Empty,decode(f))),Bool,Empty,Formula.binding(Symbol.Symbol,Arity.vertices,Arity.edges,Bool,Empty,decode(f))),i,evaluate(f,i)),f)}

def inputs() -> Admission.Inputs<Bool,Empty,Empty,Symbol.Symbol,Arity.vertices,Arity.edges,Bool,Unit,Registry.registry(),metadata(),Registry.image(),shape(),decode,evaluate>:
  Admission.Inputs{RegistryProof.exact_image(),RegistryProof.exact_image(),RegistryProof.exact_image(),metadata_live(),shape_valid(),
    f => Isolated.empty(&c: Formula.Code<Symbol.Symbol,Arity.vertices,Arity.edges,Bool,Empty> -> {c == decode(f) : Formula.Code<Symbol.Symbol,Arity.vertices,Arity.edges,Bool,Empty>},f),arguments()}

def admitted() -> Binding.Admission(Tags.Object<Bool,Empty,Empty,Symbol.Symbol>,Shape.Node,Shape.Edge,
    Encoding.code(Bool,Empty,Empty,Symbol.Symbol,Arity.vertices,Arity.edges,Bool,Unit,Registry.registry(),metadata(),Registry.image(),shape(),decode,evaluate)):
  Admission.admission(Bool,Empty,Empty,Symbol.Symbol,Arity.vertices,Arity.edges,Bool,Unit,Registry.registry(),metadata(),Registry.image(),shape(),decode,evaluate,RegistryProof.exact_image(),inputs())
