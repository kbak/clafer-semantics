import Base
import ./Construct.bend as Construct
import ./Admission.bend as Admission
import ./Arguments.bend as Arguments
import ../reification/Candidate.bend as Registry
import ../reification/Fixture.bend as RegistryProof
import ../reification/Extents.bend as Extents
import ../reification/Tags.bend as Tags
import ../structure/Metadata.bend as Metadata
import ../structure/Name.bend as Name
import ../vocabulary/Formula.bend as Formula
import ../realization/Arguments.bend as Original
import ../realization/Bank.bend as Bank
import ../metamodel/Shape.bend as Shape
import ../../DPGraph/signature/Vocabulary.bend as Symbol
import ../../DPGraph/signature/Arity.bend as Arity
import ../../DPGraph/semantic/Function.bend as Fn
import ../../DPGraph/semantic/Graph.bend as Graph
import ../../DPGraph/ambient/Binding.bend as Binding
import ../../DPGraph/ambient/Arrow.bend as Arrow
import ../../DPGraph/ambient/Vertex.bend as Vertex
import ../../DPGraph/family/Dependent.bend as Dependent

# Two original parallel maps; the declared inverse formula uses the first twice.
def shape() -> Graph.Shape<Unit,Bool>:
  Graph.Shape{Fn.Code{e => Unit{}},Fn.Code{e => Unit{}}}

def shape_valid() -> Graph.ShapeValid(Unit,Bool,shape()):
  (e => (Unit{},{==}),e => (Unit{},{==}))

def metadata() -> Metadata.Code<Unit,Bool,Bool>:
  Metadata.Code{Fn.Code{v => Name.Name{"User",{==}}},Fn.Code{e => Name.Name{"edge",{==}}},
    Fn.Code{v => Metadata.NoPredefined{}},Fn.Code{e => Metadata.Bag{}}}

def metadata_live() -> Metadata.Live(Unit,Bool,Bool,metadata()):
  ((v => (Name.Name{"User",{==}},{==}),e => (Name.Name{"edge",{==}},{==})),
   (v => (Metadata.NoPredefined{},{==}),e => (Metadata.Bag{},{==})))

def decode(f: Unit) -> Formula.Code<Symbol.Symbol,Arity.vertices,Arity.edges,Unit,Bool>:
  Formula.Formula{Symbol.Inverse{},Graph.Code{Fn.Code{x => Unit{}},Fn.Code{i => False{}}}}

def binding_evaluate(f: Unit, i: Bool) -> Bool:
  False{}

# The mutation changes this actual span endpoint, leaving the full binding fixed.
def evaluate(f: Unit, i: Bool) -> Bool:
  False{}

def arguments() -> Original.Exact<Unit,Symbol.Symbol,Arity.vertices,Arity.edges,Unit,Bool,decode,binding_evaluate>:
  Original.Exact{f => i => (False{},{==}),f => i => {==}}

def inputs() -> Admission.Inputs<Unit,Bool,Unit,Symbol.Symbol,Arity.vertices,Arity.edges,Bool,Unit,
    Registry.registry(),metadata(),Registry.image(),shape(),decode,binding_evaluate>:
  Admission.Inputs{RegistryProof.exact_image(),RegistryProof.exact_image(),RegistryProof.exact_image(),
    metadata_live(),shape_valid(),f => (decode(f),{==}),arguments()}

def vertex(n: Shape.Node) -> Vertex.Code<Tags.Object<Unit,Bool,Unit,Symbol.Symbol>>:
  Extents.vertex(Unit,Bool,Unit,Symbol.Symbol,Bool,Unit,Registry.registry(),metadata(),Registry.image(),n)

def vertex_valid(+n: Shape.Node) -> Vertex.Valid(Tags.Object<Unit,Bool,Unit,Symbol.Symbol>,vertex(n)):
  Extents.valid(Unit,Bool,Unit,Symbol.Symbol,Bool,Unit,Registry.registry(),metadata(),Registry.image(),RegistryProof.exact_image(),n)

def arrow(e: Shape.Edge) -> Arrow.Code<Tags.Object<Unit,Bool,Unit,Symbol.Symbol>>:
  Construct.arrow(Unit,Bool,Unit,Symbol.Symbol,Arity.vertices,Arity.edges,Bool,Unit,
    Registry.registry(),metadata(),Registry.image(),shape(),decode,evaluate,e)

# Admission concerns well-defined spans; the independent canonical law below
# checks that their argument targets are those of the source formula.
def arrow_valid(+e: Shape.Edge) -> Arrow.Valid(Tags.Object<Unit,Bool,Unit,Symbol.Symbol>,arrow(e)):
  match e:
    case Shape.ClassIn{}: Admission.arrow_valid(Unit,Bool,Unit,Symbol.Symbol,Arity.vertices,Arity.edges,Bool,Unit,
      Registry.registry(),metadata(),Registry.image(),shape(),decode,binding_evaluate,inputs(),Shape.ClassIn{})
    case Shape.MapIn{}: Admission.arrow_valid(Unit,Bool,Unit,Symbol.Symbol,Arity.vertices,Arity.edges,Bool,Unit,
      Registry.registry(),metadata(),Registry.image(),shape(),decode,binding_evaluate,inputs(),Shape.MapIn{})
    case Shape.InclIn{}: Admission.arrow_valid(Unit,Bool,Unit,Symbol.Symbol,Arity.vertices,Arity.edges,Bool,Unit,
      Registry.registry(),metadata(),Registry.image(),shape(),decode,binding_evaluate,inputs(),Shape.InclIn{})
    case Shape.PredefIn{}: Admission.arrow_valid(Unit,Bool,Unit,Symbol.Symbol,Arity.vertices,Arity.edges,Bool,Unit,
      Registry.registry(),metadata(),Registry.image(),shape(),decode,binding_evaluate,inputs(),Shape.PredefIn{})
    case Shape.SingIn{}: Admission.arrow_valid(Unit,Bool,Unit,Symbol.Symbol,Arity.vertices,Arity.edges,Bool,Unit,
      Registry.registry(),metadata(),Registry.image(),shape(),decode,binding_evaluate,inputs(),Shape.SingIn{})
    case Shape.DomIn{}: Admission.arrow_valid(Unit,Bool,Unit,Symbol.Symbol,Arity.vertices,Arity.edges,Bool,Unit,
      Registry.registry(),metadata(),Registry.image(),shape(),decode,binding_evaluate,inputs(),Shape.DomIn{})
    case Shape.PredefStrIn{}: Admission.arrow_valid(Unit,Bool,Unit,Symbol.Symbol,Arity.vertices,Arity.edges,Bool,Unit,
      Registry.registry(),metadata(),Registry.image(),shape(),decode,binding_evaluate,inputs(),Shape.PredefStrIn{})
    case Shape.Name{}: Admission.arrow_valid(Unit,Bool,Unit,Symbol.Symbol,Arity.vertices,Arity.edges,Bool,Unit,
      Registry.registry(),metadata(),Registry.image(),shape(),decode,binding_evaluate,inputs(),Shape.Name{})
    case Shape.PredefName{}: Admission.arrow_valid(Unit,Bool,Unit,Symbol.Symbol,Arity.vertices,Arity.edges,Bool,Unit,
      Registry.registry(),metadata(),Registry.image(),shape(),decode,binding_evaluate,inputs(),Shape.PredefName{})
    case Shape.So{}: Admission.arrow_valid(Unit,Bool,Unit,Symbol.Symbol,Arity.vertices,Arity.edges,Bool,Unit,
      Registry.registry(),metadata(),Registry.image(),shape(),decode,binding_evaluate,inputs(),Shape.So{})
    case Shape.Ta{}: Admission.arrow_valid(Unit,Bool,Unit,Symbol.Symbol,Arity.vertices,Arity.edges,Bool,Unit,
      Registry.registry(),metadata(),Registry.image(),shape(),decode,binding_evaluate,inputs(),Shape.Ta{})
    case Shape.Pred{}: Admission.arrow_valid(Unit,Bool,Unit,Symbol.Symbol,Arity.vertices,Arity.edges,Bool,Unit,
      Registry.registry(),metadata(),Registry.image(),shape(),decode,binding_evaluate,inputs(),Shape.Pred{})
    case Shape.Args{}: Arguments.valid(Unit,Bool,Unit,Symbol.Symbol,f => Bool,evaluate,f => i => (evaluate(f,i),{==}))

# [proof->req~setmap-semantic-graph~1]
def binding() -> Binding.Binding<Tags.Object<Unit,Bool,Unit,Symbol.Symbol>,Shape.Node,Shape.Edge,Shape.shape()>:
  Binding.Binding{Construct.code(Unit,Bool,Unit,Symbol.Symbol,Arity.vertices,Arity.edges,Bool,Unit,
    Registry.registry(),metadata(),Registry.image(),shape(),decode,evaluate),
    (Construct.incidence(Unit,Bool,Unit,Symbol.Symbol,Arity.vertices,Arity.edges,Bool,Unit,
      Registry.registry(),metadata(),Registry.image(),shape(),decode,evaluate),
     (n => (vertex(n),({==},vertex_valid(n))),e => (arrow(e),({==},arrow_valid(e)))))}
