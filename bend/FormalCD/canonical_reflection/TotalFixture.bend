import Base
import ./Arguments.bend as Arguments
import ../canonical_restrictions/Fixture.bend as Source
import ../canonical_restrictions/Support.bend as Support
import ../canonical_builtins/Packet.bend as Complete
import ../encoding/Construct.bend as Construct
import ../realization/Arguments.bend as Exact
import ../structure/Metadata.bend as Metadata
import ../structure/Name.bend as Name
import ../metamodel/Shape.bend as Shape
import ../vocabulary/Formula.bend as Formula
import ../reification/Tags.bend as Tags
import ../../DPGraph/semantic/Function.bend as Fn
import ../../DPGraph/semantic/Fixture.bend as Logic
import ../../DPGraph/referent/Image.bend as Image
import ../../DPGraph/ambient/Vertex.bend as Vertex
import ../../DPGraph/ambient/Arrow.bend as Arrow
import ../../DPGraph/interpretation/Concrete.bend as Concrete
import ../../DPGraph/signature/Vocabulary.bend as Builtin

# An empty registry does not restrict the source graph or the effective bank.
def registry() -> Metadata.Registry<Empty>:
  Metadata.Registry{Fn.Code{Logic.absurd(Name.Name)},Fn.Code{Logic.absurd(Metadata.PredefinedKind)}}

def metadata() -> Metadata.Code<Bool,Source.Edge,Empty>:
  Metadata.Code{Fn.Code{x => Name.Name{"class",{==}}},Fn.Code{x => Name.Name{"map",{==}}},Fn.Code{x => Metadata.NoPredefined{}},Fn.Code{x => Metadata.Ordinary{}}}

def image() -> Image.Code<Empty,Name.Name,Empty>:
  Image.Code{Fn.Code{Logic.absurd(Empty)},Fn.Code{Logic.absurd(Name.Name)},Fn.Code{Logic.absurd(Empty)}}

def Meaning(-F: Data, -decode: F -> Formula.Code<Source.Symbol,Source.vertices,Source.edges,Bool,Source.Edge>,
    -evaluate: @f: F -> Source.edges(Formula.symbol(Source.Symbol,Source.vertices,Source.edges,Bool,Source.Edge,decode(f))) -> Source.Edge) -> Type:
  Concrete.Meaning(Tags.Object<Bool,Source.Edge,F,Source.Symbol>,Builtin.Total{},Complete.binding(Bool,Source.Edge,F,Source.Symbol,Source.vertices,Source.edges,Empty,Empty,registry(),metadata(),image(),Source.shape(),decode,evaluate,Shape.Args{}))

# [proof->req~formalcd-realization-boundaries~1]
def empty_meaning() -> Meaning(Empty,Source.empty_decode,Source.empty_evaluate):
  Arguments.introduce(Bool,Source.Edge,Empty,Source.Symbol,Source.vertices,Source.edges,Empty,Empty,registry(),metadata(),image(),Source.shape(),Source.empty_decode,Source.empty_evaluate,
    f => i => (Source.empty_evaluate(f,i),{==}),Support.empty_supported(Source.Symbol,Source.vertices,Source.edges,Bool,Source.Edge,Source.empty_decode))

# Both original positions are legal witnesses, despite their equal target images.
# [proof->req~formalcd-realization-boundaries~1]
def repeated_meaning(+chosen: Bool) -> Meaning(Unit,Source.positive_decode,Source.positive_evaluate):
  Arguments.introduce_exact(Bool,Source.Edge,Unit,Source.Symbol,Source.vertices,Source.edges,Empty,Empty,registry(),metadata(),image(),Source.shape(),Source.positive_decode,Source.positive_evaluate,
    Source.positive_arguments(),f => (chosen,Unit{}))

def selected(input: &i: Bool -> Unit) -> Bool:
  match input:
    case (i,done): i

def recovered(chosen: Bool) -> Bool:
  selected(Arguments.reflect(Bool,Source.Edge,Unit,Source.Symbol,Source.vertices,Source.edges,Empty,Empty,registry(),metadata(),image(),Source.shape(),Source.positive_decode,Source.positive_evaluate,repeated_meaning(chosen))(Unit{}))

# [proof->req~span-family-correspondence~1]
def recovered_exact(+chosen: Bool) -> {recovered(chosen) == chosen : Bool}:
  {==}

# The rejected object is an ordinary Concrete satisfaction witness, not merely
# a supplied primitive or a Boolean checker answer.
# [proof->req~formalcd-realization-boundaries~1]
def zero_rejected(evidence: Meaning(Unit,Source.zero_decode,Source.zero_evaluate)) -> Empty:
  Arguments.empty_arity_rejected(Bool,Source.Edge,Unit,Source.Symbol,Source.vertices,Source.edges,Empty,Empty,registry(),metadata(),image(),Source.shape(),Source.zero_decode,Source.zero_evaluate,
    Unit{},Logic.absurd(Empty),evidence)

def accepted(-P: Type, proof: P) -> Nat:
  1n

def rejected(-P: Type, proof: P -> Empty) -> Nat:
  0n

def number(value: Bool) -> Nat:
  match value:
    case False{}: 0n
    case True{}: 1n

# [itest->req~formalcd-realization-boundaries~1]
def main() -> List<&2,Nat>:
  [accepted(Meaning(Empty,Source.empty_decode,Source.empty_evaluate),empty_meaning()),
   accepted(Meaning(Unit,Source.positive_decode,Source.positive_evaluate),repeated_meaning(False{})),
   rejected(Meaning(Unit,Source.zero_decode,Source.zero_evaluate),zero_rejected),number(recovered(False{})),number(recovered(True{}))]
