import Base
import ./Candidate.bend as Candidate
import ./Inclusions.bend as Inclusions
import ../../DPGraph/interpretation/Dispatch.bend as Dispatch
import ../../DPGraph/semantic/Function.bend as Fn
import ./FixtureBase.bend as FixtureBase
import ../reification/Basic.bend as Basic
import ../reification/Candidate.bend as Registry
import ../canonical_names/Primary.bend as Primary
import ../encoding/Construct.bend as Encoding
import ../encoding/Actions.bend as Actions
import ../reification/Extents.bend as Extents
import ../structure/Arrow.bend as SchemaArrow
import ../metamodel/Shape.bend as Shape
import ../../DPGraph/ambient/Vertex.bend as Vertex
import ../../DPGraph/ambient/Arrow.bend as Arrow
import ../../DPGraph/semantic/Graph.bend as Graph
import ../../DPGraph/signature/Vocabulary.bend as Symbol
import ../../DPGraph/signature/Arity.bend as Arity
import ../../DPGraph/interpretation/Packet.bend as Packet

# The unchanged inclusion law compares actual ambient values, not bijectivity.
# [proof->req~predicate-unary-maps~1]
def candidate_literal(+v: Bool) -> Vertex.Equal(Candidate.Ambient(),Basic.classes(Bool,Empty,Empty,Symbol.Symbol),Basic.classifiers(Bool,Empty,Empty,Symbol.Symbol),Vertex.Box{v},Candidate.action(Vertex.Box{v})):
  {==}

def actual() -> Graph.Code<Arity.Unary,Unit,Vertex.Code<Candidate.Ambient()>,Arrow.Code<Candidate.Ambient()>>:
  Graph.compose(Arity.Unary,Unit,Shape.Node,Shape.Edge,Vertex.Code<Candidate.Ambient()>,Arrow.Code<Candidate.Ambient()>,SchemaArrow.binding(Shape.Node,Shape.Edge,Shape.shape(),Shape.ClassIn{}),
    Encoding.code(Bool,Empty,Empty,Symbol.Symbol,Arity.vertices,Arity.edges,Bool,Unit,Registry.registry(),Primary.metadata(),Registry.image(),Primary.shape(),Primary.decode,Primary.evaluate))

def vertex_exact(+v: Arity.Unary) ->
    {Packet.unary_vertex(Candidate.Ambient(),Candidate.packet(),v) ==
      Extents.vertex(Bool,Empty,Empty,Symbol.Symbol,Bool,Unit,Registry.registry(),Primary.metadata(),Registry.image(),SchemaArrow.endpoint(Shape.Node,Shape.Edge,Shape.source,Shape.target,Shape.ClassIn{},v)) : Vertex.Code<Candidate.Ambient()>}:
  match v:
    case Arity.Source{}: {==}
    case Arity.Target{}: {==}

# [proof->req~formalcd-metamodel-realization~1]
def target_exact(+v: Bool) -> {Candidate.action(Vertex.Box{v}) == Actions.class_in(Bool,Empty,Vertex.Box{v}) : Vertex.Box<Basic.Classifier<Bool,Empty>>}:
  {==}

# [proof->req~predicate-unary-maps~1]
def candidate_inclusion() -> Dispatch.inclusion(Candidate.Ambient(),Candidate.packet()):
  Inclusions.function(Candidate.Ambient(),Basic.classes(Bool,Empty,Empty,Symbol.Symbol),Basic.classifiers(Bool,Empty,Empty,Symbol.Symbol),Fn.Code{Candidate.action},FixtureBase.arrow_valid(),h => candidate_literal(Vertex.unbox(Bool,Vertex.unbox(Vertex.Box<Bool>,h))))
