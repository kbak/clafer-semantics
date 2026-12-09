import Base
import ../encoding/Admission.bend as Admission
import ./Packet.bend as Complete
import ./Unary.bend as Unary
import ../encoding/Inclusions.bend as Literal
import ../../DPGraph/inclusion/Inclusion.bend as LawInclusion
import ../canonical_restrictions/WrappedFunction.bend as Wrapped
import ../encoding/Construct.bend as Construct
import ../encoding/Spans.bend as Spans
import ../encoding/Actions.bend as Actions
import ../encoding/Functions.bend as Functions
import ../encoding/Predefined.bend as Predefined
import ../reification/Tags.bend as Tags
import ../reification/Extents.bend as Extents
import ../reification/Basic.bend as Basic
import ../reification/Classification.bend as Classification
import ../structure/Metadata.bend as Metadata
import ../structure/Name.bend as Name
import ../metamodel/Shape.bend as Shape
import ../metamodel/Declarations.bend as Declarations
import ../vocabulary/Formula.bend as Formula
import ../../DPGraph/semantic/Function.bend as Fn
import ../../DPGraph/semantic/Graph.bend as Graph
import ../../DPGraph/span/Span.bend as Raw
import ../../DPGraph/predicates/Unary.bend as Law
import ../../DPGraph/ambient/Vertex.bend as Vertex
import ../../DPGraph/ambient/Arrow.bend as Arrow
import ../../DPGraph/ambient/Binding.bend as Ambient
import ../../DPGraph/interpretation/Packet.bend as Packet
import ../../DPGraph/interpretation/Dispatch.bend as Dispatch
import ../../DPGraph/interpretation/Concrete.bend as Concrete
import ../../DPGraph/signature/Vocabulary.bend as Vocabulary
import ../../DPGraph/signature/Arity.bend as Arity
import ../../DPGraph/referent/Image.bend as Image


# Seven literal inclusion declarations from SoSyM Figure 21c/Table 3.
# [impl->req~formalcd-metamodel-realization~1]
type Case is Data:
  Classes{}
  Maps{}
  InclusionMaps{}
  Predefined{}
  Singletons{}
  Domains{}
  ReservedStrings{}

def edge(which: Case) -> Shape.Edge:
  match which:
    case Classes{}: Shape.ClassIn{}
    case Maps{}: Shape.MapIn{}
    case InclusionMaps{}: Shape.InclIn{}
    case Predefined{}: Shape.PredefIn{}
    case Singletons{}: Shape.SingIn{}
    case Domains{}: Shape.DomIn{}
    case ReservedStrings{}: Shape.PredefStrIn{}

def declaration(which: Case) -> Declarations.Declaration:
  match which:
    case Classes{}: Declarations.ClassIn{}
    case Maps{}: Declarations.MapIn{}
    case InclusionMaps{}: Declarations.InclIn{}
    case Predefined{}: Declarations.PredefIn{}
    case Singletons{}: Declarations.SingIn{}
    case Domains{}: Declarations.DomIn{}
    case ReservedStrings{}: Declarations.PredefStrIn{}

# The encoding equality is source-to-target; Inclusion uses target-to-source.
def literal_at(-U: Data, +arrow: Arrow.Code<U>, +h: Arrow.Head(U,arrow), same: Literal.Literal(U,arrow,h)) ->
    LawInclusion.LiteralAt(U,Vertex.Carrier(U,Arrow.source(U,arrow)),Vertex.Carrier(U,Arrow.target(U,arrow)),Arrow.Head(U,arrow),Arrow.span(U,arrow),Vertex.embedding(U,Arrow.source(U,arrow)),Vertex.embedding(U,Arrow.target(U,arrow)),h):
  match arrow:
    case Arrow.Code{Vertex.Code{A,Fn.Code{a}},Vertex.Code{B,Fn.Code{b}},H,I,Raw.Code{Fn.Code{s},Fn.Code{t}},k}:
      Equal.sym(U,a(Vertex.unbox(A,s(Vertex.unbox(H,h)))),b(Vertex.unbox(B,t(Vertex.unbox(H,h)))),same)

# A live target observation is supplied by ordinary arrow admission.
# [proof->req~predicate-unary-maps~1]
def function(-U: Data, +s: Vertex.Code<U>, +t: Vertex.Code<U>, +f: Fn.Code<Vertex.Carrier(U,s),Vertex.Carrier(U,t)>,
    admitted: Arrow.Valid(U,Spans.function(U,s,t,f)),
    literal: @+h: Arrow.Head(U,Spans.function(U,s,t,f)) -> Literal.Literal(U,Spans.function(U,s,t,f),h)) ->
    Dispatch.inclusion(U,Complete.packet(U,Spans.function(U,s,t,f))):
  match s t f:
    case Vertex.Code{A,a} Vertex.Code{B,b} Fn.Code{action}:
      match admitted:
        case (vertices,((source,target),(keys,respect))):
          LawInclusion.from_standard(U,Vertex.Carrier(U,s),Vertex.Carrier(U,t),Vertex.Box<Vertex.Carrier(U,s)>,Vertex.Box<Vertex.Carrier(U,s)>,
            Wrapped.span(Vertex.Carrier(U,s),Vertex.Carrier(U,t),f),Wrapped.key(Vertex.Carrier(U,s)),Vertex.embedding(U,s),Vertex.embedding(U,t),target,
            (Unary.function_total(U,s,t,f),(Unary.function_single(U,s,t,f),h => literal_at(U,Spans.function(U,s,t,f),h,literal(h)))))

# [proof->req~formalcd-metamodel-realization~1]
# [proof->req~predicate-unary-maps~1]
def inclusion(-V: Data, -E: Data, -F: Data, -S: Data, -A: @s: S -> Data, -R: @s: S -> Data, -Id: Data, -H: Data,
    +registry: Metadata.Registry<Id>, +metadata: Metadata.Code<V,E,Id>, +image: Image.Code<Id,Name.Name,H>, +shape: Graph.Shape<V,E>,
    -decode: F -> Formula.Code<S,A,R,V,E>, -evaluate: @f: F -> R(Formula.symbol(S,A,R,V,E,decode(f))) -> E, +which: Case, admitted: Arrow.Valid(Tags.Object<V,E,F,S>,Construct.arrow(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,edge(which)))) -> Dispatch.inclusion(Tags.Object<V,E,F,S>,Complete.packet(Tags.Object<V,E,F,S>,Construct.arrow(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,edge(which)))):
  match which:
    case Classes{}: function(Tags.Object<V,E,F,S>,Extents.vertex(V,E,F,S,Id,H,registry,metadata,image,Shape.Class{}),Extents.vertex(V,E,F,S,Id,H,registry,metadata,image,Shape.Classifier{}),Fn.Code{Actions.class_in(V,E)},admitted,h => Literal.class_identity(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,h))
    case Maps{}: function(Tags.Object<V,E,F,S>,Extents.vertex(V,E,F,S,Id,H,registry,metadata,image,Shape.Map{}),Extents.vertex(V,E,F,S,Id,H,registry,metadata,image,Shape.Classifier{}),Fn.Code{Actions.map_in(V,E)},admitted,h => Literal.map_identity(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,h))
    case InclusionMaps{}: function(Tags.Object<V,E,F,S>,Extents.vertex(V,E,F,S,Id,H,registry,metadata,image,Shape.Incl{}),Extents.vertex(V,E,F,S,Id,H,registry,metadata,image,Shape.Map{}),Fn.Code{Actions.subset_in(E,Classification.inclusions(V,E,Id,metadata))},admitted,h => Literal.inclusion_identity(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,h))
    case Predefined{}: function(Tags.Object<V,E,F,S>,Extents.vertex(V,E,F,S,Id,H,registry,metadata,image,Shape.Predef{}),Extents.vertex(V,E,F,S,Id,H,registry,metadata,image,Shape.Class{}),Fn.Code{Actions.subset_in(V,Classification.predefined(V,E,Id,metadata))},admitted,h => Literal.predefined_identity(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,h))
    case Singletons{}: function(Tags.Object<V,E,F,S>,Extents.vertex(V,E,F,S,Id,H,registry,metadata,image,Shape.Sing{}),Extents.vertex(V,E,F,S,Id,H,registry,metadata,image,Shape.Predef{}),Actions.singles_in(V,E,Id,registry,metadata),admitted,h => Literal.singleton_identity(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,h))
    case Domains{}: function(Tags.Object<V,E,F,S>,Extents.vertex(V,E,F,S,Id,H,registry,metadata,image,Shape.Dom{}),Extents.vertex(V,E,F,S,Id,H,registry,metadata,image,Shape.Predef{}),Actions.domains_in(V,E,Id,registry,metadata),admitted,h => Literal.domain_identity(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,h))
    case ReservedStrings{}: function(Tags.Object<V,E,F,S>,Extents.vertex(V,E,F,S,Id,H,registry,metadata,image,Shape.PredefStr{}),Extents.vertex(V,E,F,S,Id,H,registry,metadata,image,Shape.StringClass{}),Functions.boxed(H,Name.Name,Image.referent(Id,Name.Name,H,image)),admitted,h => Literal.reserved_identity(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,h))

# Independent certificates describe this same arrow; no predicate conclusion
# or target model is a premise of the construction.
# [proof->req~formalcd-metamodel-realization~1]
# [proof->req~predicate-interpretation~1]
def meaning(-V: Data, -E: Data, -F: Data, -S: Data, -A: @s: S -> Data, -R: @s: S -> Data, -Id: Data, -H: Data,
    +registry: Metadata.Registry<Id>, +metadata: Metadata.Code<V,E,Id>, +image: Image.Code<Id,Name.Name,H>, +shape: Graph.Shape<V,E>,
    -decode: F -> Formula.Code<S,A,R,V,E>, -evaluate: @f: F -> R(Formula.symbol(S,A,R,V,E,decode(f))) -> E, +which: Case,
    vertices: Vertex.Valid(Tags.Object<V,E,F,S>,Arrow.source(Tags.Object<V,E,F,S>,Construct.arrow(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,edge(which)))) & Vertex.Valid(Tags.Object<V,E,F,S>,Arrow.target(Tags.Object<V,E,F,S>,Construct.arrow(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,edge(which)))),
    admitted: Arrow.Valid(Tags.Object<V,E,F,S>,Construct.arrow(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,edge(which))), live: Arrow.Valid(Tags.Object<V,E,F,S>,Construct.arrow(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,edge(which)))) -> Concrete.Meaning(Tags.Object<V,E,F,S>,Vocabulary.Inclusion{},Complete.binding(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,edge(which))):
  Concrete.respects(Tags.Object<V,E,F,S>)(Vocabulary.Inclusion{},Packet.unary_code(Tags.Object<V,E,F,S>,Complete.packet(Tags.Object<V,E,F,S>,Construct.arrow(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,edge(which)))),Complete.binding(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,edge(which)),Complete.binding_exact(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,edge(which)),
    Concrete.introduce(Tags.Object<V,E,F,S>,Vocabulary.Inclusion{},Complete.packet(Tags.Object<V,E,F,S>,Construct.arrow(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,edge(which))),Complete.admitted(Tags.Object<V,E,F,S>,Construct.arrow(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,edge(which)),vertices,admitted),inclusion(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,which,live)))

# All resources refer to the same fixed source descriptions. These are source
# admission observations, not satisfaction of any target predicate.
# [proof->req~formalcd-metamodel-realization~1]
# [proof->req~formalcd-realization-boundaries~1]
def inclusion_from_inputs(-V: Data, -E: Data, -F: Data, -S: Data, -A: @s: S -> Data, -R: @s: S -> Data, -Id: Data, -H: Data,
    +registry: Metadata.Registry<Id>, +metadata: Metadata.Code<V,E,Id>, +image: Image.Code<Id,Name.Name,H>, +shape: Graph.Shape<V,E>,
    -decode: F -> Formula.Code<S,A,R,V,E>, -evaluate: @f: F -> R(Formula.symbol(S,A,R,V,E,decode(f))) -> E, +which: Case,
    inputs0: Admission.Inputs<V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate>, inputs1: Admission.Inputs<V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate>, inputs2: Admission.Inputs<V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate>) -> Concrete.Meaning(Tags.Object<V,E,F,S>,Vocabulary.Inclusion{},Complete.binding(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,edge(which))):
  meaning(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,which,Complete.vertices(Tags.Object<V,E,F,S>,Construct.arrow(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,edge(which)),Admission.arrow_valid(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,inputs0,edge(which))),Admission.arrow_valid(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,inputs1,edge(which)),Admission.arrow_valid(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,inputs2,edge(which)))
