import Base
import ./Total.bend as Total
import ../canonical_builtins/Packet.bend as Complete
import ../canonical_restrictions/Support.bend as Support
import ../encoding/Arguments.bend as Arguments
import ../encoding/Construct.bend as Construct
import ../realization/Arguments.bend as Original
import ../realization/Conditions.bend as Conditions
import ../reification/Basic.bend as Basic
import ../reification/Tags.bend as Tags
import ../structure/Metadata.bend as Metadata
import ../structure/Name.bend as Name
import ../metamodel/Shape.bend as Shape
import ../vocabulary/Formula.bend as Formula
import ../../DPGraph/semantic/Graph.bend as Graph
import ../../DPGraph/ambient/Vertex.bend as Vertex
import ../../DPGraph/ambient/Arrow.bend as Arrow
import ../../DPGraph/interpretation/Packet.bend as Packet
import ../../DPGraph/interpretation/Concrete.bend as Concrete
import ../../DPGraph/signature/Vocabulary.bend as Builtin
import ../../DPGraph/referent/Image.bend as Image
import ../../DPGraph/family/Dependent.bend as Dependent

# The restriction is the actual Args declaration, with its complete binding.
# Introduction uses only source support and evaluation of the fixed argument map.
# [proof->req~formalcd-metamodel-realization~1]
# [proof->req~predicate-interpretation~1]
def introduce(-V: Data, -E: Data, -F: Data, -S: Data, -A: @s: S -> Data, -R: @s: S -> Data, -Id: Data, -H: Data,
    +registry: Metadata.Registry<Id>, +metadata: Metadata.Code<V,E,Id>, +image: Image.Code<Id,Name.Name,H>, +shape: Graph.Shape<V,E>,
    -decode: F -> Formula.Code<S,A,R,V,E>, -evaluate: @f: F -> R(Formula.symbol(S,A,R,V,E,decode(f))) -> E, live: Dependent.Realizes(F,E,f => R(Formula.symbol(S,A,R,V,E,decode(f))),Dependent.Code{evaluate}), support: Conditions.Supported(F,S,A,R,V,E,decode)) -> Concrete.Meaning(Tags.Object<V,E,F,S>,Builtin.Total{},Complete.binding(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,Shape.Args{})):
  Concrete.respects(Tags.Object<V,E,F,S>)(Builtin.Total{},Packet.unary_code(Tags.Object<V,E,F,S>,Complete.packet(Tags.Object<V,E,F,S>,Construct.arrow(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,Shape.Args{}))),Complete.binding(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,Shape.Args{}),Complete.binding_exact(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,Shape.Args{}),
    Concrete.introduce(Tags.Object<V,E,F,S>,Builtin.Total{},Complete.packet(Tags.Object<V,E,F,S>,Construct.arrow(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,Shape.Args{})),
      Complete.admitted(Tags.Object<V,E,F,S>,Construct.arrow(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,Shape.Args{}),(Basic.formulas_valid(V,E,F,S),Basic.maps_valid(V,E,F,S)),Arguments.valid(V,E,F,S,f => R(Formula.symbol(S,A,R,V,E,decode(f))),evaluate,live)),
      Support.total_of_supported(V,E,F,S,A,R,shape,decode,evaluate,support)))

# [proof->req~formalcd-realization-boundaries~1]
def introduce_exact(-V: Data, -E: Data, -F: Data, -S: Data, -A: @s: S -> Data, -R: @s: S -> Data, -Id: Data, -H: Data,
    +registry: Metadata.Registry<Id>, +metadata: Metadata.Code<V,E,Id>, +image: Image.Code<Id,Name.Name,H>, +shape: Graph.Shape<V,E>,
    -decode: F -> Formula.Code<S,A,R,V,E>, -evaluate: @f: F -> R(Formula.symbol(S,A,R,V,E,decode(f))) -> E, exact: Original.Exact<F,S,A,R,V,E,decode,evaluate>, support: Conditions.Supported(F,S,A,R,V,E,decode)) -> Concrete.Meaning(Tags.Object<V,E,F,S>,Builtin.Total{},Complete.binding(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,Shape.Args{})):
  match exact:
    case Original.Exact{live,target}: introduce(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,live,support)

# Direct elimination of one existing Concrete certificate retains an actual
# original occurrence for every source formula; no auxiliary protocol is assumed.
# [proof->req~formalcd-metamodel-realization~1]
# [proof->req~formalcd-realization-boundaries~1]
def reflect(-V: Data, -E: Data, -F: Data, -S: Data, -A: @s: S -> Data, -R: @s: S -> Data, -Id: Data, -H: Data,
    +registry: Metadata.Registry<Id>, +metadata: Metadata.Code<V,E,Id>, +image: Image.Code<Id,Name.Name,H>, +shape: Graph.Shape<V,E>,
    -decode: F -> Formula.Code<S,A,R,V,E>, -evaluate: @f: F -> R(Formula.symbol(S,A,R,V,E,decode(f))) -> E, evidence: Concrete.Meaning(Tags.Object<V,E,F,S>,Builtin.Total{},Complete.binding(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,Shape.Args{}))) -> Conditions.Supported(F,S,A,R,V,E,decode):
  Support.supported_of_total(V,E,F,S,A,R,shape,decode,evaluate,
    Total.reflect(Tags.Object<V,E,F,S>,Complete.binding(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,Shape.Args{}),Construct.arrow(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,Shape.Args{}),{==},evidence))

# A declared empty arity is rejected at the complete satisfaction boundary.
# [proof->req~formalcd-realization-boundaries~1]
def empty_arity_rejected(-V: Data, -E: Data, -F: Data, -S: Data, -A: @s: S -> Data, -R: @s: S -> Data, -Id: Data, -H: Data,
    +registry: Metadata.Registry<Id>, +metadata: Metadata.Code<V,E,Id>, +image: Image.Code<Id,Name.Name,H>, +shape: Graph.Shape<V,E>,
    -decode: F -> Formula.Code<S,A,R,V,E>, -evaluate: @f: F -> R(Formula.symbol(S,A,R,V,E,decode(f))) -> E, +f: F, none: R(Formula.symbol(S,A,R,V,E,decode(f))) -> Empty,
    evidence: Concrete.Meaning(Tags.Object<V,E,F,S>,Builtin.Total{},Complete.binding(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,Shape.Args{}))) -> Empty:
  Support.empty_result(R(Formula.symbol(S,A,R,V,E,decode(f))),none,reflect(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,evidence)(f))
