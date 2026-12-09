import Base
import ../encoding/Construct.bend as Encoding
import ../structure/Metadata.bend as Metadata
import ../structure/Name.bend as Name
import ../metamodel/Shape.bend as Shape
import ../../DPGraph/referent/Image.bend as Image
import ../../DPGraph/ambient/Arrow.bend as Arrow
import ./Packet.bend as SourcePacket
import ./Context.bend as Source
import ./Fiber.bend as Fiber
import ./Descriptor.bend as Canonical
import ./Formula.bend as FormulaProof
import ./Structural.bend as Structural
import ../realization/Arguments.bend as Arguments
import ../disciplines/FiberArity.bend as Law
import ../disciplines/FiberContext.bend as Context
import ../disciplines/FiberArityMeaning.bend as Meaning
import ../disciplines/NameContext.bend as Names
import ../disciplines/FiberDescriptor.bend as Descriptor
import ../disciplines/DescriptorIndex.bend as Index
import ../disciplines/Descriptor.bend as Old
import ../disciplines/ArityPacket.bend as Packet
import ../reification/Tags.bend as Tags
import ../vocabulary/Formula.bend as Formula
import ../../DPGraph/semantic/Function.bend as Fn
import ../../DPGraph/semantic/Graph.bend as Graph
import ../../DPGraph/ambient/Vertex.bend as Vertex
import ../../DPGraph/family/Dependent.bend as Dependent
import ../../DPGraph/family/Family.bend as Family

# Source observations are reusable through explicit independent affine resources.
# No field assumes the encoded discipline, model, or a nonempty arity.
# [impl->req~formalcd-realization-boundaries~1]
type Inputs<-V: Data, -E: Data, -F: Data, -S: Data, -A: @s: S -> Data, -R: @s: S -> Data,
    -arity: @s: S -> Graph.Shape<A(s),R(s)>, -shape: Graph.Shape<V,E>,
    -decode: F -> Formula.Code<S,A,R,V,E>, -evaluate: @f: F -> R(Formula.symbol(S,A,R,V,E,decode(f))) -> E> is Type:
  Inputs{endpoints: Graph.ShapeValid(V,E,shape),
    admission_formulas: Fn.Realizes(F,Formula.Code<S,A,R,V,E>,Fn.Code{decode}), admission_arguments: Arguments.Exact<F,S,A,R,V,E,decode,evaluate>,
    formulas: Fn.Realizes(F,Formula.Code<S,A,R,V,E>,Fn.Code{decode}),
    admitted: @+f: F -> Formula.Valid(S,A,R,arity,V,E,shape,decode(f)), arguments: Arguments.Exact<F,S,A,R,V,E,decode,evaluate>}

# [proof->req~formalcd-metamodel-realization~1]
def discipline(-V: Data, -E: Data, -F: Data, -S: Data, -A: @s: S -> Data, -R: @s: S -> Data, +shape: Graph.Shape<V,E>,
    -decode: F -> Formula.Code<S,A,R,V,E>, -evaluate: @f: F -> R(Formula.symbol(S,A,R,V,E,decode(f))) -> E, -arity: @s: S -> Graph.Shape<A(s),R(s)>, inputs: Inputs<V,E,F,S,A,R,arity,shape,decode,evaluate>) ->
    Law.Meaning<Tags.Object<V,E,F,S>,S,A,R,V,E,arity,shape,Source.code(V,E,F,S),SourcePacket.packet(V,E,F,S,A,R,shape,decode,evaluate),Canonical.code(V,E,F,S,A,R,shape,decode,evaluate)>:
  match inputs:
    case Inputs{endpoints,admission_formulas,admission_arguments,formulas,admitted,arguments}:
      Law.Meaning{Structural.admitted(V,E,F,S,A,R,shape,decode,evaluate,endpoints,admission_formulas,admission_arguments),
        Structural.classes(V,E,F,S,A,R,shape,decode,evaluate),Structural.maps(V,E,F,S,A,R,shape,decode,evaluate),Structural.symbols(V,E,F,S,A,R,shape,decode,evaluate),Structural.sources(V,E,F,S,A,R,shape,decode,evaluate),Structural.targets(V,E,F,S,A,R,shape,decode,evaluate),
        f => FormulaProof.observed(V,E,F,S,A,R,shape,decode,evaluate,arity,f,formulas(Vertex.unbox(F,f)),admitted(Vertex.unbox(F,f)),arguments)}

# A fixed external selector must select this very descriptor at this packet.
# Selection supplies data alignment only; discipline follows from source inputs.
# [proof->req~formalcd-metamodel-realization~1]
def selected_meaning(-V: Data, -E: Data, -F: Data, -S: Data, -A: @s: S -> Data, -R: @s: S -> Data, +shape: Graph.Shape<V,E>,
    -decode: F -> Formula.Code<S,A,R,V,E>, -evaluate: @f: F -> R(Formula.symbol(S,A,R,V,E,decode(f))) -> E, -arity: @s: S -> Graph.Shape<A(s),R(s)>, -Id: Data, +names: Names.Code<Tags.Object<V,E,F,S>,Id>,
    -describe: @p: Packet.Code<Tags.Object<V,E,F,S>> -> Descriptor.Code<Tags.Object<V,E,F,S>,S,A,R,V,E,p>,
    +selected: {Canonical.code(V,E,F,S,A,R,shape,decode,evaluate) == describe(SourcePacket.packet(V,E,F,S,A,R,shape,decode,evaluate)) : Descriptor.Code<Tags.Object<V,E,F,S>,S,A,R,V,E,SourcePacket.packet(V,E,F,S,A,R,shape,decode,evaluate)>},
    inputs: Inputs<V,E,F,S,A,R,arity,shape,decode,evaluate>) ->
    Meaning.Meaning(Tags.Object<V,E,F,S>,Id,S,A,R,V,E,arity,shape,Context.Code{names,Source.code(V,E,F,S),describe},Packet.binding(Tags.Object<V,E,F,S>,SourcePacket.packet(V,E,F,S,A,R,shape,decode,evaluate))):
  Meaning.introduce(Tags.Object<V,E,F,S>,Id,S,A,R,V,E,arity,shape,Context.Code{names,Source.code(V,E,F,S),describe},SourcePacket.packet(V,E,F,S,A,R,shape,decode,evaluate),Canonical.code(V,E,F,S,A,R,shape,decode,evaluate),selected,Source.valid(V,E,F,S),discipline(V,E,F,S,A,R,shape,decode,evaluate,arity,inputs))

# The retained selected descriptor is transported with the complete binding.
# [proof->req~formalcd-metamodel-realization~1]
def full_meaning(-V: Data, -E: Data, -F: Data, -S: Data, -A: @s: S -> Data, -R: @s: S -> Data, +shape: Graph.Shape<V,E>,
    -decode: F -> Formula.Code<S,A,R,V,E>, -evaluate: @f: F -> R(Formula.symbol(S,A,R,V,E,decode(f))) -> E, -arity: @s: S -> Graph.Shape<A(s),R(s)>, -Id: Data, -H: Data,
    +registry: Metadata.Registry<Id>, +metadata: Metadata.Code<V,E,Id>, +image: Image.Code<Id,Name.Name,H>, +names: Names.Code<Tags.Object<V,E,F,S>,Id>,
    -describe: @p: Packet.Code<Tags.Object<V,E,F,S>> -> Descriptor.Code<Tags.Object<V,E,F,S>,S,A,R,V,E,p>,
    +selected: {Canonical.code(V,E,F,S,A,R,shape,decode,evaluate) == describe(SourcePacket.packet(V,E,F,S,A,R,shape,decode,evaluate)) : Descriptor.Code<Tags.Object<V,E,F,S>,S,A,R,V,E,SourcePacket.packet(V,E,F,S,A,R,shape,decode,evaluate)>}, inputs: Inputs<V,E,F,S,A,R,arity,shape,decode,evaluate>) ->
    Meaning.Meaning(Tags.Object<V,E,F,S>,Id,S,A,R,V,E,arity,shape,Context.Code{names,Source.code(V,E,F,S),describe},Graph.compose(Shape.ArityNode,Shape.ArityEdge,Shape.Node,Shape.Edge,Vertex.Code<Tags.Object<V,E,F,S>>,Arrow.Code<Tags.Object<V,E,F,S>>,Shape.arity_binding(),Encoding.code(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate))):
  Meaning.transport(Tags.Object<V,E,F,S>,Id,S,A,R,V,E,arity,shape,Context.Code{names,Source.code(V,E,F,S),describe},Packet.binding(Tags.Object<V,E,F,S>,SourcePacket.packet(V,E,F,S,A,R,shape,decode,evaluate)),Graph.compose(Shape.ArityNode,Shape.ArityEdge,Shape.Node,Shape.Edge,Vertex.Code<Tags.Object<V,E,F,S>>,Arrow.Code<Tags.Object<V,E,F,S>>,Shape.arity_binding(),Encoding.code(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate)),
    SourcePacket.full_map_same(V,E,F,S,Id,H,registry,metadata,image,A,R,shape,decode,evaluate),selected_meaning(V,E,F,S,A,R,shape,decode,evaluate,arity,Id,names,describe,selected,inputs))
