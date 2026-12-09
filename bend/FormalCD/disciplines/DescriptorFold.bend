import Base
import ./DescriptorIndex.bend as Index
import ./Descriptor.bend as Descriptor
import ../../DPGraph/predicates/Unary.bend as Unary
import ./ArityPacket.bend as Packet
import ./ArityContext.bend as Context
import ../metamodel/Shape.bend as Shape
import ../vocabulary/Formula.bend as Formula
import ../binding/Admission.bend as Admission
import ../../DPGraph/semantic/Function.bend as Fn
import ../../DPGraph/semantic/Graph.bend as Graph
import ../../DPGraph/ambient/Vertex.bend as Vertex
import ../../DPGraph/inclusion/Ambient.bend as Ambient
import ../../DPGraph/span/Span.bend as Raw
import ../../DPGraph/family/Family.bend as Family
import ../../DPGraph/support/Core.bend as Key
import ../../DPGraph/semantic/Fixture.bend as Logic

# Eliminate the generic live packet before specializing fixture descriptors.
def use(-U: Data, -S: Data, -A: @p: S -> Data, -R: @p: S -> Data, -V: Data, -E: Data, -arity: @p: S -> Graph.Shape<A(p),R(p)>, +target: Graph.Shape<V,E>, +context: Context.Code<U,S,V,E>, +p: Packet.Code<U>, +d: Descriptor.Code<U,S,A,R,V,E,p>, -f: Packet.Formulas(U,p), -T: Type,
  valid: Descriptor.ValidAt<U,S,A,R,V,E,arity,target,context,p,d,f>,
  consumer: @+c: Formula.Code<S,A,R,V,E> -> Descriptor.Selected(U,S,A,R,V,E,p,d,f,c) -> Formula.Valid(S,A,R,arity,V,E,target,c) ->
    Descriptor.Forward(U,S,A,R,V,E,context,p,d,f,c) -> Descriptor.Backward(U,S,A,R,V,E,p,d,f,c) -> Descriptor.Injective(U,S,A,R,V,E,p,d,f,c) ->
    @+pred: Packet.pred_Fiber(U,p,f) -> (@+l: Packet.pred_Fiber(U,p,f) -> Descriptor.PredValue(U,S,A,R,V,E,context,p,f,c,l)) -> T) -> T:
  match valid:
    case Descriptor.ValidAt{candidate,selected,admitted,forward,backward,injective,pred,pred_values}:
      consumer(candidate,selected,admitted,forward,backward,injective,pred,pred_values)

# Equality transports the same full raw candidate, not only its symbol or arrows.
def equal_valid(-S: Data, -A: @p: S -> Data, -R: @p: S -> Data,
    -arity: @p: S -> Graph.Shape<A(p),R(p)>, -V: Data, -E: Data, +target: Graph.Shape<V,E>,
    -f: Formula.Code<S,A,R,V,E>, -g: Formula.Code<S,A,R,V,E>, same: {f == g : Formula.Code<S,A,R,V,E>},
    valid: Formula.Valid(S,A,R,arity,V,E,target,f)) -> Formula.Valid(S,A,R,arity,V,E,target,g):
  %same : Formula.Valid(S,A,R,arity,V,E,target,_)
  valid
