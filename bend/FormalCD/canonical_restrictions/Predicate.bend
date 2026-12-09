import Base
import ./WrappedFunction.bend as Wrapped
import ../canonical_arities/Packet.bend as Source
import ../disciplines/ArityPacket.bend as Packet
import ../encoding/Functions.bend as Functions
import ../reification/Tags.bend as Tags
import ../vocabulary/Formula.bend as Formula
import ../../DPGraph/semantic/Function.bend as Fn
import ../../DPGraph/semantic/Graph.bend as Graph
import ../../DPGraph/ambient/Vertex.bend as Vertex
import ../../DPGraph/functionalkeys/Function.bend as Function
import ../../DPGraph/bagkeys/Bag.bend as Bag

# SoSyM Figure 21c/Table 3 and Realization.Correctness.pred_bags: the actual
# encoded pred arrow is a boxed function span with its original source keys.
# [impl->req~formalcd-realization-boundaries~1]
def Bags(-V: Data, -E: Data, -F: Data, -S: Data, -A: @s: S -> Data, -R: @s: S -> Data, +shape: Graph.Shape<V,E>,
    -decode: F -> Formula.Code<S,A,R,V,E>, -evaluate: @f: F -> R(Formula.symbol(S,A,R,V,E,decode(f))) -> E,
    -f: Vertex.Box<F>, -g: Vertex.Box<F>) -> Type:
  Bag.BagEquiv(Vertex.Box<F>,Vertex.Box<S>,
    Packet.pred_Head(Tags.Object<V,E,F,S>,Source.packet(V,E,F,S,A,R,shape,decode,evaluate)),
    Packet.pred_Head(Tags.Object<V,E,F,S>,Source.packet(V,E,F,S,A,R,shape,decode,evaluate)),
    Packet.pred_Identity(Tags.Object<V,E,F,S>,Source.packet(V,E,F,S,A,R,shape,decode,evaluate)),
    Packet.pred_Identity(Tags.Object<V,E,F,S>,Source.packet(V,E,F,S,A,R,shape,decode,evaluate)),
    Packet.pred_span(Tags.Object<V,E,F,S>,Source.packet(V,E,F,S,A,R,shape,decode,evaluate)),
    Packet.pred_span(Tags.Object<V,E,F,S>,Source.packet(V,E,F,S,A,R,shape,decode,evaluate)),
    Packet.pred_key(Tags.Object<V,E,F,S>,Source.packet(V,E,F,S,A,R,shape,decode,evaluate)),
    Packet.pred_key(Tags.Object<V,E,F,S>,Source.packet(V,E,F,S,A,R,shape,decode,evaluate)),f,g)

def unbox_value(-F: Data, -S: Data, +code: Fn.Code<F,S>, +f: Vertex.Box<F>, +g: Vertex.Box<F>,
    same: Function.ValueSame(Vertex.Box<F>,Vertex.Box<S>,Functions.boxed(F,S,code),f,g)) ->
    Function.ValueSame(F,S,code,Vertex.unbox(F,f),Vertex.unbox(F,g)):
  match code:
    case Fn.Code{action}:
      Equal.cong(Vertex.Box<S>,S,Vertex.unbox(S),Vertex.Box{action(Vertex.unbox(F,f))},Vertex.Box{action(Vertex.unbox(F,g))},same)

def box_value(-F: Data, -S: Data, +code: Fn.Code<F,S>, +f: Vertex.Box<F>, +g: Vertex.Box<F>,
    same: Function.ValueSame(F,S,code,Vertex.unbox(F,f),Vertex.unbox(F,g))) ->
    Function.ValueSame(Vertex.Box<F>,Vertex.Box<S>,Functions.boxed(F,S,code),f,g):
  match code:
    case Fn.Code{action}:
      Equal.cong(S,Vertex.Box<S>,x => Vertex.Box{x},action(Vertex.unbox(F,f)),action(Vertex.unbox(F,g)),same)

# This eliminates actual bags of the encoded pred span, not a surrogate set.
# [proof->req~formalcd-realization-boundaries~1]
# [proof->req~predicate-key~1]
def to_symbol(-V: Data, -E: Data, -F: Data, -S: Data, -A: @s: S -> Data, -R: @s: S -> Data, +shape: Graph.Shape<V,E>,
    -decode: F -> Formula.Code<S,A,R,V,E>, -evaluate: @f: F -> R(Formula.symbol(S,A,R,V,E,decode(f))) -> E,
    +f: Vertex.Box<F>, +g: Vertex.Box<F>, bags: Bags(V,E,F,S,A,R,shape,decode,evaluate,f,g)) ->
    {Formula.symbol(S,A,R,V,E,decode(Vertex.unbox(F,f))) == Formula.symbol(S,A,R,V,E,decode(Vertex.unbox(F,g))) : S}:
  unbox_value(F,S,Functions.predicate(F,S,A,R,V,E,decode),f,g,
    Wrapped.to_value(Vertex.Box<F>,Vertex.Box<S>,Functions.boxed(F,S,Functions.predicate(F,S,A,R,V,E,decode)),f,g,bags))

# Equal selected symbols construct the original-key bag isomorphism directly.
# [proof->req~formalcd-realization-boundaries~1]
# [proof->req~predicate-key~1]
def of_symbol(-V: Data, -E: Data, -F: Data, -S: Data, -A: @s: S -> Data, -R: @s: S -> Data, +shape: Graph.Shape<V,E>,
    -decode: F -> Formula.Code<S,A,R,V,E>, -evaluate: @f: F -> R(Formula.symbol(S,A,R,V,E,decode(f))) -> E,
    +f: Vertex.Box<F>, +g: Vertex.Box<F>, +same: {Formula.symbol(S,A,R,V,E,decode(Vertex.unbox(F,f))) == Formula.symbol(S,A,R,V,E,decode(Vertex.unbox(F,g))) : S}) ->
    Bags(V,E,F,S,A,R,shape,decode,evaluate,f,g):
  Wrapped.of_value(Vertex.Box<F>,Vertex.Box<S>,Functions.boxed(F,S,Functions.predicate(F,S,A,R,V,E,decode)),f,g,
    box_value(F,S,Functions.predicate(F,S,A,R,V,E,decode),f,g,same))
