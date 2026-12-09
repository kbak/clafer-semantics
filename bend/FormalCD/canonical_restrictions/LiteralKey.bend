import Base
import ./Source.bend as Source
import ./Arguments.bend as Arguments
import ./Predicate.bend as Predicate
import ./Choice.bend as Choice
import ./Pair.bend as Pair
import ./KeyPacket.bend as KeyPacket
import ../canonical_arities/Packet.bend as Canonical
import ../disciplines/ArityPacket.bend as Arity
import ../vocabulary/Formula.bend as Formula
import ../reification/Tags.bend as Tags
import ../../DPGraph/ambient/Vertex.bend as Vertex
import ../../DPGraph/semantic/Graph.bend as Graph
import ../../DPGraph/bagkeys/Bag.bend as Bag
import ../../DPGraph/interpretation/Packet.bend as Packet
import ../../DPGraph/interpretation/Dispatch.bend as Dispatch

# SoSyM Table 3 / Figure 21c: the literal key remains generic KeyLaw.
# The two-component source antecedent is an affine indexed conjunction;
# its branches retain argument-occurrence equivalence and symbol equality.
def PacketBags(-U: Data, +p: Arity.Code<U>, -x: Arity.Formulas(U,p), -y: Arity.Formulas(U,p)) -> Type:
  Choice.Select(Bag.BagEquiv(Arity.Formulas(U,p),Arity.Maps(U,p),Arity.args_Head(U,p),Arity.args_Head(U,p),Arity.args_Identity(U,p),Arity.args_Identity(U,p),Arity.args_span(U,p),Arity.args_span(U,p),Arity.args_key(U,p),Arity.args_key(U,p),x,y),Bag.BagEquiv(Arity.Formulas(U,p),Arity.Symbols(U,p),Arity.pred_Head(U,p),Arity.pred_Head(U,p),Arity.pred_Identity(U,p),Arity.pred_Identity(U,p),Arity.pred_span(U,p),Arity.pred_span(U,p),Arity.pred_key(U,p),Arity.pred_key(U,p),x,y))

def PacketSeparated(-U: Data, +p: Arity.Code<U>) -> Type:
  @+x: Arity.Formulas(U,p) -> @+y: Arity.Formulas(U,p) -> PacketBags(U,p,x,y) -> {x == y : Arity.Formulas(U,p)}

# [proof->req~predicate-key~1]
def packet_to_key(-U: Data, +p: Arity.Code<U>, separate: PacketSeparated(U,p)) -> Dispatch.key(U,2n,KeyPacket.packet(U,p)):
  match p:
    case Arity.Code{formulas,symbols,maps,classes,so,ta,Packet.Edge{H,I,args,ak},Packet.Edge{K,J,pred,pk}}:
      Pair.key_of_choice(U,formulas,maps,symbols,H,K,I,J,args,pred,ak,pk,separate)

# [proof->req~predicate-key~1]
def packet_of_key(-U: Data, +p: Arity.Code<U>, key: Dispatch.key(U,2n,KeyPacket.packet(U,p))) -> PacketSeparated(U,p):
  match p:
    case Arity.Code{formulas,symbols,maps,classes,so,ta,Packet.Edge{H,I,args,ak},Packet.Edge{K,J,pred,pk}}:
      Pair.choice_of_key(U,formulas,maps,symbols,H,K,I,J,args,pred,ak,pk,key)

# The source condition depends only on the decoded formulas and their original
# argument evaluation. Graph admission, models and total args are not premises.
# [impl->req~formalcd-realization-boundaries~1]
def Antecedent(-V: Data, -E: Data, -F: Data, -S: Data, -A: @s: S -> Data, -R: @s: S -> Data,
    -decode: F -> Formula.Code<S,A,R,V,E>, -evaluate: @f: F -> R(Formula.symbol(S,A,R,V,E,decode(f))) -> E, +f: F, +g: F) -> Type:
  Choice.Select(Source.SameArguments(F,E,h => R(Formula.symbol(S,A,R,V,E,decode(h))),evaluate,f,g),{Formula.symbol(S,A,R,V,E,decode(f)) == Formula.symbol(S,A,R,V,E,decode(g)) : S})

# [impl->req~formalcd-realization-boundaries~1]
def Separated(-V: Data, -E: Data, -F: Data, -S: Data, -A: @s: S -> Data, -R: @s: S -> Data,
    -decode: F -> Formula.Code<S,A,R,V,E>, -evaluate: @f: F -> R(Formula.symbol(S,A,R,V,E,decode(f))) -> E) -> Type:
  @+f: F -> @+g: F -> Antecedent(V,E,F,S,A,R,decode,evaluate,f,g) -> {f == g : F}

# [proof->req~formalcd-metamodel-realization~1]
def to_packet_bags(-V: Data, -E: Data, -F: Data, -S: Data, -A: @s: S -> Data, -R: @s: S -> Data,
    +shape: Graph.Shape<V,E>, -decode: F -> Formula.Code<S,A,R,V,E>,
    -evaluate: @f: F -> R(Formula.symbol(S,A,R,V,E,decode(f))) -> E, +f: Vertex.Box<F>, +g: Vertex.Box<F>,
    source: Antecedent(V,E,F,S,A,R,decode,evaluate,Vertex.unbox(F,f),Vertex.unbox(F,g))) -> PacketBags(Tags.Object<V,E,F,S>,Canonical.packet(V,E,F,S,A,R,shape,decode,evaluate),f,g):
  match f g:
    case Vertex.Box{x} Vertex.Box{y}:
      Choice.map(Source.SameArguments(F,E,h => R(Formula.symbol(S,A,R,V,E,decode(h))),evaluate,x,y),{Formula.symbol(S,A,R,V,E,decode(x)) == Formula.symbol(S,A,R,V,E,decode(y)) : S},
        Arguments.Encoded(F,E,h => R(Formula.symbol(S,A,R,V,E,decode(h))),evaluate,x,y),Predicate.Bags(V,E,F,S,A,R,shape,decode,evaluate,f,g),
        same => Arguments.to_packet(V,E,F,S,A,R,shape,decode,evaluate,x,y,same),
        same => Predicate.of_symbol(V,E,F,S,A,R,shape,decode,evaluate,f,g,same),source)

# [proof->req~formalcd-metamodel-realization~1]
def from_packet_bags(-V: Data, -E: Data, -F: Data, -S: Data, -A: @s: S -> Data, -R: @s: S -> Data,
    +shape: Graph.Shape<V,E>, -decode: F -> Formula.Code<S,A,R,V,E>,
    -evaluate: @f: F -> R(Formula.symbol(S,A,R,V,E,decode(f))) -> E, +f: Vertex.Box<F>, +g: Vertex.Box<F>,
    bags: PacketBags(Tags.Object<V,E,F,S>,Canonical.packet(V,E,F,S,A,R,shape,decode,evaluate),f,g)) -> Antecedent(V,E,F,S,A,R,decode,evaluate,Vertex.unbox(F,f),Vertex.unbox(F,g)):
  match f g:
    case Vertex.Box{x} Vertex.Box{y}:
      Choice.map(Arguments.Encoded(F,E,h => R(Formula.symbol(S,A,R,V,E,decode(h))),evaluate,x,y),Predicate.Bags(V,E,F,S,A,R,shape,decode,evaluate,f,g),
        Source.SameArguments(F,E,h => R(Formula.symbol(S,A,R,V,E,decode(h))),evaluate,x,y),{Formula.symbol(S,A,R,V,E,decode(x)) == Formula.symbol(S,A,R,V,E,decode(y)) : S},
        same => Arguments.from_packet(V,E,F,S,A,R,shape,decode,evaluate,x,y,same),
        same => Predicate.to_symbol(V,E,F,S,A,R,shape,decode,evaluate,f,g,same),bags)

def separated_at(-V: Data, -E: Data, -F: Data, -S: Data, -A: @s: S -> Data, -R: @s: S -> Data,
    +shape: Graph.Shape<V,E>, -decode: F -> Formula.Code<S,A,R,V,E>,
    -evaluate: @f: F -> R(Formula.symbol(S,A,R,V,E,decode(f))) -> E, separate: Separated(V,E,F,S,A,R,decode,evaluate), +f: Vertex.Box<F>, +g: Vertex.Box<F>,
    bags: PacketBags(Tags.Object<V,E,F,S>,Canonical.packet(V,E,F,S,A,R,shape,decode,evaluate),f,g)) -> {f == g : Vertex.Box<F>}:
  match f g:
    case Vertex.Box{x} Vertex.Box{y}:
      Equal.cong(F,Vertex.Box<F>,z => Vertex.Box{z},x,y,separate(x,y,from_packet_bags(V,E,F,S,A,R,shape,decode,evaluate,f,g,bags)))

# Sufficiency for the actual key(args,pred), with unchanged generic bag meaning.
# [proof->req~formalcd-metamodel-realization~1]
# [proof->req~predicate-key~1]
def of_separated(-V: Data, -E: Data, -F: Data, -S: Data, -A: @s: S -> Data, -R: @s: S -> Data,
    +shape: Graph.Shape<V,E>, -decode: F -> Formula.Code<S,A,R,V,E>,
    -evaluate: @f: F -> R(Formula.symbol(S,A,R,V,E,decode(f))) -> E, separate: Separated(V,E,F,S,A,R,decode,evaluate)) -> Dispatch.key(Tags.Object<V,E,F,S>,2n,KeyPacket.packet(Tags.Object<V,E,F,S>,Canonical.packet(V,E,F,S,A,R,shape,decode,evaluate))):
  packet_to_key(Tags.Object<V,E,F,S>,Canonical.packet(V,E,F,S,A,R,shape,decode,evaluate),f => g => bags => separated_at(V,E,F,S,A,R,shape,decode,evaluate,separate,f,g,bags))

# Necessity returns exactly the same indexed source separation condition.
# [proof->req~formalcd-metamodel-realization~1]
# [proof->req~predicate-key~1]
def to_separated(-V: Data, -E: Data, -F: Data, -S: Data, -A: @s: S -> Data, -R: @s: S -> Data,
    +shape: Graph.Shape<V,E>, -decode: F -> Formula.Code<S,A,R,V,E>,
    -evaluate: @f: F -> R(Formula.symbol(S,A,R,V,E,decode(f))) -> E, key: Dispatch.key(Tags.Object<V,E,F,S>,2n,KeyPacket.packet(Tags.Object<V,E,F,S>,Canonical.packet(V,E,F,S,A,R,shape,decode,evaluate)))) -> Separated(V,E,F,S,A,R,decode,evaluate):
  f => g => source => Equal.cong(Vertex.Box<F>,F,Vertex.unbox(F),Vertex.Box{f},Vertex.Box{g},
    packet_of_key(Tags.Object<V,E,F,S>,Canonical.packet(V,E,F,S,A,R,shape,decode,evaluate),key)(Vertex.Box{f},Vertex.Box{g},to_packet_bags(V,E,F,S,A,R,shape,decode,evaluate,Vertex.Box{f},Vertex.Box{g},source)))
