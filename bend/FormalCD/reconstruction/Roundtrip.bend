import Base
import ./Representation.bend as Representation
import ./Decode.bend as Decode
import ./Membership.bend as Membership
import ./Typed.bend as Typed
import ./Same.bend as Same
import ../canonical_arities/Packet.bend as Packet
import ../canonical_arities/Descriptor.bend as Descriptor
import ../canonical_arities/Context.bend as ArityContext
import ../canonical_names/Context.bend as NameContext
import ../disciplines/FiberContext.bend as Context
import ../disciplines/FiberDescriptor.bend as FiberDescriptor
import ../disciplines/ArityPacket.bend as ArityPacket
import ../encoding/Construct.bend as Encoding
import ../realization/Bank.bend as Bank
import ../structure/Name.bend as Name
import ../structure/Metadata.bend as Metadata
import ../structure/Raw.bend as Raw
import ../vocabulary/Formula.bend as Formula
import ../vocabulary/FormulaEquality.bend as Equality
import ../reification/Tags.bend as Tags
import ../../DPGraph/semantic/Function.bend as Fn
import ../../DPGraph/semantic/Graph.bend as Graph
import ../../DPGraph/semantic/Diagram.bend as Diagram
import ../../DPGraph/ambient/Vertex.bend as Vertex
import ../../DPGraph/referent/Image.bend as Image

import ./Canonical.bend as Canonical

def value(-X: Data, fallback: X, option: Maybe<&2,X>) -> X:
  match option:
    case None{}: fallback
    case Some{x}: x

def some_equal(-X: Data, -x: X, -y: X, same: {Some{x} == Some{y} : Maybe<&2,X>}) -> {x == y : X}:
  Equal.cong(Maybe<&2,X>,X,value(X,x),Some{x},Some{y},same)

def registered(-S: Data, -A: @p: S -> Data, -R: @p: S -> Data, -V: Data, -E: Data,
    -arity: @p: S -> Graph.Shape<A(p),R(p)>, -shape: Graph.Shape<V,E>, -P: @p: S -> @b: Graph.Code<A(p),R(p),V,E> -> Type, +c: Formula.Code<S,A,R,V,E>,
    proof: Formula.Valid(S,A,R,arity,V,E,shape,c) & P(Formula.symbol(S,A,R,V,E,c),Formula.binding(S,A,R,V,E,c))) -> Typed.Member(S,A,R,V,E,P,c):
  match c:
    case Formula.Formula{p,b}:
      match proof:
        case (valid,member): member

# This helper avoids evaluating the erased source decoder at runtime.
def registered_equal(-S: Data, -A: @p: S -> Data, -R: @p: S -> Data, -V: Data, -E: Data,
    -arity: @p: S -> Graph.Shape<A(p),R(p)>, -shape: Graph.Shape<V,E>, -P: @p: S -> @b: Graph.Code<A(p),R(p),V,E> -> Type, -old: Formula.Code<S,A,R,V,E>, +actual: Formula.Code<S,A,R,V,E>,
    same: {old == actual : Formula.Code<S,A,R,V,E>}) ->
    (Formula.Valid(S,A,R,arity,V,E,shape,old) & P(Formula.symbol(S,A,R,V,E,old),Formula.binding(S,A,R,V,E,old))) -> Typed.Member(S,A,R,V,E,P,actual):
  +back: {actual == old : Formula.Code<S,A,R,V,E>} = Equal.sym(Formula.Code<S,A,R,V,E>,old,actual,same)
  %back : (Formula.Valid(S,A,R,arity,V,E,shape,_) & P(Formula.symbol(S,A,R,V,E,_),Formula.binding(S,A,R,V,E,_))) -> Typed.Member(S,A,R,V,E,P,actual)
  proof => registered(S,A,R,V,E,arity,shape,P,actual,proof)

# Soundness consumes decoded typed membership and returns source membership.
# [proof->req~formalcd-metamodel-realization~1]
def sound(-V: Data, -E: Data, -F: Data, -S: Data, -A: @s: S -> Data, -R: @s: S -> Data, +shape: Graph.Shape<V,E>,
    -decode: F -> Formula.Code<S,A,R,V,E>, -evaluate: @f: F -> R(Formula.symbol(S,A,R,V,E,decode(f))) -> E, -arity: @p: S -> Graph.Shape<A(p),R(p)>, -P: @p: S -> @b: Graph.Code<A(p),R(p),V,E> -> Type,
    registered: @+f: F -> (Formula.Valid(S,A,R,arity,V,E,shape,decode(f)) & P(Formula.symbol(S,A,R,V,E,decode(f)),Formula.binding(S,A,R,V,E,decode(f)))),
    ext: Diagram.Extensional(S,A,R,V,E,P), +symbol: S, +binding: Graph.Code<A(symbol),R(symbol),V,E>,
    declared: Diagram.Declared(S,A,R,arity,V,E,shape,Membership.declarations(Tags.Object<V,E,F,S>,S,A,R,V,E,Packet.packet(V,E,F,S,A,R,shape,decode,evaluate),Descriptor.code(V,E,F,S,A,R,shape,decode,evaluate)),symbol,binding)) -> P(symbol,binding):
  match declared:
    case (valid,Membership.Member{object,candidate,selected,same}):
      Typed.transport(S,A,R,V,E,P,candidate,Formula.Formula{symbol,binding},ext,same,
        registered_equal(S,A,R,V,E,arity,shape,P,decode(Vertex.unbox(F,object)),candidate,some_equal(Formula.Code<S,A,R,V,E>,decode(Vertex.unbox(F,object)),candidate,selected))(registered(Vertex.unbox(F,object))))

def candidate_same(-S: Data, -A: @p: S -> Data, -R: @p: S -> Data, -V: Data, -E: Data,
    -old: Formula.Code<S,A,R,V,E>, +actual: Formula.Code<S,A,R,V,E>, +query: Formula.Code<S,A,R,V,E>, path: {actual == old : Formula.Code<S,A,R,V,E>}) ->
    Formula.Same(S,A,R,V,E,old,query) -> Formula.Same(S,A,R,V,E,actual,query):
  %path : Formula.Same(S,A,R,V,E,_,query) -> Formula.Same(S,A,R,V,E,actual,query)
  proof => proof

def introduce_at(-V: Data, -E: Data, -F: Data, -S: Data, -A: @s: S -> Data, -R: @s: S -> Data, +shape: Graph.Shape<V,E>,
    -decode: F -> Formula.Code<S,A,R,V,E>, -evaluate: @f: F -> R(Formula.symbol(S,A,R,V,E,decode(f))) -> E, +query: Formula.Code<S,A,R,V,E>, +f: F, same: Formula.Same(S,A,R,V,E,decode(f),query),
    actual: &c: Formula.Code<S,A,R,V,E> -> {c == decode(f) : Formula.Code<S,A,R,V,E>}) -> Membership.Member<Tags.Object<V,E,F,S>,S,A,R,V,E,Packet.packet(V,E,F,S,A,R,shape,decode,evaluate),Descriptor.code(V,E,F,S,A,R,shape,decode,evaluate),query>:
  match actual:
    case (c,path):
      +c: Formula.Code<S,A,R,V,E> = c
      +path: {c == decode(f) : Formula.Code<S,A,R,V,E>} = path
      Membership.Member{Vertex.Box{f},c,Descriptor.selected(V,E,F,S,A,R,shape,decode,evaluate,Vertex.Box{f},c,path),candidate_same(S,A,R,V,E,decode(f),c,query,path,same)}

def covered(-V: Data, -E: Data, -F: Data, -S: Data, -A: @s: S -> Data, -R: @s: S -> Data, +shape: Graph.Shape<V,E>,
    -decode: F -> Formula.Code<S,A,R,V,E>, -evaluate: @f: F -> R(Formula.symbol(S,A,R,V,E,decode(f))) -> E, +query: Formula.Code<S,A,R,V,E>,
    live: @+f: F -> (&c: Formula.Code<S,A,R,V,E> -> {c == decode(f) : Formula.Code<S,A,R,V,E>}),
    found: &f: F -> Formula.Same(S,A,R,V,E,decode(f),query)) -> Membership.Member<Tags.Object<V,E,F,S>,S,A,R,V,E,Packet.packet(V,E,F,S,A,R,shape,decode,evaluate),Descriptor.code(V,E,F,S,A,R,shape,decode,evaluate),query>:
  match found:
    case (f,same):
      +f: F = f
      introduce_at(V,E,F,S,A,R,shape,decode,evaluate,query,f,same,live(f))

# Completeness consumes source typed membership and returns decoded membership.
# Query validity is used once by the unchanged bank coverage certificate.
# [proof->req~formalcd-metamodel-realization~1]
def complete(-V: Data, -E: Data, -F: Data, -S: Data, -A: @s: S -> Data, -R: @s: S -> Data, +shape: Graph.Shape<V,E>,
    -decode: F -> Formula.Code<S,A,R,V,E>, -evaluate: @f: F -> R(Formula.symbol(S,A,R,V,E,decode(f))) -> E, -arity: @p: S -> Graph.Shape<A(p),R(p)>, -P: @p: S -> @b: Graph.Code<A(p),R(p),V,E> -> Type,
    live: @+f: F -> (&c: Formula.Code<S,A,R,V,E> -> {c == decode(f) : Formula.Code<S,A,R,V,E>}),
    covers: @+c: Formula.Code<S,A,R,V,E> -> Formula.Valid(S,A,R,arity,V,E,shape,c) -> P(Formula.symbol(S,A,R,V,E,c),Formula.binding(S,A,R,V,E,c)) -> (&f: F -> Formula.Same(S,A,R,V,E,decode(f),c)),
    +symbol: S, +binding: Graph.Code<A(symbol),R(symbol),V,E>, declared: Diagram.Declared(S,A,R,arity,V,E,shape,P,symbol,binding)) -> Membership.declarations(Tags.Object<V,E,F,S>,S,A,R,V,E,Packet.packet(V,E,F,S,A,R,shape,decode,evaluate),Descriptor.code(V,E,F,S,A,R,shape,decode,evaluate),symbol,binding):
  match declared:
    case (valid,member): covered(V,E,F,S,A,R,shape,decode,evaluate,Formula.Formula{symbol,binding},live,covers(Formula.Formula{symbol,binding},valid,member))
