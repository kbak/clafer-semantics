import Base
import ./Source.bend as Source
import ../canonical_arities/Packet.bend as SourcePacket
import ../disciplines/ArityPacket.bend as Packet
import ../vocabulary/Formula.bend as Formula
import ../reification/Tags.bend as Tags
import ../../DPGraph/semantic/Graph.bend as Graph
import ./KeyIso.bend as KeyIso
import ../canonical_arities/Fiber.bend as Fiber
import ../../DPGraph/ambient/Vertex.bend as Vertex
import ../../DPGraph/ambient/Arrow.bend as Arrow
import ../../DPGraph/family/Dependent.bend as Dependent
import ../../DPGraph/family/Family.bend as Family
import ../../DPGraph/bagkeys/Fiber.bend as BagFiber
import ../../DPGraph/bagkeys/Bag.bend as Bag
import ../../DPGraph/span/Span.bend as Raw
import ../../DPGraph/admitted/Span.bend as Ends
import ../../DPGraph/semantic/Function.bend as Fn
import ../../DPGraph/isomorphism/Iso.bend as Iso

def bag_span(-F: Data, -E: Data, -I: @f: F -> Data, -eval: @f: F -> I(f) -> E, +f: F) -> Raw.Code<Unit,Vertex.Box<E>,Fiber.Fiber(F,E,I,eval,Vertex.Box{f})>:
  BagFiber.span(Vertex.Box<F>,Vertex.Box<E>,Vertex.Box<Dependent.Head<F,I>>,Fiber.span(F,E,I,eval),Vertex.Box{f})

def encoded_key(-F: Data, -I: @f: F -> Data) -> Fn.Code<Vertex.Box<Dependent.Head<F,I>>,Vertex.Box<Dependent.Head<F,I>>>:
  Arrow.wrap_key(Dependent.Head<F,I>,Dependent.Head<F,I>,Fn.identity(Dependent.Head<F,I>))

def bag_key(-F: Data, -E: Data, -I: @f: F -> Data, -eval: @f: F -> I(f) -> E, +f: F) -> Fn.Code<Fiber.Fiber(F,E,I,eval,Vertex.Box{f}),Vertex.Box<Dependent.Head<F,I>>>:
  BagFiber.key(Vertex.Box<F>,Vertex.Box<E>,Vertex.Box<Dependent.Head<F,I>>,Vertex.Box<Dependent.Head<F,I>>,Fiber.span(F,E,I,eval),encoded_key(F,I),Vertex.Box{f})

def relation(-F: Data, -E: Data, -I: @f: F -> Data, -eval: @f: F -> I(f) -> E, +f: F) -> Iso.Code<Vertex.Box<I(f)>,Fiber.Fiber(F,E,I,eval,Vertex.Box{f})>:
  KeyIso.relation(Vertex.Box<I(f)>,Fiber.Fiber(F,E,I,eval,Vertex.Box{f}),Vertex.Box<Dependent.Head<F,I>>,Source.key(F,I,f),bag_key(F,E,I,eval,f))

# [proof->req~span-family-correspondence~1]
def forth_rel(-F: Data, -E: Data, -I: @f: F -> Data, -eval: @f: F -> I(f) -> E, +f: F, +i: Vertex.Box<I(f)>) ->
    Iso.Rel<Unit,Vertex.Box<E>,Vertex.Box<I(f)>,Fiber.Fiber(F,E,I,eval,Vertex.Box{f}),Source.span(F,E,I,eval,f),bag_span(F,E,I,eval,f),relation(F,E,I,eval,f),i,Fiber.backward(F,E,I,eval,Vertex.Box{f},i)>:
  match i:
    case Vertex.Box{e}: Iso.Rel{Iso.Witness{{==}},Ends.Ends{{==},{==}}}

def box_eta(-T: Data, +x: Vertex.Box<T>) -> {x == Vertex.Box{Vertex.unbox(T,x)} : Vertex.Box<T>}:
  match x:
    case Vertex.Box{a}: {==}

def packed_source(-F: Data, -I: @f: F -> Data, +f: F, +i: Vertex.Box<I(f)>) ->
    {Source.occurrence(F,I,f,i) == Fiber.unpack_box(F,I,Dependent.Head{Vertex.Box{f},i}) : Vertex.Box<Dependent.Head<F,I>>}:
  match i:
    case Vertex.Box{e}: {==}

def back_key(-F: Data, -E: Data, -I: @f: F -> Data, -eval: @f: F -> I(f) -> E, +f: F, +l: Fiber.Fiber(F,E,I,eval,Vertex.Box{f})) ->
    {Source.occurrence(F,I,f,Fiber.index(F,E,I,eval,Vertex.Box{f},l)) == Vertex.Box{Vertex.unbox(Dependent.Head<F,I>,Fiber.head(F,E,I,eval,Vertex.Box{f},l))} : Vertex.Box<Dependent.Head<F,I>>}:
  Equal.trans(Vertex.Box<Dependent.Head<F,I>>,Source.occurrence(F,I,f,Fiber.index(F,E,I,eval,Vertex.Box{f},l)),Fiber.unpack_box(F,I,Fiber.key(F,E,I,eval,Vertex.Box{f},l)),Vertex.Box{Vertex.unbox(Dependent.Head<F,I>,Fiber.head(F,E,I,eval,Vertex.Box{f},l))},
    packed_source(F,I,f,Fiber.index(F,E,I,eval,Vertex.Box{f},l)),
    Equal.trans(Vertex.Box<Dependent.Head<F,I>>,Fiber.unpack_box(F,I,Fiber.key(F,E,I,eval,Vertex.Box{f},l)),Fiber.head(F,E,I,eval,Vertex.Box{f},l),Vertex.Box{Vertex.unbox(Dependent.Head<F,I>,Fiber.head(F,E,I,eval,Vertex.Box{f},l))},
      Equal.sym(Vertex.Box<Dependent.Head<F,I>>,Fiber.head(F,E,I,eval,Vertex.Box{f},l),Fiber.unpack_box(F,I,Fiber.key(F,E,I,eval,Vertex.Box{f},l)),Fiber.occurrence(F,E,I,eval,Vertex.Box{f},l)),
      box_eta(Dependent.Head<F,I>,Fiber.head(F,E,I,eval,Vertex.Box{f},l))))

# [proof->req~span-family-correspondence~1]
def back_rel(-F: Data, -E: Data, -I: @f: F -> Data, -eval: @f: F -> I(f) -> E, +f: F, +l: Fiber.Fiber(F,E,I,eval,Vertex.Box{f})) ->
    Iso.Rel<Unit,Vertex.Box<E>,Vertex.Box<I(f)>,Fiber.Fiber(F,E,I,eval,Vertex.Box{f}),Source.span(F,E,I,eval,f),bag_span(F,E,I,eval,f),relation(F,E,I,eval,f),Fiber.index(F,E,I,eval,Vertex.Box{f},l),l>:
  Iso.Rel{Iso.Witness{back_key(F,E,I,eval,f,l)},Ends.Ends{{==},
    Equal.cong(E,Vertex.Box<E>,e => Vertex.Box{e},eval(f,Vertex.unbox(I(f),Fiber.index(F,E,I,eval,Vertex.Box{f},l))),Dependent.apply(F,E,I,eval,Vertex.unbox(Dependent.Head<F,I>,Fiber.head(F,E,I,eval,Vertex.Box{f},l))),
      Fiber.target_action(F,E,I,eval,Vertex.Box{f},l))}}

# The actions return actual original occurrences in both directions. Equality
# concerns only their fixed keys; ownership certificates are not extra links.
# [proof->req~formalcd-metamodel-realization~1]
# [proof->req~span-family-correspondence~1]
def bridge(-F: Data, -E: Data, -I: @f: F -> Data, -eval: @f: F -> I(f) -> E, +f: F) ->
    Iso.Iso<Unit,Vertex.Box<E>,Vertex.Box<I(f)>,Fiber.Fiber(F,E,I,eval,Vertex.Box{f}),Vertex.Box<Dependent.Head<F,I>>,Vertex.Box<Dependent.Head<F,I>>,Source.span(F,E,I,eval,f),bag_span(F,E,I,eval,f),Source.key(F,I,f),bag_key(F,E,I,eval,f)>:
  KeyIso.iso(Unit,Vertex.Box<E>,Vertex.Box<I(f)>,Fiber.Fiber(F,E,I,eval,Vertex.Box{f}),Vertex.Box<Dependent.Head<F,I>>,Source.span(F,E,I,eval,f),bag_span(F,E,I,eval,f),Source.key(F,I,f),bag_key(F,E,I,eval,f),
    i => j => (Fiber.backward(F,E,I,eval,Vertex.Box{f},i),(Fiber.backward(F,E,I,eval,Vertex.Box{f},j),(forth_rel(F,E,I,eval,f,i),forth_rel(F,E,I,eval,f,j)))),
    l => m => (Fiber.index(F,E,I,eval,Vertex.Box{f},l),(Fiber.index(F,E,I,eval,Vertex.Box{f},m),(back_rel(F,E,I,eval,f,l),back_rel(F,E,I,eval,f,m)))))

# [impl->req~predicate-key~1]
def Encoded(-F: Data, -E: Data, -I: @f: F -> Data, -eval: @f: F -> I(f) -> E, +f: F, +g: F) -> Type:
  Bag.BagEquiv(Vertex.Box<F>,Vertex.Box<E>,Vertex.Box<Dependent.Head<F,I>>,Vertex.Box<Dependent.Head<F,I>>,Vertex.Box<Dependent.Head<F,I>>,Vertex.Box<Dependent.Head<F,I>>,Fiber.span(F,E,I,eval),Fiber.span(F,E,I,eval),encoded_key(F,I),encoded_key(F,I),Vertex.Box{f},Vertex.Box{g})

# [proof->req~formalcd-realization-boundaries~1]
# [proof->req~predicate-key~1]
def to_encoded(-F: Data, -E: Data, -I: @f: F -> Data, -eval: @f: F -> I(f) -> E, +f: F, +g: F,
    same: Source.SameArguments(F,E,I,eval,f,g)) -> Encoded(F,E,I,eval,f,g):
  Iso.trans(Unit,Vertex.Box<E>,Fiber.Fiber(F,E,I,eval,Vertex.Box{f}),Vertex.Box<I(f)>,Fiber.Fiber(F,E,I,eval,Vertex.Box{g}),Vertex.Box<Dependent.Head<F,I>>,Vertex.Box<Dependent.Head<F,I>>,Vertex.Box<Dependent.Head<F,I>>,bag_span(F,E,I,eval,f),Source.span(F,E,I,eval,f),bag_span(F,E,I,eval,g),bag_key(F,E,I,eval,f),Source.key(F,I,f),bag_key(F,E,I,eval,g),Iso.symm(Unit,Vertex.Box<E>,Vertex.Box<I(f)>,Fiber.Fiber(F,E,I,eval,Vertex.Box{f}),Vertex.Box<Dependent.Head<F,I>>,Vertex.Box<Dependent.Head<F,I>>,Source.span(F,E,I,eval,f),bag_span(F,E,I,eval,f),Source.key(F,I,f),bag_key(F,E,I,eval,f),bridge(F,E,I,eval,f)),Iso.trans(Unit,Vertex.Box<E>,Vertex.Box<I(f)>,Vertex.Box<I(g)>,Fiber.Fiber(F,E,I,eval,Vertex.Box{g}),Vertex.Box<Dependent.Head<F,I>>,Vertex.Box<Dependent.Head<F,I>>,Vertex.Box<Dependent.Head<F,I>>,Source.span(F,E,I,eval,f),Source.span(F,E,I,eval,g),bag_span(F,E,I,eval,g),Source.key(F,I,f),Source.key(F,I,g),bag_key(F,E,I,eval,g),same,bridge(F,E,I,eval,g)))

# [proof->req~formalcd-realization-boundaries~1]
# [proof->req~predicate-key~1]
def from_encoded(-F: Data, -E: Data, -I: @f: F -> Data, -eval: @f: F -> I(f) -> E, +f: F, +g: F,
    same: Encoded(F,E,I,eval,f,g)) -> Source.SameArguments(F,E,I,eval,f,g):
  Iso.trans(Unit,Vertex.Box<E>,Vertex.Box<I(f)>,Fiber.Fiber(F,E,I,eval,Vertex.Box{f}),Vertex.Box<I(g)>,Vertex.Box<Dependent.Head<F,I>>,Vertex.Box<Dependent.Head<F,I>>,Vertex.Box<Dependent.Head<F,I>>,Source.span(F,E,I,eval,f),bag_span(F,E,I,eval,f),Source.span(F,E,I,eval,g),Source.key(F,I,f),bag_key(F,E,I,eval,f),Source.key(F,I,g),bridge(F,E,I,eval,f),Iso.trans(Unit,Vertex.Box<E>,Fiber.Fiber(F,E,I,eval,Vertex.Box{f}),Fiber.Fiber(F,E,I,eval,Vertex.Box{g}),Vertex.Box<I(g)>,Vertex.Box<Dependent.Head<F,I>>,Vertex.Box<Dependent.Head<F,I>>,Vertex.Box<Dependent.Head<F,I>>,bag_span(F,E,I,eval,f),bag_span(F,E,I,eval,g),Source.span(F,E,I,eval,g),bag_key(F,E,I,eval,f),bag_key(F,E,I,eval,g),Source.key(F,I,g),same,Iso.symm(Unit,Vertex.Box<E>,Vertex.Box<I(g)>,Fiber.Fiber(F,E,I,eval,Vertex.Box{g}),Vertex.Box<Dependent.Head<F,I>>,Vertex.Box<Dependent.Head<F,I>>,Source.span(F,E,I,eval,g),bag_span(F,E,I,eval,g),Source.key(F,I,g),bag_key(F,E,I,eval,g),bridge(F,E,I,eval,g))))

# These are the actual packet restrictions used by the full canonical encoding.
# [proof->req~formalcd-metamodel-realization~1]
def to_packet(-V: Data, -E: Data, -F: Data, -S: Data, -A: @s: S -> Data, -R: @s: S -> Data,
    +shape: Graph.Shape<V,E>, -decode: F -> Formula.Code<S,A,R,V,E>,
    -evaluate: @f: F -> R(Formula.symbol(S,A,R,V,E,decode(f))) -> E, +f: F, +g: F,
    same: Source.SameArguments(F,E,x => R(Formula.symbol(S,A,R,V,E,decode(x))),evaluate,f,g)) ->
    Bag.BagEquiv(Packet.Formulas(Tags.Object<V,E,F,S>,SourcePacket.packet(V,E,F,S,A,R,shape,decode,evaluate)),Packet.Maps(Tags.Object<V,E,F,S>,SourcePacket.packet(V,E,F,S,A,R,shape,decode,evaluate)),Packet.args_Head(Tags.Object<V,E,F,S>,SourcePacket.packet(V,E,F,S,A,R,shape,decode,evaluate)),Packet.args_Head(Tags.Object<V,E,F,S>,SourcePacket.packet(V,E,F,S,A,R,shape,decode,evaluate)),Packet.args_Identity(Tags.Object<V,E,F,S>,SourcePacket.packet(V,E,F,S,A,R,shape,decode,evaluate)),Packet.args_Identity(Tags.Object<V,E,F,S>,SourcePacket.packet(V,E,F,S,A,R,shape,decode,evaluate)),Packet.args_span(Tags.Object<V,E,F,S>,SourcePacket.packet(V,E,F,S,A,R,shape,decode,evaluate)),Packet.args_span(Tags.Object<V,E,F,S>,SourcePacket.packet(V,E,F,S,A,R,shape,decode,evaluate)),Packet.args_key(Tags.Object<V,E,F,S>,SourcePacket.packet(V,E,F,S,A,R,shape,decode,evaluate)),Packet.args_key(Tags.Object<V,E,F,S>,SourcePacket.packet(V,E,F,S,A,R,shape,decode,evaluate)),Vertex.Box{f},Vertex.Box{g}):
  to_encoded(F,E,x => R(Formula.symbol(S,A,R,V,E,decode(x))),evaluate,f,g,same)

# [proof->req~formalcd-metamodel-realization~1]
def from_packet(-V: Data, -E: Data, -F: Data, -S: Data, -A: @s: S -> Data, -R: @s: S -> Data,
    +shape: Graph.Shape<V,E>, -decode: F -> Formula.Code<S,A,R,V,E>,
    -evaluate: @f: F -> R(Formula.symbol(S,A,R,V,E,decode(f))) -> E, +f: F, +g: F,
    same: Bag.BagEquiv(Packet.Formulas(Tags.Object<V,E,F,S>,SourcePacket.packet(V,E,F,S,A,R,shape,decode,evaluate)),Packet.Maps(Tags.Object<V,E,F,S>,SourcePacket.packet(V,E,F,S,A,R,shape,decode,evaluate)),Packet.args_Head(Tags.Object<V,E,F,S>,SourcePacket.packet(V,E,F,S,A,R,shape,decode,evaluate)),Packet.args_Head(Tags.Object<V,E,F,S>,SourcePacket.packet(V,E,F,S,A,R,shape,decode,evaluate)),Packet.args_Identity(Tags.Object<V,E,F,S>,SourcePacket.packet(V,E,F,S,A,R,shape,decode,evaluate)),Packet.args_Identity(Tags.Object<V,E,F,S>,SourcePacket.packet(V,E,F,S,A,R,shape,decode,evaluate)),Packet.args_span(Tags.Object<V,E,F,S>,SourcePacket.packet(V,E,F,S,A,R,shape,decode,evaluate)),Packet.args_span(Tags.Object<V,E,F,S>,SourcePacket.packet(V,E,F,S,A,R,shape,decode,evaluate)),Packet.args_key(Tags.Object<V,E,F,S>,SourcePacket.packet(V,E,F,S,A,R,shape,decode,evaluate)),Packet.args_key(Tags.Object<V,E,F,S>,SourcePacket.packet(V,E,F,S,A,R,shape,decode,evaluate)),Vertex.Box{f},Vertex.Box{g})) ->
    Source.SameArguments(F,E,x => R(Formula.symbol(S,A,R,V,E,decode(x))),evaluate,f,g):
  from_encoded(F,E,x => R(Formula.symbol(S,A,R,V,E,decode(x))),evaluate,f,g,same)
