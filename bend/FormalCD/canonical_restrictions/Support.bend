import Base
import ../canonical_arities/Packet.bend as SourcePacket
import ../canonical_arities/Fiber.bend as Fiber
import ../disciplines/ArityPacket.bend as Packet
import ../realization/Conditions.bend as Conditions
import ../vocabulary/Formula.bend as Formula
import ../reification/Tags.bend as Tags
import ../../DPGraph/predicates/Unary.bend as Unary
import ../../DPGraph/semantic/Graph.bend as Graph
import ../../DPGraph/ambient/Vertex.bend as Vertex
import ../../DPGraph/family/Dependent.bend as Dependent
import ../../DPGraph/family/Family.bend as Family

# SoSyM Figure 21c and B.1 Definitions 3–5: args is total exactly when every
# declared formula has an original arity-arrow occurrence. No model, arity
# admission, finite-domain, or target-value condition is assumed here.

def Inhabited(-F: Data, -I: @f: F -> Data) -> Type:
  @+f: F -> (&i: I(f) -> Unit)

def witness(-F: Data, -E: Data, -I: @f: F -> Data, -eval: @f: F -> I(f) -> E,
    +f: Vertex.Box<F>, +i: Vertex.Box<I(Vertex.unbox(F,f))>) ->
    &h: Vertex.Box<Dependent.Head<F,I>> -> Family.Member(Vertex.Box<F>,Vertex.Box<E>,Vertex.Box<Dependent.Head<F,I>>,Fiber.span(F,E,I,eval),f,h):
  Unary.total_of_fibers_at(Vertex.Box<F>,Vertex.Box<E>,Vertex.Box<Dependent.Head<F,I>>,Fiber.span(F,E,I,eval),f,Fiber.backward(F,E,I,eval,f,i))

def witness_from(-F: Data, -E: Data, -I: @f: F -> Data, -eval: @f: F -> I(f) -> E,
    +f: Vertex.Box<F>, input: &i: I(Vertex.unbox(F,f)) -> Unit) ->
    &h: Vertex.Box<Dependent.Head<F,I>> -> Family.Member(Vertex.Box<F>,Vertex.Box<E>,Vertex.Box<Dependent.Head<F,I>>,Fiber.span(F,E,I,eval),f,h):
  match input:
    case (i,done): witness(F,E,I,eval,f,Vertex.Box{i})

# [proof->req~formalcd-realization-boundaries~1]
# [proof->req~predicate-unary-maps~1]
def total_of_inhabited(-F: Data, -E: Data, -I: @f: F -> Data, -eval: @f: F -> I(f) -> E,
    support: Inhabited(F,I)) -> Unary.Total(Vertex.Box<F>,Vertex.Box<E>,Vertex.Box<Dependent.Head<F,I>>,Fiber.span(F,E,I,eval)):
  f => witness_from(F,E,I,eval,f,support(Vertex.unbox(F,f)))

def index_witness(-F: Data, -I: @f: F -> Data, +f: F, input: Vertex.Box<I(f)>) -> &i: I(f) -> Unit:
  match input:
    case Vertex.Box{i}: (i,Unit{})

def recovered(-F: Data, -E: Data, -I: @f: F -> Data, -eval: @f: F -> I(f) -> E,
    +f: F, input: &h: Vertex.Box<Dependent.Head<F,I>> -> Family.Member(Vertex.Box<F>,Vertex.Box<E>,Vertex.Box<Dependent.Head<F,I>>,Fiber.span(F,E,I,eval),Vertex.Box{f},h)) ->
    &i: I(f) -> Unit:
  match input:
    case (h,owned): index_witness(F,I,f,Fiber.index(F,E,I,eval,Vertex.Box{f},Family.Fiber{h,owned}))

# [proof->req~formalcd-realization-boundaries~1]
# [proof->req~predicate-unary-maps~1]
def inhabited_of_total(-F: Data, -E: Data, -I: @f: F -> Data, -eval: @f: F -> I(f) -> E,
    total: Unary.Total(Vertex.Box<F>,Vertex.Box<E>,Vertex.Box<Dependent.Head<F,I>>,Fiber.span(F,E,I,eval))) -> Inhabited(F,I):
  f => recovered(F,E,I,eval,f,total(Vertex.Box{f}))

# The public statements refer to the actual canonical packet's args span.
# [proof->req~formalcd-metamodel-realization~1]
def total_of_supported(-V: Data, -E: Data, -F: Data, -S: Data, -A: @s: S -> Data, -R: @s: S -> Data,
    +shape: Graph.Shape<V,E>, -decode: F -> Formula.Code<S,A,R,V,E>,
    -evaluate: @f: F -> R(Formula.symbol(S,A,R,V,E,decode(f))) -> E,
    support: Conditions.Supported(F,S,A,R,V,E,decode)) ->
    Unary.Total(Packet.Formulas(Tags.Object<V,E,F,S>,SourcePacket.packet(V,E,F,S,A,R,shape,decode,evaluate)),Packet.Maps(Tags.Object<V,E,F,S>,SourcePacket.packet(V,E,F,S,A,R,shape,decode,evaluate)),Packet.args_Head(Tags.Object<V,E,F,S>,SourcePacket.packet(V,E,F,S,A,R,shape,decode,evaluate)),Packet.args_span(Tags.Object<V,E,F,S>,SourcePacket.packet(V,E,F,S,A,R,shape,decode,evaluate))):
  total_of_inhabited(F,E,f => R(Formula.symbol(S,A,R,V,E,decode(f))),evaluate,support)

# [proof->req~formalcd-metamodel-realization~1]
def supported_of_total(-V: Data, -E: Data, -F: Data, -S: Data, -A: @s: S -> Data, -R: @s: S -> Data,
    +shape: Graph.Shape<V,E>, -decode: F -> Formula.Code<S,A,R,V,E>,
    -evaluate: @f: F -> R(Formula.symbol(S,A,R,V,E,decode(f))) -> E,
    total: Unary.Total(Packet.Formulas(Tags.Object<V,E,F,S>,SourcePacket.packet(V,E,F,S,A,R,shape,decode,evaluate)),Packet.Maps(Tags.Object<V,E,F,S>,SourcePacket.packet(V,E,F,S,A,R,shape,decode,evaluate)),Packet.args_Head(Tags.Object<V,E,F,S>,SourcePacket.packet(V,E,F,S,A,R,shape,decode,evaluate)),Packet.args_span(Tags.Object<V,E,F,S>,SourcePacket.packet(V,E,F,S,A,R,shape,decode,evaluate)))) ->
    Conditions.Supported(F,S,A,R,V,E,decode):
  inhabited_of_total(F,E,f => R(Formula.symbol(S,A,R,V,E,decode(f))),evaluate,total)

# The witnesses constructed in the forward direction retain the chosen index.
# [proof->req~span-family-correspondence~1]
def witness_index(-F: Data, -E: Data, -I: @f: F -> Data, -eval: @f: F -> I(f) -> E,
    +f: F, +i: I(f)) ->
    {Fiber.index(F,E,I,eval,Vertex.Box{f},Unary.total_to_fibers_at(Vertex.Box<F>,Vertex.Box<E>,Vertex.Box<Dependent.Head<F,I>>,Fiber.span(F,E,I,eval),Vertex.Box{f},witness(F,E,I,eval,Vertex.Box{f},Vertex.Box{i}))) == Vertex.Box{i} : Vertex.Box<I(f)>}:
  {==}

def empty_result(-I: Data, none: I -> Empty, input: &i: I -> Unit) -> Empty:
  match input:
    case (i,done): none(i)

# A particular declared zero-arrow formula refutes total args, even if all
# other formulas have support and every target value happens to coincide.
# [proof->req~formalcd-realization-boundaries~1]
def empty_index_refutes_total(-F: Data, -E: Data, -I: @f: F -> Data, -eval: @f: F -> I(f) -> E,
    +f: F, none: I(f) -> Empty,
    total: Unary.Total(Vertex.Box<F>,Vertex.Box<E>,Vertex.Box<Dependent.Head<F,I>>,Fiber.span(F,E,I,eval))) -> Empty:
  empty_result(I(f),none,recovered(F,E,I,eval,f,total(Vertex.Box{f})))

# [proof->req~formalcd-realization-boundaries~1]
def empty_arity_refutes_total(-V: Data, -E: Data, -F: Data, -S: Data, -A: @s: S -> Data, -R: @s: S -> Data,
    +shape: Graph.Shape<V,E>, -decode: F -> Formula.Code<S,A,R,V,E>,
    -evaluate: @f: F -> R(Formula.symbol(S,A,R,V,E,decode(f))) -> E,
    +f: F, none: R(Formula.symbol(S,A,R,V,E,decode(f))) -> Empty,
    total: Unary.Total(Packet.Formulas(Tags.Object<V,E,F,S>,SourcePacket.packet(V,E,F,S,A,R,shape,decode,evaluate)),Packet.Maps(Tags.Object<V,E,F,S>,SourcePacket.packet(V,E,F,S,A,R,shape,decode,evaluate)),Packet.args_Head(Tags.Object<V,E,F,S>,SourcePacket.packet(V,E,F,S,A,R,shape,decode,evaluate)),Packet.args_span(Tags.Object<V,E,F,S>,SourcePacket.packet(V,E,F,S,A,R,shape,decode,evaluate)))) -> Empty:
  empty_index_refutes_total(F,E,f => R(Formula.symbol(S,A,R,V,E,decode(f))),evaluate,f,none,total)

def empty_support_at(-S: Data, -A: @s: S -> Data, -R: @s: S -> Data, -V: Data, -E: Data,
    -decode: Empty -> Formula.Code<S,A,R,V,E>, +f: Empty) ->
    &i: R(Formula.symbol(S,A,R,V,E,decode(f))) -> Unit:
  match f:

# The empty effective bank is supported without choosing a formula or arrow.
# [proof->req~formalcd-realization-boundaries~1]
def empty_supported(-S: Data, -A: @s: S -> Data, -R: @s: S -> Data, -V: Data, -E: Data,
    -decode: Empty -> Formula.Code<S,A,R,V,E>) -> Conditions.Supported(Empty,S,A,R,V,E,decode):
  empty_support_at(S,A,R,V,E,decode)

# [proof->req~formalcd-realization-boundaries~1]
def empty_total(-V: Data, -E: Data, -S: Data, -A: @s: S -> Data, -R: @s: S -> Data,
    +shape: Graph.Shape<V,E>, -decode: Empty -> Formula.Code<S,A,R,V,E>,
    -evaluate: @f: Empty -> R(Formula.symbol(S,A,R,V,E,decode(f))) -> E) ->
    Unary.Total(Packet.Formulas(Tags.Object<V,E,Empty,S>,SourcePacket.packet(V,E,Empty,S,A,R,shape,decode,evaluate)),Packet.Maps(Tags.Object<V,E,Empty,S>,SourcePacket.packet(V,E,Empty,S,A,R,shape,decode,evaluate)),Packet.args_Head(Tags.Object<V,E,Empty,S>,SourcePacket.packet(V,E,Empty,S,A,R,shape,decode,evaluate)),Packet.args_span(Tags.Object<V,E,Empty,S>,SourcePacket.packet(V,E,Empty,S,A,R,shape,decode,evaluate))):
  total_of_supported(V,E,Empty,S,A,R,shape,decode,evaluate,empty_supported(S,A,R,V,E,decode))
