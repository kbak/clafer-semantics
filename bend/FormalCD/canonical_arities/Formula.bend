import Base
import ./Packet.bend as SourcePacket
import ./Context.bend as Source
import ./Fiber.bend as Fiber
import ./Descriptor.bend as Canonical
import ./Targets.bend as Targets
import ../disciplines/DescriptorFold.bend as Fold
import ../realization/Arguments.bend as Arguments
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
import ../../DPGraph/span/Span.bend as Raw

def action(-F: Data, -E: Data, -I: @f: F -> Data, eval: @f: F -> I(f) -> E,
    h: Vertex.Box<Dependent.Head<F,I>>) -> E:
  Dependent.apply(F,E,I,eval,Vertex.unbox(Dependent.Head<F,I>,h))

# [proof->req~formalcd-metamodel-realization~1]
def forward_value(-V: Data, -E: Data, -F: Data, -S: Data, -A: @s: S -> Data, -R: @s: S -> Data, +shape: Graph.Shape<V,E>,
    -decode: F -> Formula.Code<S,A,R,V,E>, -evaluate: @f: F -> R(Formula.symbol(S,A,R,V,E,decode(f))) -> E, +f: Vertex.Box<F>, +c: Formula.Code<S,A,R,V,E>, +same: {c == decode(Vertex.unbox(F,f)) : Formula.Code<S,A,R,V,E>},
    +l: Fiber.Fiber(F,E,x => R(Formula.symbol(S,A,R,V,E,decode(x))),evaluate,f), +i: Vertex.Box<R(Formula.symbol(S,A,R,V,E,decode(Vertex.unbox(F,f))))>,
    at: Descriptor.IndexAt(Tags.Object<V,E,F,S>,S,A,R,V,E,SourcePacket.packet(V,E,F,S,A,R,shape,decode,evaluate),Canonical.code(V,E,F,S,A,R,shape,decode,evaluate),f,l,i),
    target: {evaluate(Vertex.unbox(F,f),Vertex.unbox(R(Formula.symbol(S,A,R,V,E,decode(Vertex.unbox(F,f)))),i)) == action(F,E,x => R(Formula.symbol(S,A,R,V,E,decode(x))),evaluate,Fiber.head(F,E,x => R(Formula.symbol(S,A,R,V,E,decode(x))),evaluate,f,l)) : E}, exact: Arguments.Exact<F,S,A,R,V,E,decode,evaluate>) ->
    (Descriptor.IndexAt(Tags.Object<V,E,F,S>,S,A,R,V,E,SourcePacket.packet(V,E,F,S,A,R,shape,decode,evaluate),Canonical.code(V,E,F,S,A,R,shape,decode,evaluate),f,l,i) & Descriptor.ArgumentValue(Tags.Object<V,E,F,S>,S,A,R,V,E,SourcePacket.packet(V,E,F,S,A,R,shape,decode,evaluate),Canonical.code(V,E,F,S,A,R,shape,decode,evaluate),Source.code(V,E,F,S),f,l,i)):
  match f:
    case Vertex.Box{x}:
      match i:
        case Vertex.Box{e}:
          (at,Vertex.Box{Targets.observed(V,E,F,S,A,R,Vertex.Box<Dependent.Head<F,x => R(Formula.symbol(S,A,R,V,E,decode(x)))>>,action(F,E,x => R(Formula.symbol(S,A,R,V,E,decode(x))),evaluate),c,decode(Vertex.unbox(F,f)),same)(Vertex.unbox(R(Formula.symbol(S,A,R,V,E,decode(Vertex.unbox(F,f)))),i),Fiber.head(F,E,x => R(Formula.symbol(S,A,R,V,E,decode(x))),evaluate,f,l),
            Targets.result(R(Formula.symbol(S,A,R,V,E,decode(Vertex.unbox(F,f)))),E,Graph.edge_code(A(Formula.symbol(S,A,R,V,E,decode(Vertex.unbox(F,f)))),R(Formula.symbol(S,A,R,V,E,decode(Vertex.unbox(F,f)))),V,E,Formula.binding(S,A,R,V,E,decode(Vertex.unbox(F,f)))),Vertex.unbox(R(Formula.symbol(S,A,R,V,E,decode(Vertex.unbox(F,f)))),i),evaluate(Vertex.unbox(F,f),Vertex.unbox(R(Formula.symbol(S,A,R,V,E,decode(Vertex.unbox(F,f)))),i)),action(F,E,x => R(Formula.symbol(S,A,R,V,E,decode(x))),evaluate,Fiber.head(F,E,x => R(Formula.symbol(S,A,R,V,E,decode(x))),evaluate,f,l)),target,
              Arguments.target_exact(F,S,A,R,V,E,decode,evaluate,exact,Vertex.unbox(F,f),Vertex.unbox(R(Formula.symbol(S,A,R,V,E,decode(Vertex.unbox(F,f)))),i))))})

# [proof->req~formalcd-metamodel-realization~1]
def forward_packet(-V: Data, -E: Data, -F: Data, -S: Data, -A: @s: S -> Data, -R: @s: S -> Data, +shape: Graph.Shape<V,E>,
    -decode: F -> Formula.Code<S,A,R,V,E>, -evaluate: @f: F -> R(Formula.symbol(S,A,R,V,E,decode(f))) -> E, +f: Vertex.Box<F>, +c: Formula.Code<S,A,R,V,E>, +same: {c == decode(Vertex.unbox(F,f)) : Formula.Code<S,A,R,V,E>},
    +l: Fiber.Fiber(F,E,x => R(Formula.symbol(S,A,R,V,E,decode(x))),evaluate,f), +i: Vertex.Box<R(Formula.symbol(S,A,R,V,E,decode(Vertex.unbox(F,f))))>,
    at: Descriptor.IndexAt(Tags.Object<V,E,F,S>,S,A,R,V,E,SourcePacket.packet(V,E,F,S,A,R,shape,decode,evaluate),Canonical.code(V,E,F,S,A,R,shape,decode,evaluate),f,l,i),
    target: {evaluate(Vertex.unbox(F,f),Vertex.unbox(R(Formula.symbol(S,A,R,V,E,decode(Vertex.unbox(F,f)))),i)) == action(F,E,x => R(Formula.symbol(S,A,R,V,E,decode(x))),evaluate,Fiber.head(F,E,x => R(Formula.symbol(S,A,R,V,E,decode(x))),evaluate,f,l)) : E}, exact: Arguments.Exact<F,S,A,R,V,E,decode,evaluate>) ->
    &e: Vertex.Box<R(Formula.symbol(S,A,R,V,E,decode(Vertex.unbox(F,f))))> ->
      (Descriptor.IndexAt(Tags.Object<V,E,F,S>,S,A,R,V,E,SourcePacket.packet(V,E,F,S,A,R,shape,decode,evaluate),Canonical.code(V,E,F,S,A,R,shape,decode,evaluate),f,l,e) & Descriptor.ArgumentValue(Tags.Object<V,E,F,S>,S,A,R,V,E,SourcePacket.packet(V,E,F,S,A,R,shape,decode,evaluate),Canonical.code(V,E,F,S,A,R,shape,decode,evaluate),Source.code(V,E,F,S),f,l,e)):
  match f:
    case Vertex.Box{x}:
      match i:
        case Vertex.Box{e}: (i,forward_value(V,E,F,S,A,R,shape,decode,evaluate,f,c,same,l,i,at,target,exact))

# [proof->req~formalcd-metamodel-realization~1]
def forward_result(-V: Data, -E: Data, -F: Data, -S: Data, -A: @s: S -> Data, -R: @s: S -> Data, +shape: Graph.Shape<V,E>,
    -decode: F -> Formula.Code<S,A,R,V,E>, -evaluate: @f: F -> R(Formula.symbol(S,A,R,V,E,decode(f))) -> E, +f: Vertex.Box<F>, +c: Formula.Code<S,A,R,V,E>, +same: {c == decode(Vertex.unbox(F,f)) : Formula.Code<S,A,R,V,E>},
    +l: Fiber.Fiber(F,E,x => R(Formula.symbol(S,A,R,V,E,decode(x))),evaluate,f), exact: Arguments.Exact<F,S,A,R,V,E,decode,evaluate>) ->
    &e: Vertex.Box<R(Formula.symbol(S,A,R,V,E,decode(Vertex.unbox(F,f))))> ->
      (Descriptor.IndexAt(Tags.Object<V,E,F,S>,S,A,R,V,E,SourcePacket.packet(V,E,F,S,A,R,shape,decode,evaluate),Canonical.code(V,E,F,S,A,R,shape,decode,evaluate),f,l,e) & Descriptor.ArgumentValue(Tags.Object<V,E,F,S>,S,A,R,V,E,SourcePacket.packet(V,E,F,S,A,R,shape,decode,evaluate),Canonical.code(V,E,F,S,A,R,shape,decode,evaluate),Source.code(V,E,F,S),f,l,e)):
  forward_packet(V,E,F,S,A,R,shape,decode,evaluate,f,c,same,l,Fiber.index(F,E,x => R(Formula.symbol(S,A,R,V,E,decode(x))),evaluate,f,l),{==},Fiber.target_action(F,E,x => R(Formula.symbol(S,A,R,V,E,decode(x))),evaluate,f,l),exact)

# [proof->req~formalcd-metamodel-realization~1]
def forward(-V: Data, -E: Data, -F: Data, -S: Data, -A: @s: S -> Data, -R: @s: S -> Data, +shape: Graph.Shape<V,E>,
    -decode: F -> Formula.Code<S,A,R,V,E>, -evaluate: @f: F -> R(Formula.symbol(S,A,R,V,E,decode(f))) -> E, +f: Vertex.Box<F>, +c: Formula.Code<S,A,R,V,E>, +same: {c == decode(Vertex.unbox(F,f)) : Formula.Code<S,A,R,V,E>}, exact: Arguments.Exact<F,S,A,R,V,E,decode,evaluate>) ->
    Descriptor.Forward(Tags.Object<V,E,F,S>,S,A,R,V,E,SourcePacket.packet(V,E,F,S,A,R,shape,decode,evaluate),Canonical.code(V,E,F,S,A,R,shape,decode,evaluate),Source.code(V,E,F,S),f):
  l => forward_result(V,E,F,S,A,R,shape,decode,evaluate,f,c,same,l,exact)

# [proof->req~formalcd-metamodel-realization~1]
def predicate_at(-V: Data, -E: Data, -F: Data, -S: Data, -A: @s: S -> Data, -R: @s: S -> Data,
    -decode: F -> Formula.Code<S,A,R,V,E>, +f: Vertex.Box<F>, +c: Formula.Code<S,A,R,V,E>,
    +same: {c == decode(Vertex.unbox(F,f)) : Formula.Code<S,A,R,V,E>}, +h: Vertex.Box<Vertex.Box<F>>,
    owned: {Vertex.unbox(Vertex.Box<F>,h) == f : Vertex.Box<F>}) ->
    {Tags.Symbol{Formula.symbol(S,A,R,V,E,decode(Vertex.unbox(F,Vertex.unbox(Vertex.Box<F>,h))))} == Tags.Symbol{Formula.symbol(S,A,R,V,E,c)} : Tags.Object<V,E,F,S>}:
  Equal.trans(Tags.Object<V,E,F,S>,Tags.Symbol{Formula.symbol(S,A,R,V,E,decode(Vertex.unbox(F,Vertex.unbox(Vertex.Box<F>,h))))},Tags.Symbol{Formula.symbol(S,A,R,V,E,decode(Vertex.unbox(F,f)))},Tags.Symbol{Formula.symbol(S,A,R,V,E,c)},
    Equal.cong(Vertex.Box<F>,Tags.Object<V,E,F,S>,x => Tags.Symbol{Formula.symbol(S,A,R,V,E,decode(Vertex.unbox(F,x)))},Vertex.unbox(Vertex.Box<F>,h),f,owned),
    Equal.cong(Formula.Code<S,A,R,V,E>,Tags.Object<V,E,F,S>,x => Tags.Symbol{Formula.symbol(S,A,R,V,E,x)},decode(Vertex.unbox(F,f)),c,Equal.sym(Formula.Code<S,A,R,V,E>,c,decode(Vertex.unbox(F,f)),same)))

def pred_target(-S: Data, -A: @s: S -> Data, -R: @s: S -> Data, -V: Data, -E: Data, -F: Data,
    decode: F -> Formula.Code<S,A,R,V,E>, h: Vertex.Box<Vertex.Box<F>>) -> Vertex.Box<S>:
  Vertex.Box{Formula.symbol(S,A,R,V,E,decode(Vertex.unbox(F,Vertex.unbox(Vertex.Box<F>,h))))}

def pred_span(-S: Data, -A: @s: S -> Data, -R: @s: S -> Data, -V: Data, -E: Data, -F: Data,
    -decode: F -> Formula.Code<S,A,R,V,E>) -> Raw.Code<Vertex.Box<F>,Vertex.Box<S>,Vertex.Box<Vertex.Box<F>>>:
  Raw.Code{Fn.Code{Vertex.unbox(Vertex.Box<F>)},Fn.Code{pred_target(S,A,R,V,E,F,decode)}}

# The explicit projection helpers expose precisely the original encoded pred span.
# [proof->req~formalcd-metamodel-realization~1]
def pred_span_exact(-V: Data, -E: Data, -F: Data, -S: Data, -A: @s: S -> Data, -R: @s: S -> Data, +shape: Graph.Shape<V,E>,
    -decode: F -> Formula.Code<S,A,R,V,E>, -evaluate: @f: F -> R(Formula.symbol(S,A,R,V,E,decode(f))) -> E) ->
    {pred_span(S,A,R,V,E,F,decode) == Packet.pred_span(Tags.Object<V,E,F,S>,SourcePacket.packet(V,E,F,S,A,R,shape,decode,evaluate)) : Raw.Code<Vertex.Box<F>,Vertex.Box<S>,Vertex.Box<Vertex.Box<F>>>}:
  {==}

# [proof->req~formalcd-metamodel-realization~1]
def predicate_read(-V: Data, -E: Data, -F: Data, -S: Data, -A: @s: S -> Data, -R: @s: S -> Data,
    -decode: F -> Formula.Code<S,A,R,V,E>, +f: Vertex.Box<F>, +c: Formula.Code<S,A,R,V,E>,
    +same: {c == decode(Vertex.unbox(F,f)) : Formula.Code<S,A,R,V,E>},
    +l: Family.Fiber<Vertex.Box<F>,Vertex.Box<S>,Vertex.Box<Vertex.Box<F>>,pred_span(S,A,R,V,E,F,decode),f>) ->
    {Tags.Symbol{Formula.symbol(S,A,R,V,E,decode(Vertex.unbox(F,Vertex.unbox(Vertex.Box<F>,Family.index(Vertex.Box<F>,Vertex.Box<S>,Vertex.Box<Vertex.Box<F>>,pred_span(S,A,R,V,E,F,decode),f,l)))))} == Tags.Symbol{Formula.symbol(S,A,R,V,E,c)} : Tags.Object<V,E,F,S>}:
  match l:
    case Family.Fiber{h,owned}: predicate_at(V,E,F,S,A,R,decode,f,c,same,h,owned)

# [proof->req~formalcd-metamodel-realization~1]
def predicate(-V: Data, -E: Data, -F: Data, -S: Data, -A: @s: S -> Data, -R: @s: S -> Data, +shape: Graph.Shape<V,E>,
    -decode: F -> Formula.Code<S,A,R,V,E>, -evaluate: @f: F -> R(Formula.symbol(S,A,R,V,E,decode(f))) -> E, +f: Vertex.Box<F>, +c: Formula.Code<S,A,R,V,E>, +same: {c == decode(Vertex.unbox(F,f)) : Formula.Code<S,A,R,V,E>}, +l: Packet.pred_Fiber(Tags.Object<V,E,F,S>,SourcePacket.packet(V,E,F,S,A,R,shape,decode,evaluate),f)) ->
    Old.PredValue(Tags.Object<V,E,F,S>,S,A,R,V,E,Source.code(V,E,F,S),SourcePacket.packet(V,E,F,S,A,R,shape,decode,evaluate),f,c,l):
  predicate_read(V,E,F,S,A,R,decode,f,c,same,l)

# [proof->req~formalcd-metamodel-realization~1]
def valid(-V: Data, -E: Data, -F: Data, -S: Data, -A: @s: S -> Data, -R: @s: S -> Data, +shape: Graph.Shape<V,E>,
    -decode: F -> Formula.Code<S,A,R,V,E>, -evaluate: @f: F -> R(Formula.symbol(S,A,R,V,E,decode(f))) -> E, -arity: @s: S -> Graph.Shape<A(s),R(s)>, +f: Vertex.Box<F>, +c: Formula.Code<S,A,R,V,E>, +same: {c == decode(Vertex.unbox(F,f)) : Formula.Code<S,A,R,V,E>},
    valid: Formula.Valid(S,A,R,arity,V,E,shape,decode(Vertex.unbox(F,f))), exact: Arguments.Exact<F,S,A,R,V,E,decode,evaluate>) ->
    Descriptor.ValidAt<Tags.Object<V,E,F,S>,S,A,R,V,E,arity,shape,Source.code(V,E,F,S),SourcePacket.packet(V,E,F,S,A,R,shape,decode,evaluate),Canonical.code(V,E,F,S,A,R,shape,decode,evaluate),f>:
  Descriptor.ValidAt{c,Canonical.selected(V,E,F,S,A,R,shape,decode,evaluate,f,c,same),
    Fold.equal_valid(S,A,R,arity,V,E,shape,decode(Vertex.unbox(F,f)),c,Equal.sym(Formula.Code<S,A,R,V,E>,c,decode(Vertex.unbox(F,f)),same),valid),
    forward(V,E,F,S,A,R,shape,decode,evaluate,f,c,same,exact),Canonical.backward(V,E,F,S,A,R,shape,decode,evaluate,f),Canonical.injective(V,E,F,S,A,R,shape,decode,evaluate,f),Canonical.coherent(V,E,F,S,A,R,shape,decode,evaluate,f),
    Family.Fiber{Vertex.Box{f},{==}},l => predicate(V,E,F,S,A,R,shape,decode,evaluate,f,c,same,l)}

# Observation and validity concern the same fixed effective-bank decoder.
# [proof->req~formalcd-metamodel-realization~1]
def observed(-V: Data, -E: Data, -F: Data, -S: Data, -A: @s: S -> Data, -R: @s: S -> Data, +shape: Graph.Shape<V,E>,
    -decode: F -> Formula.Code<S,A,R,V,E>, -evaluate: @f: F -> R(Formula.symbol(S,A,R,V,E,decode(f))) -> E, -arity: @s: S -> Graph.Shape<A(s),R(s)>, +f: Vertex.Box<F>,
    live: &c: Formula.Code<S,A,R,V,E> -> {c == decode(Vertex.unbox(F,f)) : Formula.Code<S,A,R,V,E>},
    admitted: Formula.Valid(S,A,R,arity,V,E,shape,decode(Vertex.unbox(F,f))), exact: Arguments.Exact<F,S,A,R,V,E,decode,evaluate>) ->
    Descriptor.ValidAt<Tags.Object<V,E,F,S>,S,A,R,V,E,arity,shape,Source.code(V,E,F,S),SourcePacket.packet(V,E,F,S,A,R,shape,decode,evaluate),Canonical.code(V,E,F,S,A,R,shape,decode,evaluate),f>:
  match live:
    case (c,same): valid(V,E,F,S,A,R,shape,decode,evaluate,arity,f,c,same,admitted,exact)
