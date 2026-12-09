import Base
import ./Span.bend as Span
import ./Arrow.bend as Arrow
import ./Realization.bend as Realization
import ../ambient/Arrow.bend as RawArrow
import ../ambient/Vertex.bend as Vertex
import ../span/Span.bend as Raw
import ../admitted/Span.bend as Ends
import ../support/Core.bend as Key
import ../semantic/Function.bend as Fn

# An arbitrary original span has a view with exactly its original link carrier.
# This constructor performs no quotienting or choice of representatives.
# [impl->req~span-representation~1]
def semantic(-U: Data,+source: Vertex.Code<U>,+target: Vertex.Code<U>,-H: Data,
    +q: Raw.Code<Vertex.Carrier(U,source),Vertex.Carrier(U,target),H>) -> Span.Code<U>:
  Span.Code{H,Realization.pair(H,U,
    Fn.compose(H,Vertex.Carrier(U,source),U,Raw.source(Vertex.Carrier(U,source),Vertex.Carrier(U,target),H,q),Vertex.embedding(U,source)),
    Fn.compose(H,Vertex.Carrier(U,target),U,Raw.target(Vertex.Carrier(U,source),Vertex.Carrier(U,target),H,q),Vertex.embedding(U,target)))}

def raw(-U: Data,+source: Vertex.Code<U>,+target: Vertex.Code<U>,-H: Data,
    +q: Raw.Code<Vertex.Carrier(U,source),Vertex.Carrier(U,target),H>) -> RawArrow.Code<U>:
  RawArrow.Code{source,target,H,H,q,Fn.identity(H)}

# [impl->req~setmap-semantic-graph~1]
def code(-U: Data,+source: Vertex.Code<U>,+target: Vertex.Code<U>,-H: Data,
    +q: Raw.Code<Vertex.Carrier(U,source),Vertex.Carrier(U,target),H>) -> Arrow.Code<U>:
  Arrow.Code{raw(U,source,target,H,q),semantic(U,source,target,H,q),Fn.identity(Vertex.Box<H>)}

def respect(-A: Data,-B: Data,-H: Data,+q: Raw.Code<A,B,H>,+x: H,+y: H,+same: {x == y : H}) -> Ends.Ends<A,B,H,H,q,q,x,y>:
  match q:
    case Raw.Code{Fn.Code{s},Fn.Code{t}}:
      Ends.Ends{Equal.cong(H,A,s,x,y,same),Equal.cong(H,B,t,x,y,same)}

def identity_forward(-H: Data,+x: Vertex.Box<H>,+y: Vertex.Box<H>,same: Key.Same(Vertex.Box<H>,Vertex.Box<H>,RawArrow.wrap_key(H,H,Fn.identity(H)),x,y)) -> {x == y : Vertex.Box<H>}:
  match x y:
    case Vertex.Box{a} Vertex.Box{b}: same

def identity_backward(-H: Data,+x: Vertex.Box<H>,+y: Vertex.Box<H>,same: {x == y : Vertex.Box<H>}) -> Key.Same(Vertex.Box<H>,Vertex.Box<H>,RawArrow.wrap_key(H,H,Fn.identity(H)),x,y):
  match x y:
    case Vertex.Box{a} Vertex.Box{b}: same

# [proof->req~span-representation~1]
def endpoint_action(-U: Data,+source: Vertex.Code<U>,+target: Vertex.Code<U>,-H: Data,
    +q: Raw.Code<Vertex.Carrier(U,source),Vertex.Carrier(U,target),H>) ->
    Fn.Same(Vertex.Box<H>,Span.Ends<U>,Realization.endpoints(U,raw(U,source,target,H,q)),Fn.compose(Vertex.Box<H>,Vertex.Box<H>,Span.Ends<U>,Fn.identity(Vertex.Box<H>),Span.endpoints(U,semantic(U,source,target,H,q)))):
  match source target:
    case Vertex.Code{A,Fn.Code{a}} Vertex.Code{B,Fn.Code{b}}:
      match q:
        case Raw.Code{Fn.Code{s},Fn.Code{t}}: x => {==}

# [proof->req~span-representation~1]
def realization(-U: Data,+source: Vertex.Code<U>,+target: Vertex.Code<U>,-H: Data,
    +q: Raw.Code<Vertex.Carrier(U,source),Vertex.Carrier(U,target),H>) ->
    Realization.Valid<U,raw(U,source,target,H,q),semantic(U,source,target,H,q),Fn.identity(Vertex.Box<H>)>:
  Realization.Valid{Fn.realize_identity(Vertex.Box<H>),h => (h,{==}),
    x => y => same => identity_forward(H,x,y,same),x => y => same => identity_backward(H,x,y,same),
    endpoint_action(U,source,target,H,q)}

# All actual endpoint realizers are existing span/vertex admission resources.
# [proof->req~setmap-semantic-graph~1]
def valid(-U: Data,+source: Vertex.Code<U>,+target: Vertex.Code<U>,-H: Data,
    +q: Raw.Code<Vertex.Carrier(U,source),Vertex.Carrier(U,target),H>,
    source_valid: Vertex.Valid(U,source),target_valid: Vertex.Valid(U,target),
    live: Raw.Valid(Vertex.Carrier(U,source),Vertex.Carrier(U,target),H,q)) -> Arrow.Valid(U,code(U,source,target,H,q)):
  (RawArrow.admit(U,source,target,H,H,q,Fn.identity(H),source_valid,target_valid,
    (live,(Fn.realize_identity(H),x => y => same => respect(Vertex.Carrier(U,source),Vertex.Carrier(U,target),H,q,x,y,same)))),
   realization(U,source,target,H,q))

# The actual returned designated span retains the original H, not its supports
# modulo an implicitly chosen equivalence or a replacement isomorphic carrier.
# [proof->req~span-representation~1]
def original_links(-U: Data,+source: Vertex.Code<U>,+target: Vertex.Code<U>,-H: Data,
    +q: Raw.Code<Vertex.Carrier(U,source),Vertex.Carrier(U,target),H>) ->
    {Arrow.span(U,code(U,source,target,H,q)) == semantic(U,source,target,H,q) : Span.Code<U>}:
  {==}
