import Base
import ./Span.bend as Span
import ../ambient/Arrow.bend as Arrow
import ../ambient/Vertex.bend as Vertex
import ../semantic/Function.bend as Fn
import ../span/Span.bend as Raw
import ../support/Core.bend as Key

# Ambient endpoint observations retain the original support and original key.
def pair(-H: Data, -U: Data, first: Fn.Code<H,U>, second: Fn.Code<H,U>) -> Fn.Code<H,Span.Ends<U>>:
  match first second:
    case Fn.Code{f} Fn.Code{g}: Fn.Code{x => Span.Ends{f(x),g(x)}}

def source(-U: Data, +raw: Arrow.Code<U>) -> Fn.Code<Arrow.Head(U,raw),U>:
  Fn.compose(Arrow.Head(U,raw),Vertex.Carrier(U,Arrow.source(U,raw)),U,
    Raw.source(Vertex.Carrier(U,Arrow.source(U,raw)),Vertex.Carrier(U,Arrow.target(U,raw)),Arrow.Head(U,raw),Arrow.span(U,raw)),
    Vertex.embedding(U,Arrow.source(U,raw)))

def target(-U: Data, +raw: Arrow.Code<U>) -> Fn.Code<Arrow.Head(U,raw),U>:
  Fn.compose(Arrow.Head(U,raw),Vertex.Carrier(U,Arrow.target(U,raw)),U,
    Raw.target(Vertex.Carrier(U,Arrow.source(U,raw)),Vertex.Carrier(U,Arrow.target(U,raw)),Arrow.Head(U,raw),Arrow.span(U,raw)),
    Vertex.embedding(U,Arrow.target(U,raw)))

def endpoints(-U: Data, +raw: Arrow.Code<U>) -> Fn.Code<Arrow.Head(U,raw),Span.Ends<U>>:
  pair(Arrow.Head(U,raw),U,source(U,raw),target(U,raw))

def Same(-U: Data, +raw: Arrow.Code<U>, +span: Span.Code<U>, map: Fn.Code<Arrow.Head(U,raw),Span.Head(U,span)>,
    -x: Arrow.Head(U,raw), -y: Arrow.Head(U,raw)) -> Data:
  match map:
    case Fn.Code{f}: {f(x) == f(y) : Span.Head(U,span)}

def Cover(-U: Data, +raw: Arrow.Code<U>, +span: Span.Code<U>, +map: Fn.Code<Arrow.Head(U,raw),Span.Head(U,span)>) -> Type:
  @+h: Span.Head(U,span) -> (&x: Arrow.Head(U,raw) -> Fn.At(Arrow.Head(U,raw),Span.Head(U,span),map,x,h))

# The support realization is fixed data of its arrow view. This certificate
# cannot choose a more convenient semantic head or change its endpoint actions.
# Duplicate supports name one link exactly when their original keys agree.
# [impl->req~span-representation~1]
type Valid<-U: Data,-raw: Arrow.Code<U>,-span: Span.Code<U>,-map: Fn.Code<Arrow.Head(U,raw),Span.Head(U,span)>> is Type:
  Valid{live: Fn.Realizes(Arrow.Head(U,raw),Span.Head(U,span),map),
    cover: Cover(U,raw,span,map),
    forward: @+x: Arrow.Head(U,raw) -> @+y: Arrow.Head(U,raw) -> Key.Same(Arrow.Head(U,raw),Arrow.Identity(U,raw),Arrow.key(U,raw),x,y) -> Same(U,raw,span,map,x,y),
    backward: @+x: Arrow.Head(U,raw) -> @+y: Arrow.Head(U,raw) -> Same(U,raw,span,map,x,y) -> Key.Same(Arrow.Head(U,raw),Arrow.Identity(U,raw),Arrow.key(U,raw),x,y),
    endpoints: Fn.Same(Arrow.Head(U,raw),Span.Ends<U>,endpoints(U,raw),Fn.compose(Arrow.Head(U,raw),Span.Head(U,span),Span.Ends<U>,map,Span.endpoints(U,span)))}

# [proof->req~span-representation~1]
def image(-U: Data,+raw: Arrow.Code<U>,+span: Span.Code<U>,+map: Fn.Code<Arrow.Head(U,raw),Span.Head(U,span)>,
    valid: Valid<U,raw,span,map>,+x: Arrow.Head(U,raw)) -> Fn.RealizationAt(Arrow.Head(U,raw),Span.Head(U,span),map,x):
  match valid:
    case Valid{live,cover,forward,backward,endpoints}: live(x)

# Every designated original link returns an actual support witness.
# [proof->req~span-representation~1]
def preimage(-U: Data,+raw: Arrow.Code<U>,+span: Span.Code<U>,+map: Fn.Code<Arrow.Head(U,raw),Span.Head(U,span)>,
    valid: Valid<U,raw,span,map>,+h: Span.Head(U,span)) -> (&x: Arrow.Head(U,raw) -> Fn.At(Arrow.Head(U,raw),Span.Head(U,span),map,x,h)):
  match valid:
    case Valid{live,cover,forward,backward,endpoints}: cover(h)

# [proof->req~span-representation~1]
def keys_forward(-U: Data,+raw: Arrow.Code<U>,+span: Span.Code<U>,+map: Fn.Code<Arrow.Head(U,raw),Span.Head(U,span)>,
    valid: Valid<U,raw,span,map>,+x: Arrow.Head(U,raw),+y: Arrow.Head(U,raw),
    same: Key.Same(Arrow.Head(U,raw),Arrow.Identity(U,raw),Arrow.key(U,raw),x,y)) -> Same(U,raw,span,map,x,y):
  match valid:
    case Valid{live,cover,forward,backward,endpoints}: forward(x,y,same)

# [proof->req~span-representation~1]
def keys_backward(-U: Data,+raw: Arrow.Code<U>,+span: Span.Code<U>,+map: Fn.Code<Arrow.Head(U,raw),Span.Head(U,span)>,
    valid: Valid<U,raw,span,map>,+x: Arrow.Head(U,raw),+y: Arrow.Head(U,raw),same: Same(U,raw,span,map,x,y)) ->
    Key.Same(Arrow.Head(U,raw),Arrow.Identity(U,raw),Arrow.key(U,raw),x,y):
  match valid:
    case Valid{live,cover,forward,backward,endpoints}: backward(x,y,same)

# [proof->req~span-representation~1]
def endpoint_action(-U: Data,+raw: Arrow.Code<U>,+span: Span.Code<U>,+map: Fn.Code<Arrow.Head(U,raw),Span.Head(U,span)>,valid: Valid<U,raw,span,map>) ->
    Fn.Same(Arrow.Head(U,raw),Span.Ends<U>,endpoints(U,raw),Fn.compose(Arrow.Head(U,raw),Span.Head(U,span),Span.Ends<U>,map,Span.endpoints(U,span))):
  match valid:
    case Valid{live,cover,forward,backward,endpoints}: endpoints
