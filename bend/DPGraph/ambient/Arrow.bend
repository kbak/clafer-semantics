import Base
import ../semantic/Function.bend as Fn
import ../span/Span.bend as Raw
import ../admitted/Span.bend as Ends
import ../support/Core.bend as Key
import ./Vertex.bend as Vertex

# SoSyM B.1: endpoints share ambient identities; links retain their own keys.
# [impl->req~setmap-semantic-graph~1]
type Code<-U: Data> is Data:
  Code{+source: Vertex.Code<U>, +target: Vertex.Code<U>, -support: Data, -identity: Data,
       +span: Raw.Code<Vertex.Carrier(U,source),Vertex.Carrier(U,target),support>,
       +key: Fn.Code<support,identity>}

def source(-U: Data, edge: Code<U>) -> Vertex.Code<U>:
  match edge:
    case Code{s,t,H,I,q,key}:
      s

def target(-U: Data, edge: Code<U>) -> Vertex.Code<U>:
  match edge:
    case Code{s,t,H,I,q,key}:
      t

def Head(-U: Data, edge: Code<U>) -> Data:
  match edge:
    case Code{s,t,H,I,q,key}:
      Vertex.Box<H>

def Identity(-U: Data, edge: Code<U>) -> Data:
  match edge:
    case Code{s,t,H,I,q,key}:
      Vertex.Box<I>

def wrap_span(-A: Data, -B: Data, -H: Data, q: Raw.Code<A,B,H>) -> Raw.Code<A,B,Vertex.Box<H>>:
  match q:
    case Raw.Code{Fn.Code{s},Fn.Code{t}}:
      Raw.Code{Fn.Code{x => s(Vertex.unbox(H,x))},Fn.Code{x => t(Vertex.unbox(H,x))}}

def wrap_key(-H: Data, -I: Data, key: Fn.Code<H,I>) -> Fn.Code<Vertex.Box<H>,Vertex.Box<I>>:
  match key:
    case Fn.Code{k}:
      Fn.Code{x => Vertex.Box{k(Vertex.unbox(H,x))}}

def span(-U: Data, +edge: Code<U>) -> Raw.Code<Vertex.Carrier(U,source(U,edge)),Vertex.Carrier(U,target(U,edge)),Head(U,edge)>:
  match edge:
    case Code{s,t,H,I,q,key}:
      wrap_span(Vertex.Carrier(U,s),Vertex.Carrier(U,t),H,q)

def key(-U: Data, +edge: Code<U>) -> Fn.Code<Head(U,edge),Identity(U,edge)>:
  match edge:
    case Code{s,t,H,I,q,k}:
      wrap_key(H,I,k)

# [impl->req~span-representation~1]
def Valid(-U: Data, +edge: Code<U>) -> Type:
  (Vertex.Valid(U,source(U,edge)) & Vertex.Valid(U,target(U,edge))) &
    Key.Valid(Vertex.Carrier(U,source(U,edge)),Vertex.Carrier(U,target(U,edge)),Head(U,edge),Identity(U,edge),span(U,edge),key(U,edge))

def wrap_ends(-A: Data, -B: Data, -H: Data, +q: Raw.Code<A,B,H>, -x: Vertex.Box<H>, -y: Vertex.Box<H>,
    ends: Ends.Ends<A,B,H,H,q,q,Vertex.unbox(H,x),Vertex.unbox(H,y)>) -> Ends.Ends<A,B,Vertex.Box<H>,Vertex.Box<H>,wrap_span(A,B,H,q),wrap_span(A,B,H,q),x,y>:
  match q:
    case Raw.Code{Fn.Code{s},Fn.Code{t}}:
      match ends:
        case Ends.Ends{source,target}:
          Ends.Ends{source,target}

def wrap_respect(-A: Data, -B: Data, -H: Data, -I: Data, +q: Raw.Code<A,B,H>, +key: Fn.Code<H,I>,
    respect: Key.Respect(A,B,H,I,q,key), +x: Vertex.Box<H>, +y: Vertex.Box<H>, same: Key.Same(Vertex.Box<H>,Vertex.Box<I>,wrap_key(H,I,key),x,y)) ->
    Ends.Ends<A,B,Vertex.Box<H>,Vertex.Box<H>,wrap_span(A,B,H,q),wrap_span(A,B,H,q),x,y>:
  match key:
    case Fn.Code{k}:
      wrap_ends(A,B,H,q,x,y,respect(Vertex.unbox(H,x),Vertex.unbox(H,y),
        Equal.cong(Vertex.Box<I>,I,Vertex.unbox(I),Vertex.Box{k(Vertex.unbox(H,x))},Vertex.Box{k(Vertex.unbox(H,y))},same)))

def wrap_key_image(-H: Data, -I: Data, +key: Fn.Code<H,I>, -x: Vertex.Box<H>,
    image: Fn.RealizationAt(H,I,key,Vertex.unbox(H,x))) -> Fn.RealizationAt(Vertex.Box<H>,Vertex.Box<I>,wrap_key(H,I,key),x):
  match key:
    case Fn.Code{k}:
      match image:
        case (i,eq):
          (Vertex.Box{i},Equal.cong(I,Vertex.Box<I>,a => Vertex.Box{a},i,k(Vertex.unbox(H,x)),eq))

def wrap_valid(-A: Data, -B: Data, -H: Data, -I: Data, +q: Raw.Code<A,B,H>, +key: Fn.Code<H,I>,
    valid: Key.Valid(A,B,H,I,q,key)) -> Key.Valid(A,B,Vertex.Box<H>,Vertex.Box<I>,wrap_span(A,B,H,q),wrap_key(H,I,key)):
  match q:
    case Raw.Code{Fn.Code{s},Fn.Code{t}}:
      match valid:
        case ((source,target),(identity,respect)):
          ((x => source(Vertex.unbox(H,x)),x => target(Vertex.unbox(H,x))),
           (x => wrap_key_image(H,I,key,x,identity(Vertex.unbox(H,x))),
            x => y => same => wrap_respect(A,B,H,I,q,key,respect,x,y,same)))

# [proof->req~setmap-semantic-graph~1]
def admit(-U: Data, +s: Vertex.Code<U>, +t: Vertex.Code<U>, -H: Data, -I: Data,
    +q: Raw.Code<Vertex.Carrier(U,s),Vertex.Carrier(U,t),H>, +key: Fn.Code<H,I>,
    source: Vertex.Valid(U,s), target: Vertex.Valid(U,t),
    valid: Key.Valid(Vertex.Carrier(U,s),Vertex.Carrier(U,t),H,I,q,key)) -> Valid(U,Code{s,t,H,I,q,key}):
  ((source,target),wrap_valid(Vertex.Carrier(U,s),Vertex.Carrier(U,t),H,I,q,key,valid))

# Wrapper certificates never create or merge represented link identities.
# [proof->req~span-representation~1]
def same_forward(-H: Data, -I: Data, +key: Fn.Code<H,I>, -x: Vertex.Box<H>, -y: Vertex.Box<H>,
    same: Key.Same(Vertex.Box<H>,Vertex.Box<I>,wrap_key(H,I,key),x,y)) -> Key.Same(H,I,key,Vertex.unbox(H,x),Vertex.unbox(H,y)):
  match key:
    case Fn.Code{k}:
      Equal.cong(Vertex.Box<I>,I,Vertex.unbox(I),Vertex.Box{k(Vertex.unbox(H,x))},Vertex.Box{k(Vertex.unbox(H,y))},same)

# [proof->req~span-representation~1]
def same_backward(-H: Data, -I: Data, +key: Fn.Code<H,I>, -x: Vertex.Box<H>, -y: Vertex.Box<H>,
    same: Key.Same(H,I,key,Vertex.unbox(H,x),Vertex.unbox(H,y))) -> Key.Same(Vertex.Box<H>,Vertex.Box<I>,wrap_key(H,I,key),x,y):
  match key:
    case Fn.Code{k}:
      Equal.cong(I,Vertex.Box<I>,a => Vertex.Box{a},k(Vertex.unbox(H,x)),k(Vertex.unbox(H,y)),same)
