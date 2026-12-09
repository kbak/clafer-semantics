import Base
import ../semantic/Function.bend as Fn
import ../span/Span.bend as Raw
import ../admitted/Span.bend as Ends
import ../family/Family.bend as Family
import ../support/Core.bend as Key
import ../predicates/Unary.bend as Unary
import ../isomorphism/Iso.bend as Iso
import ./Function.bend as Function

# Independent requests supply live supports/sources for the affine Iso fields.
# Existence is exactly Total plus agreement with the unique function values;
# the mathematical model proves that Total+Single supplies this packaging.
def FromAt(-A: Data, -B: Data, -H: Data, -q: Raw.Code<A,B,H>, -f: Fn.Code<A,B>, -x: H) -> Type:
  &a: A -> Ends.Ends<A,B,H,A,q,Function.span(A,B,f),x,a>

def ToAt(-A: Data, -B: Data, -H: Data, -q: Raw.Code<A,B,H>, -f: Fn.Code<A,B>, -a: A) -> Type:
  &x: H -> Ends.Ends<A,B,H,A,q,Function.span(A,B,f),x,a>

def Forth(-A: Data, -B: Data, -H: Data, -q: Raw.Code<A,B,H>, -f: Fn.Code<A,B>) -> Type:
  @+x: H -> @+y: H -> (FromAt(A,B,H,q,f,x) & FromAt(A,B,H,q,f,y))

def Back(-A: Data, -B: Data, -H: Data, -q: Raw.Code<A,B,H>, -f: Fn.Code<A,B>) -> Type:
  @+a: A -> @+b: A -> (ToAt(A,B,H,q,f,a) & ToAt(A,B,H,q,f,b))

# [impl->req~predicate-key-functional~1]
type Certificate<-A: Data, -B: Data, -H: Data, -q: Raw.Code<A,B,H>, -f: Fn.Code<A,B>> is Type:
  Certificate{forth: Forth(A,B,H,q,f),back: Back(A,B,H,q,f)}

def relation(-H: Data, -A: Data) -> Iso.Code<H,A>:
  Iso.Code{h => a => Unit}

def related(-A: Data, -B: Data, -H: Data, -q: Raw.Code<A,B,H>, -f: Fn.Code<A,B>, -x: H, -a: A,
    ends: Ends.Ends<A,B,H,A,q,Function.span(A,B,f),x,a>) -> Iso.Rel<A,B,H,A,q,Function.span(A,B,f),relation(H,A),x,a>:
  Iso.Rel{Iso.Witness{Unit{}},ends}

def forth_pair(-A: Data, -B: Data, -H: Data, -q: Raw.Code<A,B,H>, -f: Fn.Code<A,B>, -x: H, -y: H,
    pair: FromAt(A,B,H,q,f,x) & FromAt(A,B,H,q,f,y)) -> Iso.PairAt(A,B,H,A,q,Function.span(A,B,f),relation(H,A),x,y):
  match pair:
    case ((a,first),(b,second)):
      (a,(b,(related(A,B,H,q,f,x,a,first),related(A,B,H,q,f,y,b,second))))

def back_pair(-A: Data, -B: Data, -H: Data, -q: Raw.Code<A,B,H>, -f: Fn.Code<A,B>, -a: A, -b: A,
    pair: ToAt(A,B,H,q,f,a) & ToAt(A,B,H,q,f,b)) -> Iso.BackAt(A,B,H,A,q,Function.span(A,B,f),relation(H,A),a,b):
  match pair:
    case ((x,first),(y,second)):
      (x,(y,(related(A,B,H,q,f,x,a,first),related(A,B,H,q,f,y,b,second))))

def source_ends(-A: Data, -B: Data, -H: Data, -q: Raw.Code<A,B,H>, -x: H, -y: H,
    ends: Ends.Ends<A,B,H,H,q,q,x,y>) -> Ends.EqAt(H,H,A,Raw.source(A,B,H,q),Raw.source(A,B,H,q),x,y):
  match ends:
    case Ends.Ends{source,target}:
      source

def out(-A: Data, -B: Data, -H: Data, -I: Data, +q: Raw.Code<A,B,H>, +key: Fn.Code<H,I>, +f: Fn.Code<A,B>,
    respect: Key.Respect(A,B,H,I,q,key), +x: H, +y: H, +a: A, +b: A, same: Key.Same(H,I,key,x,y),
    first: Iso.Rel<A,B,H,A,q,Function.span(A,B,f),relation(H,A),x,a>,
    second: Iso.Rel<A,B,H,A,q,Function.span(A,B,f),relation(H,A),y,b>) -> {a == b : A}:
  match q:
    case Raw.Code{Fn.Code{s},t}:
      match first second:
        case Iso.Rel{core,Ends.Ends{sx,tx}} Iso.Rel{core2,Ends.Ends{sy,ty}}:
          Equal.trans(A,a,s(x),b,Equal.sym(A,s(x),a,sx),
            Equal.trans(A,s(x),s(y),b,source_ends(A,B,H,q,x,y,respect(x,y,same)),sy))

def into(-A: Data, -B: Data, -H: Data, -I: Data, +q: Raw.Code<A,B,H>, +key: Fn.Code<H,I>, +f: Fn.Code<A,B>,
    single: Unary.SingleValued(A,B,H,I,q,key), +x: H, +y: H, +a: A, +b: A, same: {a == b : A},
    first: Iso.Rel<A,B,H,A,q,Function.span(A,B,f),relation(H,A),x,a>,
    second: Iso.Rel<A,B,H,A,q,Function.span(A,B,f),relation(H,A),y,b>) -> Key.Same(H,I,key,x,y):
  match q:
    case Raw.Code{Fn.Code{s},t}:
      match first second:
        case Iso.Rel{core,Ends.Ends{sx,tx}} Iso.Rel{core2,Ends.Ends{sy,ty}}:
          single(x,y,Equal.trans(A,s(x),a,s(y),sx,Equal.trans(A,a,b,s(y),same,Equal.sym(A,s(y),b,sy))))

# The represented identity bijection is justified by SingleValued, not merely
# by endpoint injectivity or a relation-level equality.
# [proof->req~predicate-key-functional~1]
def iso(-A: Data, -B: Data, -H: Data, -I: Data, +q: Raw.Code<A,B,H>, +key: Fn.Code<H,I>, +f: Fn.Code<A,B>,
    cert: Certificate<A,B,H,q,f>, respect: Key.Respect(A,B,H,I,q,key), single: Unary.SingleValued(A,B,H,I,q,key)) ->
    Iso.Iso<A,B,H,A,I,A,q,Function.span(A,B,f),key,Fn.identity(A)>:
  match cert:
    case Certificate{forth,back}:
      Iso.Iso{relation(H,A),x => y => forth_pair(A,B,H,q,f,x,y,forth(x,y)),a => b => back_pair(A,B,H,q,f,a,b,back(a,b)),
        x => y => a => b => same => first => second => out(A,B,H,I,q,key,f,respect,x,y,a,b,same,first,second),
        x => y => a => b => same => first => second => into(A,B,H,I,q,key,f,single,x,y,a,b,same,first,second)}

def total_pair(-A: Data, -B: Data, -H: Data, +q: Raw.Code<A,B,H>, -f: Fn.Code<A,B>, -a: A,
    pair: ToAt(A,B,H,q,f,a) & ToAt(A,B,H,q,f,a)) -> (&h: H -> Family.Member(A,B,H,q,a,h)):
  match q:
    case Raw.Code{Fn.Code{s},t}:
      match pair:
        case ((h,Ends.Ends{source,target}),other):
          (h,source)

# [proof->req~predicate-key-functional~1]
def total(-A: Data, -B: Data, -H: Data, +q: Raw.Code<A,B,H>, +f: Fn.Code<A,B>, cert: Certificate<A,B,H,q,f>) -> Unary.Total(A,B,H,q):
  match cert:
    case Certificate{forth,back}:
      a => total_pair(A,B,H,q,f,a,back(a,a))

def ValueAt(-A: Data, -B: Data, f: Fn.Code<A,B>, -a: A, -b: B) -> Data:
  Ends.EqAt(A,B,B,f,Fn.identity(B),a,b)

def red_forward_at(-A: Data, -B: Data, -H: Data, +q: Raw.Code<A,B,H>, +f: Fn.Code<A,B>, -a: A, -b: B, -x: H,
    owned: Family.Member(A,B,H,q,a,x), target: Ends.EqAt(H,B,B,Raw.target(A,B,H,q),Fn.identity(B),x,b),
    result: FromAt(A,B,H,q,f,x) & FromAt(A,B,H,q,f,x)) -> ValueAt(A,B,f,a,b):
  match q f:
    case Raw.Code{Fn.Code{s},Fn.Code{t}} Fn.Code{ff}:
      match result:
        case ((c,Ends.Ends{source,value}),other):
          Equal.trans(B,ff(a),ff(c),b,
            Equal.cong(A,B,ff,a,c,Equal.trans(A,a,s(x),c,Equal.sym(A,s(x),a,owned),source)),
            Equal.trans(B,ff(c),t(x),b,Equal.sym(B,t(x),ff(c),value),target))

def red_forward_selected(-A: Data, -B: Data, -H: Data, +q: Raw.Code<A,B,H>, +f: Fn.Code<A,B>, -a: A, -b: B,
    forth: Forth(A,B,H,q,f), +x: H, owned: Family.Member(A,B,H,q,a,x), target: Ends.EqAt(H,B,B,Raw.target(A,B,H,q),Fn.identity(B),x,b)) -> ValueAt(A,B,f,a,b):
  red_forward_at(A,B,H,q,f,a,b,x,owned,target,forth(x,x))

# [proof->req~predicate-key-functional~1]
def red_forward(-A: Data, -B: Data, -H: Data, +q: Raw.Code<A,B,H>, +f: Fn.Code<A,B>, -a: A, -b: B,
    cert: Certificate<A,B,H,q,f>, red: Raw.Red(A,B,H,q,a,b)) -> ValueAt(A,B,f,a,b):
  match q:
    case Raw.Code{Fn.Code{s},Fn.Code{t}}:
      match cert:
        case Certificate{forth,back}:
          match red:
            case (x,(source,target)):
              red_forward_selected(A,B,H,q,f,a,b,forth,x,source,target)

def red_backward_pair(-A: Data, -B: Data, -H: Data, +q: Raw.Code<A,B,H>, +f: Fn.Code<A,B>, -a: A, -b: B,
    value: ValueAt(A,B,f,a,b), result: ToAt(A,B,H,q,f,a) & ToAt(A,B,H,q,f,a)) -> Raw.Red(A,B,H,q,a,b):
  match q f:
    case Raw.Code{Fn.Code{s},Fn.Code{t}} Fn.Code{ff}:
      match result:
        case ((x,Ends.Ends{source,target}),other):
          (x,(source,Equal.trans(B,t(x),ff(a),b,target,value)))

# [proof->req~predicate-key-functional~1]
def red_backward(-A: Data, -B: Data, -H: Data, +q: Raw.Code<A,B,H>, +f: Fn.Code<A,B>, +a: A, -b: B,
    cert: Certificate<A,B,H,q,f>, value: ValueAt(A,B,f,a,b)) -> Raw.Red(A,B,H,q,a,b):
  match cert:
    case Certificate{forth,back}:
      red_backward_pair(A,B,H,q,f,a,b,value,back(a,a))

def realize_target(-A: Data, -B: Data, -H: Data, +q: Raw.Code<A,B,H>, +f: Fn.Code<A,B>, -a: A, -h: H,
    ends: Ends.Ends<A,B,H,A,q,Function.span(A,B,f),h,a>, result: Fn.RealizationAt(H,B,Raw.target(A,B,H,q),h)) -> Fn.RealizationAt(A,B,f,a):
  match q f:
    case Raw.Code{s,Fn.Code{t}} Fn.Code{ff}:
      match ends:
        case Ends.Ends{source,target}:
          match result:
            case (b,eq):
              (b,Equal.trans(B,b,t(h),ff(a),eq,target))

def realize_link(-A: Data, -B: Data, -H: Data, +q: Raw.Code<A,B,H>, +f: Fn.Code<A,B>, -a: A, +h: H,
    ends: Ends.Ends<A,B,H,A,q,Function.span(A,B,f),h,a>, target: Fn.Realizes(H,B,Raw.target(A,B,H,q))) -> Fn.RealizationAt(A,B,f,a):
  realize_target(A,B,H,q,f,a,h,ends,target(h))

def realize_pair(-A: Data, -B: Data, -H: Data, +q: Raw.Code<A,B,H>, +f: Fn.Code<A,B>, -a: A,
    target: Fn.Realizes(H,B,Raw.target(A,B,H,q)), result: ToAt(A,B,H,q,f,a) & ToAt(A,B,H,q,f,a)) -> Fn.RealizationAt(A,B,f,a):
  match result:
    case ((h,ends),other):
      realize_link(A,B,H,q,f,a,h,ends,target)

# No descriptor is accepted as an evaluated function without live target data.
# [proof->req~predicate-key-functional~1]
def realize(-A: Data, -B: Data, -H: Data, +q: Raw.Code<A,B,H>, +f: Fn.Code<A,B>,
    cert: Certificate<A,B,H,q,f>, target: Fn.Realizes(H,B,Raw.target(A,B,H,q))) -> Fn.Realizes(A,B,f):
  match cert:
    case Certificate{forth,back}:
      a => realize_pair(A,B,H,q,f,a,target,back(a,a))
