import Base
import ../semantic/Function.bend as Fn
import ../span/Span.bend as Raw
import ../admitted/Span.bend as Ends
import ../family/Family.bend as Family
import ../support/Core.bend as Core

# SoSyM B.1.4/Theorem 2: equal endpoints identify the original semantic link.
# [impl->req~predicate-unary-maps~1]
# [impl->req~span-set-valuedness~1]
def SetValued(-A: Data, -B: Data, -H: Data, -I: Data,
               -q: Raw.Code<A,B,H>, +key: Fn.Code<H,I>) -> Type:
  Core.Injective(A,B,H,I,q,key)

# SoSyM A.1, Table 2 and Section 6.1.1: the source leg is surjective.
# [impl->req~predicate-unary-maps~1]
def Total(-A: Data, -B: Data, -H: Data, +q: Raw.Code<A,B,H>) -> Type:
  @+a: A -> (&h: H -> Family.Member(A,B,H,q,a,h))

# Source injectivity counts link keys, including parallel copies with equal targets.
# It permits empty source fibers; distinct certificates are not distinct links.
# [impl->req~predicate-unary-maps~1]
def SingleValued(-A: Data, -B: Data, -H: Data, -I: Data,
                  -q: Raw.Code<A,B,H>, +key: Fn.Code<H,I>) -> Type:
  @+x: H -> @+y: H ->
  Ends.EqAt(H,H,A,Raw.source(A,B,H,q),Raw.source(A,B,H,q),x,y) -> Core.Same(H,I,key,x,y)

# Fibers retain a live source-ownership certificate and compare semantic keys.
# [impl->req~span-family-correspondence~1]
def FiberSame(-A: Data, -B: Data, -H: Data, -I: Data, -q: Raw.Code<A,B,H>, +key: Fn.Code<H,I>,
               -a: A, -i: Family.Fiber<A,B,H,q,a>, -j: Family.Fiber<A,B,H,q,a>) -> Data:
  Core.Same(H,I,key,Family.index(A,B,H,q,a,i),Family.index(A,B,H,q,a,j))

def FiberNonempty(-A: Data, -B: Data, -H: Data, -q: Raw.Code<A,B,H>) -> Type:
  @+a: A -> Family.Fiber<A,B,H,q,a>

def FiberSingle(-A: Data, -B: Data, -H: Data, -I: Data, -q: Raw.Code<A,B,H>, +key: Fn.Code<H,I>) -> Type:
  @+a: A -> @+i: Family.Fiber<A,B,H,q,a> -> @+j: Family.Fiber<A,B,H,q,a> -> FiberSame(A,B,H,I,q,key,a,i,j)

def FiberSet(-A: Data, -B: Data, -H: Data, -I: Data, +q: Raw.Code<A,B,H>, +key: Fn.Code<H,I>) -> Type:
  @+a: A -> @+i: Family.Fiber<A,B,H,q,a> -> @+j: Family.Fiber<A,B,H,q,a> ->
  Family.EvalSame(A,B,H,q,Family.index(A,B,H,q,a,i),Family.index(A,B,H,q,a,j)) -> FiberSame(A,B,H,I,q,key,a,i,j)

def total_to_fibers_at(-A: Data, -B: Data, -H: Data, -q: Raw.Code<A,B,H>, -a: A,
                       witness: &h: H -> Family.Member(A,B,H,q,a,h)) -> Family.Fiber<A,B,H,q,a>:
  match witness:
    case (h,owned):
      Family.Fiber{h,owned}

# [proof->req~predicate-unary-maps~1]
def total_to_fibers(-A: Data, -B: Data, -H: Data, +q: Raw.Code<A,B,H>, total: Total(A,B,H,q)) -> FiberNonempty(A,B,H,q):
  a => total_to_fibers_at(A,B,H,q,a,total(a))

def total_of_fibers_at(-A: Data, -B: Data, -H: Data, -q: Raw.Code<A,B,H>, -a: A,
                       fiber: Family.Fiber<A,B,H,q,a>) -> (&h: H -> Family.Member(A,B,H,q,a,h)):
  match fiber:
    case Family.Fiber{h,owned}:
      (h,owned)

# [proof->req~predicate-unary-maps~1]
def total_of_fibers(-A: Data, -B: Data, -H: Data, +q: Raw.Code<A,B,H>, fibers: FiberNonempty(A,B,H,q)) -> Total(A,B,H,q):
  a => total_of_fibers_at(A,B,H,q,a,fibers(a))

def fiber_sources(-A: Data, -B: Data, -H: Data, +q: Raw.Code<A,B,H>, -a: A,
                   i: Family.Fiber<A,B,H,q,a>, j: Family.Fiber<A,B,H,q,a>) ->
    Ends.EqAt(H,H,A,Raw.source(A,B,H,q),Raw.source(A,B,H,q),Family.index(A,B,H,q,a,i),Family.index(A,B,H,q,a,j)):
  match q:
    case Raw.Code{Fn.Code{s},t}:
      match i j:
        case Family.Fiber{x,sx} Family.Fiber{y,sy}:
          Equal.trans(A,s(x),a,s(y),sx,Equal.sym(A,s(y),a,sy))

# [proof->req~predicate-unary-maps~1]
# [proof->req~span-family-correspondence~1]
def single_to_fibers(-A: Data, -B: Data, -H: Data, -I: Data,
                      +q: Raw.Code<A,B,H>, +key: Fn.Code<H,I>, single: SingleValued(A,B,H,I,q,key)) -> FiberSingle(A,B,H,I,q,key):
  a => i => j => single(Family.index(A,B,H,q,a,i),Family.index(A,B,H,q,a,j),fiber_sources(A,B,H,q,a,i,j))

def single_of_fibers_at(-A: Data, -B: Data, -H: Data, -I: Data,
                         +q: Raw.Code<A,B,H>, +key: Fn.Code<H,I>, fibers: FiberSingle(A,B,H,I,q,key),
                         +x: H, +y: H, eq: Ends.EqAt(H,H,A,Raw.source(A,B,H,q),Raw.source(A,B,H,q),x,y),
                         image: Fn.RealizationAt(H,A,Raw.source(A,B,H,q),x)) -> Core.Same(H,I,key,x,y):
  match q:
    case Raw.Code{Fn.Code{s},t}:
      match image:
        case (a,realized):
          +owned: {s(x) == a : A} = Equal.sym(A,a,s(x),realized)
          fibers(a,Family.Fiber{x,owned},Family.Fiber{y,Equal.trans(A,s(y),s(x),a,Equal.sym(A,s(x),s(y),eq),owned)})

# A source realizer supplies the live source value needed to construct its fiber.
# [proof->req~predicate-unary-maps~1]
# [proof->req~span-family-correspondence~1]
def single_of_fibers(-A: Data, -B: Data, -H: Data, -I: Data,
                      +q: Raw.Code<A,B,H>, +key: Fn.Code<H,I>, source: Fn.Realizes(H,A,Raw.source(A,B,H,q)),
                      fibers: FiberSingle(A,B,H,I,q,key)) -> SingleValued(A,B,H,I,q,key):
  x => y => eq => single_of_fibers_at(A,B,H,I,q,key,fibers,x,y,eq,source(x))

# [proof->req~predicate-unary-maps~1]
# [proof->req~span-set-valuedness~1]
def set_to_fibers(-A: Data, -B: Data, -H: Data, -I: Data,
                   +q: Raw.Code<A,B,H>, +key: Fn.Code<H,I>, set: SetValued(A,B,H,I,q,key)) -> FiberSet(A,B,H,I,q,key):
  match q:
    case Raw.Code{Fn.Code{s},Fn.Code{t}}:
      a => i => j => eq => set(Family.index(A,B,H,q,a,i),Family.index(A,B,H,q,a,j),Ends.Ends{fiber_sources(A,B,H,q,a,i,j),eq})

def set_of_fibers_at(-A: Data, -B: Data, -H: Data, -I: Data,
                      +q: Raw.Code<A,B,H>, +key: Fn.Code<H,I>, fibers: FiberSet(A,B,H,I,q,key),
                      +x: H, +y: H, ends: Ends.Ends<A,B,H,H,q,q,x,y>,
                      image: Fn.RealizationAt(H,A,Raw.source(A,B,H,q),x)) -> Core.Same(H,I,key,x,y):
  match q:
    case Raw.Code{Fn.Code{s},Fn.Code{t}}:
      match ends:
        case Ends.Ends{es,et}:
          match image:
            case (a,realized):
              +owned: {s(x) == a : A} = Equal.sym(A,a,s(x),realized)
              fibers(a,Family.Fiber{x,owned},Family.Fiber{y,Equal.trans(A,s(y),s(x),a,Equal.sym(A,s(x),s(y),es),owned)},et)

# [proof->req~predicate-unary-maps~1]
# [proof->req~span-set-valuedness~1]
def set_of_fibers(-A: Data, -B: Data, -H: Data, -I: Data,
                   +q: Raw.Code<A,B,H>, +key: Fn.Code<H,I>, source: Fn.Realizes(H,A,Raw.source(A,B,H,q)),
                   fibers: FiberSet(A,B,H,I,q,key)) -> SetValued(A,B,H,I,q,key):
  x => y => ends => set_of_fibers_at(A,B,H,I,q,key,fibers,x,y,ends,source(x))

def single_to_set_at(-A: Data, -B: Data, -H: Data, -I: Data,
                      +q: Raw.Code<A,B,H>, +key: Fn.Code<H,I>, single: SingleValued(A,B,H,I,q,key),
                      +x: H, +y: H, ends: Ends.Ends<A,B,H,H,q,q,x,y>) -> Core.Same(H,I,key,x,y):
  match ends:
    case Ends.Ends{es,et}:
      single(x,y,es)

# [proof->req~predicate-unary-maps~1]
def single_to_set(-A: Data, -B: Data, -H: Data, -I: Data,
                   +q: Raw.Code<A,B,H>, +key: Fn.Code<H,I>, single: SingleValued(A,B,H,I,q,key)) -> SetValued(A,B,H,I,q,key):
  x => y => ends => single_to_set_at(A,B,H,I,q,key,single,x,y,ends)

# Endpoint respect makes fiber evaluation independent of the support certificate.
# [proof->req~predicate-unary-maps~1]
# [proof->req~span-family-correspondence~1]
def fiber_eval_respects(-A: Data, -B: Data, -H: Data, -I: Data,
                         +q: Raw.Code<A,B,H>, +key: Fn.Code<H,I>, respect: Core.Respect(A,B,H,I,q,key),
                         -a: A, +i: Family.Fiber<A,B,H,q,a>, +j: Family.Fiber<A,B,H,q,a>,
                         same: FiberSame(A,B,H,I,q,key,a,i,j)) ->
    Family.EvalSame(A,B,H,q,Family.index(A,B,H,q,a,i),Family.index(A,B,H,q,a,j)):
  match q:
    case Raw.Code{s,Fn.Code{t}}:
      Core.target_ends(A,B,H,q,Family.index(A,B,H,q,a,i),Family.index(A,B,H,q,a,j),
        respect(Family.index(A,B,H,q,a,i),Family.index(A,B,H,q,a,j),same))
