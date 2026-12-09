import Base
import ../semantic/Function.bend as Fn

# Exact image presentations are supplied. No native quotient or generic choice
# constructor is assumed: every used value has a live original representative.
# [impl->req~dpgraph-referent-image~1]
type Code<-A: Data, -B: Data, -H: Data> is Data:
  Code{+label: Fn.Code<A,H>, +referent: Fn.Code<H,B>, +representative: Fn.Code<H,A>}

def label(-A: Data, -B: Data, -H: Data, code: Code<A,B,H>) -> Fn.Code<A,H>:
  match code:
    case Code{l,e,r}:
      l

def referent(-A: Data, -B: Data, -H: Data, code: Code<A,B,H>) -> Fn.Code<H,B>:
  match code:
    case Code{l,e,r}:
      e

def representative(-A: Data, -B: Data, -H: Data, code: Code<A,B,H>) -> Fn.Code<H,A>:
  match code:
    case Code{l,e,r}:
      r

def EqAt(-A: Data, -B: Data, f: Fn.Code<A,B>, -x: A, -y: B) -> Data:
  match f:
    case Fn.Code{f}:
      {f(x) == y : B}

def Same(-A: Data, -B: Data, f: Fn.Code<A,B>, -x: A, -y: A) -> Data:
  match f:
    case Fn.Code{f}:
      {f(x) == f(y) : B}

type Images<-A: Data, -H: Data, -f: Fn.Code<A,H>, -x: A, -y: A> is Data:
  Images{+first: H, +second: H, +first_eq: EqAt(A,H,f,x,first), +second_eq: EqAt(A,H,f,y,second)}

def PairRealizes(-A: Data, -H: Data, +f: Fn.Code<A,H>) -> Type:
  @+x: A -> @+y: A -> Images<A,H,f,x,y>

def FactorAt(-A: Data, -B: Data, -H: Data, f: Fn.Code<A,B>, code: Code<A,B,H>, -x: A) -> Data:
  match f code:
    case Fn.Code{f} Code{Fn.Code{l},Fn.Code{e},r}:
      {e(l(x)) == f(x) : B}

type Factors<-A: Data, -B: Data, -H: Data, -f: Fn.Code<A,B>, -code: Code<A,B,H>, -x: A, -y: A> is Data:
  Factors{+first: FactorAt(A,B,H,f,code,x), +second: FactorAt(A,B,H,f,code,y)}

def FactorPair(-A: Data, -B: Data, -H: Data, +f: Fn.Code<A,B>, +code: Code<A,B,H>) -> Type:
  @+x: A -> @+y: A -> Factors<A,B,H,f,code,x,y>

def Injective(-H: Data, -B: Data, +e: Fn.Code<H,B>) -> Type:
  @+x: H -> @+y: H -> Same(H,B,e,x,y) -> {x == y : H}

def SectionAt(-A: Data, -B: Data, -H: Data, code: Code<A,B,H>, -x: H) -> Data:
  match code:
    case Code{Fn.Code{l},e,Fn.Code{r}}:
      {l(r(x)) == x : H}

# Extra paired queries certify the same label, never different representatives.
# [impl->req~dpgraph-referent-image~1]
type Valid<-A: Data, -B: Data, -H: Data, -f: Fn.Code<A,B>, -code: Code<A,B,H>> is Type:
  Valid{labels: PairRealizes(A,H,label(A,B,H,code)),
        referents: Fn.Realizes(H,B,referent(A,B,H,code)),
        representatives: Fn.Realizes(H,A,representative(A,B,H,code)),
        factor: FactorPair(A,B,H,f,code),
        injective: Injective(H,B,referent(A,B,H,code)),
        section: @+x: H -> SectionAt(A,B,H,code,x)}

def realize_pair_first(-A: Data, -H: Data, +f: Fn.Code<A,H>, -x: A, pair: Images<A,H,f,x,x>) -> Fn.RealizationAt(A,H,f,x):
  match f:
    case Fn.Code{f}:
      match pair:
        case Images{a,b,ha,hb}:
          (a,Equal.sym(H,f(x),a,ha))

# [proof->req~dpgraph-referent-image~1]
def realize_label(-A: Data, -H: Data, +f: Fn.Code<A,H>, live: PairRealizes(A,H,f)) -> Fn.Realizes(A,H,f):
  x => realize_pair_first(A,H,f,x,live(x,x))

# Equal used identities have exactly equal original referents.
# [proof->req~dpgraph-referent-image~1]
def same_forward(-A: Data, -B: Data, -H: Data, +f: Fn.Code<A,B>, +code: Code<A,B,H>,
                   -x: A, -y: A, pair: Factors<A,B,H,f,code,x,y>, same: Same(A,H,label(A,B,H,code),x,y)) -> Same(A,B,f,x,y):
  match f code:
    case Fn.Code{f} Code{Fn.Code{l},Fn.Code{e},r}:
      match pair:
        case Factors{fx,fy}:
          Equal.trans(B,f(x),e(l(x)),f(y),Equal.sym(B,e(l(x)),f(x),fx),
            Equal.trans(B,e(l(x)),e(l(y)),f(y),Equal.cong(H,B,e,l(x),l(y),same),fy))

def same_backward_at(-A: Data, -B: Data, -H: Data, +f: Fn.Code<A,B>, +code: Code<A,B,H>,
                       -x: A, -y: A, pair: Factors<A,B,H,f,code,x,y>,
                       injective: Injective(H,B,referent(A,B,H,code)), images: Images<A,H,label(A,B,H,code),x,y>, same: Same(A,B,f,x,y)) ->
    Same(A,H,label(A,B,H,code),x,y):
  match f code:
    case Fn.Code{f} Code{Fn.Code{l},Fn.Code{e},r}:
      match pair images:
        case Factors{fx,fy} Images{a,b,ha,hb}:
          Equal.trans(H,l(x),a,l(y),ha,
            Equal.trans(H,a,b,l(y),injective(a,b,
              Equal.trans(B,e(a),e(l(x)),e(b),Equal.cong(H,B,e,a,l(x),Equal.sym(H,l(x),a,ha)),
                Equal.trans(B,e(l(x)),f(x),e(b),fx,
                  Equal.trans(B,f(x),f(y),e(b),same,
                    Equal.trans(B,f(y),e(l(y)),e(b),Equal.sym(B,e(l(y)),f(y),fy),Equal.cong(H,B,e,l(y),b,hb)))))),
              Equal.sym(H,l(y),b,hb)))

# [proof->req~dpgraph-referent-image~1]
def same_backward(-A: Data, -B: Data, -H: Data, +f: Fn.Code<A,B>, +code: Code<A,B,H>,
                    labels: PairRealizes(A,H,label(A,B,H,code)), factor: FactorPair(A,B,H,f,code),
                    injective: Injective(H,B,referent(A,B,H,code)), +x: A, +y: A, same: Same(A,B,f,x,y)) ->
    Same(A,H,label(A,B,H,code),x,y):
  same_backward_at(A,B,H,f,code,x,y,factor(x,y),injective,labels(x,y),same)

# The original occurrence is returned, together with its exact used identity.
def preimage_finish(-A: Data, -B: Data, -H: Data, +code: Code<A,B,H>, -h: H,
                      section: SectionAt(A,B,H,code,h), result: Fn.RealizationAt(H,A,representative(A,B,H,code),h)) ->
    &a: A -> EqAt(A,H,label(A,B,H,code),a,h):
  match code:
    case Code{Fn.Code{l},e,Fn.Code{r}}:
      match result:
        case (a,same):
          (a,Equal.trans(H,l(a),l(r(h)),h,Equal.cong(A,H,l,a,r(h),same),section))

# [proof->req~dpgraph-referent-image~1]
def surjective(-A: Data, -B: Data, -H: Data, +code: Code<A,B,H>,
                 representatives: Fn.Realizes(H,A,representative(A,B,H,code)), section: @+h: H -> SectionAt(A,B,H,code,h)) ->
    (@+h: H -> (&a: A -> EqAt(A,H,label(A,B,H,code),a,h))):
  h => preimage_finish(A,B,H,code,h,section(h),representatives(h))
