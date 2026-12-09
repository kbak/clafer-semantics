import Base
import ../semantic/Function.bend as Fn
import ../span/Span.bend as Raw
import ../admitted/Span.bend as Ends
import ../family/Family.bend as Family
import ../support/Core.bend as Key
import ../predicates/Unary.bend as Predicate
import ./Iso.bend as Iso

# SoSyM B.1 and A.1: endpoint-preserving link isomorphism preserves unary maps.
def total_finish(-A: Data, -B: Data, -H: Data, -K: Data,
                  +q: Raw.Code<A,B,H>, +r: Raw.Code<A,B,K>, +relation: Iso.Code<H,K>, -a: A, -x: H,
                  owned: Family.Member(A,B,H,q,a,x), result: Iso.ForwardAt(A,B,H,K,q,r,relation,x)) ->
    (&y: K -> Family.Member(A,B,K,r,a,y)):
  match q r:
    case Raw.Code{Fn.Code{qs},qt} Raw.Code{Fn.Code{rs},rt}:
      match result:
        case (y,Iso.Rel{core,Ends.Ends{es,et}}):
          (y,Equal.trans(A,rs(y),qs(x),a,Equal.sym(A,qs(x),rs(y),es),owned))

def total_at(-A: Data, -B: Data, -H: Data, -K: Data,
              +q: Raw.Code<A,B,H>, +r: Raw.Code<A,B,K>, +relation: Iso.Code<H,K>, forth: Iso.Forth(A,B,H,K,q,r,relation),
              -a: A, +x: H, owned: Family.Member(A,B,H,q,a,x)) -> (&y: K -> Family.Member(A,B,K,r,a,y)):
  total_finish(A,B,H,K,q,r,relation,a,x,owned,Iso.lift_forward(A,B,H,K,q,r,relation,forth,x))

def total_step(-A: Data, -B: Data, -H: Data, -K: Data,
                +q: Raw.Code<A,B,H>, +r: Raw.Code<A,B,K>, +relation: Iso.Code<H,K>, forth: Iso.Forth(A,B,H,K,q,r,relation),
                -a: A, result: &x: H -> Family.Member(A,B,H,q,a,x)) -> (&y: K -> Family.Member(A,B,K,r,a,y)):
  match result:
    case (x,owned):
      total_at(A,B,H,K,q,r,relation,forth,a,x,owned)

# [proof->req~predicate-unary-maps~1]
def total_forward(-A: Data, -B: Data, -H: Data, -K: Data, -I: Data, -J: Data,
                   +q: Raw.Code<A,B,H>, +r: Raw.Code<A,B,K>, +fi: Fn.Code<H,I>, +gi: Fn.Code<K,J>,
                   e: Iso.Iso<A,B,H,K,I,J,q,r,fi,gi>, total: Predicate.Total(A,B,H,q)) -> Predicate.Total(A,B,K,r):
  match e:
    case Iso.Iso{relation,forth,back,out,into}:
      a => total_step(A,B,H,K,q,r,relation,forth,a,total(a))

# [proof->req~predicate-unary-maps~1]
def total_backward(-A: Data, -B: Data, -H: Data, -K: Data, -I: Data, -J: Data,
                    +q: Raw.Code<A,B,H>, +r: Raw.Code<A,B,K>, +fi: Fn.Code<H,I>, +gi: Fn.Code<K,J>,
                    e: Iso.Iso<A,B,H,K,I,J,q,r,fi,gi>, total: Predicate.Total(A,B,K,r)) -> Predicate.Total(A,B,H,q):
  total_forward(A,B,K,H,J,I,r,q,gi,fi,Iso.symm(A,B,H,K,I,J,q,r,fi,gi,e),total)

def pull_source(-A: Data, -B: Data, -H: Data, -K: Data, +q: Raw.Code<A,B,H>, +r: Raw.Code<A,B,K>,
                 -x: H, -x2: H, -y: K, -y2: K,
                 same: Ends.EqAt(K,K,A,Raw.source(A,B,K,r),Raw.source(A,B,K,r),y,y2),
                 first: Ends.Ends<A,B,H,K,q,r,x,y>, second: Ends.Ends<A,B,H,K,q,r,x2,y2>) ->
    Ends.EqAt(H,H,A,Raw.source(A,B,H,q),Raw.source(A,B,H,q),x,x2):
  match q r:
    case Raw.Code{Fn.Code{qs},qt} Raw.Code{Fn.Code{rs},rt}:
      match first second:
        case Ends.Ends{es,et} Ends.Ends{es2,et2}:
          Equal.trans(A,qs(x),rs(y),qs(x2),es,Equal.trans(A,rs(y),rs(y2),qs(x2),same,Equal.sym(A,qs(x2),rs(y2),es2)))

def single_at(-A: Data, -B: Data, -H: Data, -K: Data, -I: Data, -J: Data,
               +q: Raw.Code<A,B,H>, +r: Raw.Code<A,B,K>, +fi: Fn.Code<H,I>, +gi: Fn.Code<K,J>, +relation: Iso.Code<H,K>,
               out: Iso.Out(A,B,H,K,I,J,q,r,fi,gi,relation), single: Predicate.SingleValued(A,B,H,I,q,fi),
               +x: H, +x2: H, +y: K, +y2: K,
               same: Ends.EqAt(K,K,A,Raw.source(A,B,K,r),Raw.source(A,B,K,r),y,y2),
               +first: Iso.Rel<A,B,H,K,q,r,relation,x,y>, +second: Iso.Rel<A,B,H,K,q,r,relation,x2,y2>) -> Key.Same(K,J,gi,y,y2):
  out(x,x2,y,y2,single(x,x2,pull_source(A,B,H,K,q,r,x,x2,y,y2,same,
    Iso.endpoints(A,B,H,K,q,r,relation,x,y,first),Iso.endpoints(A,B,H,K,q,r,relation,x2,y2,second))),first,second)

def single_step(-A: Data, -B: Data, -H: Data, -K: Data, -I: Data, -J: Data,
                 +q: Raw.Code<A,B,H>, +r: Raw.Code<A,B,K>, +fi: Fn.Code<H,I>, +gi: Fn.Code<K,J>, +relation: Iso.Code<H,K>,
                 out: Iso.Out(A,B,H,K,I,J,q,r,fi,gi,relation), single: Predicate.SingleValued(A,B,H,I,q,fi), +y: K, +y2: K,
                 same: Ends.EqAt(K,K,A,Raw.source(A,B,K,r),Raw.source(A,B,K,r),y,y2),
                 result: Iso.BackAt(A,B,H,K,q,r,relation,y,y2)) -> Key.Same(K,J,gi,y,y2):
  match result:
    case (x,(x2,(first,second))):
      single_at(A,B,H,K,I,J,q,r,fi,gi,relation,out,single,x,x2,y,y2,same,first,second)

# Pair lifting obtains both preimages without copying an affine map.
# [proof->req~predicate-unary-maps~1]
def single_forward(-A: Data, -B: Data, -H: Data, -K: Data, -I: Data, -J: Data,
                    +q: Raw.Code<A,B,H>, +r: Raw.Code<A,B,K>, +fi: Fn.Code<H,I>, +gi: Fn.Code<K,J>,
                    e: Iso.Iso<A,B,H,K,I,J,q,r,fi,gi>, single: Predicate.SingleValued(A,B,H,I,q,fi)) -> Predicate.SingleValued(A,B,K,J,r,gi):
  match e:
    case Iso.Iso{relation,forth,back,out,into}:
      y => y2 => same => single_step(A,B,H,K,I,J,q,r,fi,gi,relation,out,single,y,y2,same,back(y,y2))

# [proof->req~predicate-unary-maps~1]
def single_backward(-A: Data, -B: Data, -H: Data, -K: Data, -I: Data, -J: Data,
                     +q: Raw.Code<A,B,H>, +r: Raw.Code<A,B,K>, +fi: Fn.Code<H,I>, +gi: Fn.Code<K,J>,
                     e: Iso.Iso<A,B,H,K,I,J,q,r,fi,gi>, single: Predicate.SingleValued(A,B,K,J,r,gi)) -> Predicate.SingleValued(A,B,H,I,q,fi):
  single_forward(A,B,K,H,J,I,r,q,gi,fi,Iso.symm(A,B,H,K,I,J,q,r,fi,gi,e),single)

def pull_ends(-A: Data, -B: Data, -H: Data, -K: Data, +q: Raw.Code<A,B,H>, +r: Raw.Code<A,B,K>,
               -x: H, -x2: H, -y: K, -y2: K, same: Ends.Ends<A,B,K,K,r,r,y,y2>,
               first: Ends.Ends<A,B,H,K,q,r,x,y>, second: Ends.Ends<A,B,H,K,q,r,x2,y2>) -> Ends.Ends<A,B,H,H,q,q,x,x2>:
  Ends.ends_trans(A,B,H,K,H,q,r,q,x,y,x2,first,
    Ends.ends_trans(A,B,K,K,H,r,r,q,y,y2,x2,same,Ends.ends_sym(A,B,H,K,q,r,x2,y2,second)))

def set_at(-A: Data, -B: Data, -H: Data, -K: Data, -I: Data, -J: Data,
            +q: Raw.Code<A,B,H>, +r: Raw.Code<A,B,K>, +fi: Fn.Code<H,I>, +gi: Fn.Code<K,J>, +relation: Iso.Code<H,K>,
            out: Iso.Out(A,B,H,K,I,J,q,r,fi,gi,relation), set: Predicate.SetValued(A,B,H,I,q,fi),
            +x: H, +x2: H, +y: K, +y2: K, same: Ends.Ends<A,B,K,K,r,r,y,y2>,
            +first: Iso.Rel<A,B,H,K,q,r,relation,x,y>, +second: Iso.Rel<A,B,H,K,q,r,relation,x2,y2>) -> Key.Same(K,J,gi,y,y2):
  out(x,x2,y,y2,set(x,x2,pull_ends(A,B,H,K,q,r,x,x2,y,y2,same,
    Iso.endpoints(A,B,H,K,q,r,relation,x,y,first),Iso.endpoints(A,B,H,K,q,r,relation,x2,y2,second))),first,second)

def set_step(-A: Data, -B: Data, -H: Data, -K: Data, -I: Data, -J: Data,
              +q: Raw.Code<A,B,H>, +r: Raw.Code<A,B,K>, +fi: Fn.Code<H,I>, +gi: Fn.Code<K,J>, +relation: Iso.Code<H,K>,
              out: Iso.Out(A,B,H,K,I,J,q,r,fi,gi,relation), set: Predicate.SetValued(A,B,H,I,q,fi), +y: K, +y2: K,
              same: Ends.Ends<A,B,K,K,r,r,y,y2>, result: Iso.BackAt(A,B,H,K,q,r,relation,y,y2)) -> Key.Same(K,J,gi,y,y2):
  match result:
    case (x,(x2,(first,second))):
      set_at(A,B,H,K,I,J,q,r,fi,gi,relation,out,set,x,x2,y,y2,same,first,second)

# [proof->req~predicate-unary-maps~1]
# [proof->req~span-set-valuedness~1]
def set_forward(-A: Data, -B: Data, -H: Data, -K: Data, -I: Data, -J: Data,
                 +q: Raw.Code<A,B,H>, +r: Raw.Code<A,B,K>, +fi: Fn.Code<H,I>, +gi: Fn.Code<K,J>,
                 e: Iso.Iso<A,B,H,K,I,J,q,r,fi,gi>, set: Predicate.SetValued(A,B,H,I,q,fi)) -> Predicate.SetValued(A,B,K,J,r,gi):
  match e:
    case Iso.Iso{relation,forth,back,out,into}:
      y => y2 => same => set_step(A,B,H,K,I,J,q,r,fi,gi,relation,out,set,y,y2,same,back(y,y2))

# [proof->req~predicate-unary-maps~1]
# [proof->req~span-set-valuedness~1]
def set_backward(-A: Data, -B: Data, -H: Data, -K: Data, -I: Data, -J: Data,
                  +q: Raw.Code<A,B,H>, +r: Raw.Code<A,B,K>, +fi: Fn.Code<H,I>, +gi: Fn.Code<K,J>,
                  e: Iso.Iso<A,B,H,K,I,J,q,r,fi,gi>, set: Predicate.SetValued(A,B,K,J,r,gi)) -> Predicate.SetValued(A,B,H,I,q,fi):
  set_forward(A,B,K,H,J,I,r,q,gi,fi,Iso.symm(A,B,H,K,I,J,q,r,fi,gi,e),set)
