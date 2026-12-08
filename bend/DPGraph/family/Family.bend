import Base
import ../semantic/Function.bend as Fn
import ../span/Span.bend as Span

# SoSyM B.1 Definitions 3–5 and Theorem 1. A total index carrier is the
# dependent sum of the source-indexed carriers; ownership selects each fiber.
# [impl->req~span-family-correspondence~1]
type Family<-A: Data, -B: Data, -L: Data> is Type:
  Family{+code: Span.Code<A,B,L>, valid: Span.Valid(A,B,L,code)}

def underlying(-A: Data, -B: Data, -L: Data, f: Family<A,B,L>) -> Span.Code<A,B,L>:
  match f:
    case Family{code,valid}:
      code

def Member(-A: Data, -B: Data, -L: Data, q: Span.Code<A,B,L>, -a: A, -x: L) -> Data:
  match q:
    case Span.Code{Fn.Code{s},t}:
      {s(x) == a : A}

# The ownership certificate is live; erasure cannot admit a false fiber member.
type Fiber<-A: Data, -B: Data, -L: Data, -q: Span.Code<A,B,L>, -a: A> is Data:
  Fiber{+index: L, +member: Member(A,B,L,q,a,index)}

def index(-A: Data, -B: Data, -L: Data, -q: Span.Code<A,B,L>, -a: A, i: Fiber<A,B,L,q,a>) -> L:
  match i:
    case Fiber{x,member}:
      x

# Fiber identity compares the original index; certificates add no identities.
def SameIndex(-A: Data, -B: Data, -L: Data, -q: Span.Code<A,B,L>, -a: A,
              i: Fiber<A,B,L,q,a>, j: Fiber<A,B,L,q,a>) -> Data:
  {index(A,B,L,q,a,i) == index(A,B,L,q,a,j) : L}

def same_refl(-A: Data, -B: Data, -L: Data, -q: Span.Code<A,B,L>, -a: A, i: Fiber<A,B,L,q,a>) -> SameIndex(A,B,L,q,a,i,i):
  {==}

def same_sym(-A: Data, -B: Data, -L: Data, -q: Span.Code<A,B,L>, -a: A,
             i: Fiber<A,B,L,q,a>, j: Fiber<A,B,L,q,a>, eq: SameIndex(A,B,L,q,a,i,j)) -> SameIndex(A,B,L,q,a,j,i):
  Equal.sym(L,index(A,B,L,q,a,i),index(A,B,L,q,a,j),eq)

def same_trans(-A: Data, -B: Data, -L: Data, -q: Span.Code<A,B,L>, -a: A,
               i: Fiber<A,B,L,q,a>, j: Fiber<A,B,L,q,a>, k: Fiber<A,B,L,q,a>,
               ij: SameIndex(A,B,L,q,a,i,j), jk: SameIndex(A,B,L,q,a,j,k)) -> SameIndex(A,B,L,q,a,i,k):
  Equal.trans(L,index(A,B,L,q,a,i),index(A,B,L,q,a,j),index(A,B,L,q,a,k),ij,jk)

def Red(-A: Data, -B: Data, -L: Data, +q: Span.Code<A,B,L>, -a: A, -b: B) -> Type:
  match q:
    case Span.Code{s,Fn.Code{t}}:
      &i: Fiber<A,B,L,q,a> -> {t(index(A,B,L,q,a,i)) == b : B}

# The total index carrier already is the owned dependent sum. Neither
# conversion replaces it with endpoint pairs or certificate identities.
# [impl->req~span-family-correspondence~1]
def from_span(-A: Data, -B: Data, -L: Data, q: Span.Span<A,B,L>) -> Family<A,B,L>:
  match q:
    case Span.Span{code,valid}:
      Family{code,valid}

# [impl->req~span-family-correspondence~1]
def to_span(-A: Data, -B: Data, -L: Data, f: Family<A,B,L>) -> Span.Span<A,B,L>:
  match f:
    case Family{code,valid}:
      Span.Span{code,valid}

# [proof->req~span-family-correspondence~1]
def red_from_span(-A: Data, -B: Data, -L: Data, +q: Span.Code<A,B,L>, -a: A, -b: B,
                   red: Span.Red(A,B,L,q,a,b)) -> Red(A,B,L,q,a,b):
  match q:
    case Span.Code{Fn.Code{s},Fn.Code{t}}:
      match red:
        case (x,(hs,ht)):
          (Fiber{x,hs},ht)

# [proof->req~span-family-correspondence~1]
def red_to_span(-A: Data, -B: Data, -L: Data, +q: Span.Code<A,B,L>, -a: A, -b: B,
                 red: Red(A,B,L,q,a,b)) -> Span.Red(A,B,L,q,a,b):
  match q:
    case Span.Code{Fn.Code{s},Fn.Code{t}}:
      match red:
        case (Fiber{x,hs},ht):
          (x,(hs,ht))

def EvalSame(-A: Data, -B: Data, -L: Data, q: Span.Code<A,B,L>, -x: L, -y: L) -> Data:
  match q:
    case Span.Code{s,Fn.Code{t}}:
      {t(x) == t(y) : B}

# Evaluation respects exactly the same index identity, independent of evidence.
# [proof->req~span-family-correspondence~1]
def eval_respects(-A: Data, -B: Data, -L: Data, +q: Span.Code<A,B,L>, -a: A,
                  i: Fiber<A,B,L,q,a>, j: Fiber<A,B,L,q,a>, eq: SameIndex(A,B,L,q,a,i,j)) ->
    EvalSame(A,B,L,q,index(A,B,L,q,a,i),index(A,B,L,q,a,j)):
  match q:
    case Span.Code{s,Fn.Code{t}}:
      Equal.cong(L,B,t,index(A,B,L,q,a,i),index(A,B,L,q,a,j),eq)

def evaluate(-A: Data, -B: Data, -L: Data, +q: Span.Code<A,B,L>,
             rt: Fn.Realizes(L,B,Span.target(A,B,L,q)), -a: A, +i: Fiber<A,B,L,q,a>) ->
    Fn.RealizationAt(L,B,Span.target(A,B,L,q),index(A,B,L,q,a,i)):
  rt(index(A,B,L,q,a,i))
