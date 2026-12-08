import Base
import ../semantic/Function.bend as Fn

# SoSyM B.1 Definitions 1–5: links have identity independently of endpoints.
# [impl->req~span-representation~1]
type Code<-A: Data, -B: Data, -L: Data> is Data:
  Code{source: Fn.Code<L,A>, target: Fn.Code<L,B>}

def source(-A: Data, -B: Data, -L: Data, q: Code<A,B,L>) -> Fn.Code<L,A>:
  match q:
    case Code{s,t}:
      s

def target(-A: Data, -B: Data, -L: Data, q: Code<A,B,L>) -> Fn.Code<L,B>:
  match q:
    case Code{s,t}:
      t

def Valid(-A: Data, -B: Data, -L: Data, q: Code<A,B,L>) -> Type:
  match q:
    case Code{s,t}:
      Fn.Realizes(L,A,s) & Fn.Realizes(L,B,t)

# Endpoint descriptions require live totality evidence, as for semantic graphs.
type Span<-A: Data, -B: Data, -L: Data> is Type:
  Span{+code: Code<A,B,L>, valid: Valid(A,B,L,code)}

# Reduction keeps existence of an original link, not a count of proof witnesses.
def Red(-A: Data, -B: Data, -L: Data, q: Code<A,B,L>, -a: A, -b: B) -> Type:
  match q:
    case Code{Fn.Code{s},Fn.Code{t}}:
      &l: L -> ({s(l) == a : A} & {t(l) == b : B})

# [impl->req~span-inversion~1]
def inverse(-A: Data, -B: Data, -L: Data, q: Code<A,B,L>) -> Code<B,A,L>:
  match q:
    case Code{s,t}:
      Code{t,s}

def inverse_span(-A: Data, -B: Data, -L: Data, q: Span<A,B,L>) -> Span<B,A,L>:
  match q:
    case Span{Code{s,t},valid}:
      match valid:
        case (rs,rt):
          Span{Code{t,s},(rt,rs)}

def of_function(-A: Data, -B: Data, f: Fn.Code<A,B>) -> Code<A,B,A>:
  Code{Fn.identity(A),f}

def function_span(-A: Data, -B: Data, +f: Fn.Code<A,B>, rf: Fn.Realizes(A,B,f)) -> Span<A,B,A>:
  Span{of_function(A,B,f),(Fn.realize_identity(A),rf)}

# [proof->req~span-inversion~1]
def inverse_inverse(-A: Data, -B: Data, -L: Data, +q: Code<A,B,L>) ->
    {inverse(B,A,L,inverse(A,B,L,q)) == q : Code<A,B,L>}:
  match q:
    case Code{s,t}:
      {==}

# [proof->req~span-inversion~1]
def red_inverse(-A: Data, -B: Data, -L: Data, +q: Code<A,B,L>, -a: A, -b: B,
                red: Red(B,A,L,inverse(A,B,L,q),b,a)) -> Red(A,B,L,q,a,b):
  match q:
    case Code{Fn.Code{s},Fn.Code{t}}:
      match red:
        case (l,(ht,hs)):
          (l,(hs,ht))

# [proof->req~span-inversion~1]
def inverse_red(-A: Data, -B: Data, -L: Data, +q: Code<A,B,L>, -a: A, -b: B,
                red: Red(A,B,L,q,a,b)) -> Red(B,A,L,inverse(A,B,L,q),b,a):
  match q:
    case Code{Fn.Code{s},Fn.Code{t}}:
      match red:
        case (l,(hs,ht)):
          (l,(ht,hs))

def underlying(-A: Data, -B: Data, -L: Data, q: Span<A,B,L>) -> Code<A,B,L>:
  match q:
    case Span{code,valid}:
      code

def Endpoints(-A: Data, -B: Data, -L: Data, -K: Data,
              q: Code<A,B,L>, r: Code<A,B,K>, -x: L, -y: K) -> Type:
  match q r:
    case Code{Fn.Code{qs},Fn.Code{qt}} Code{Fn.Code{rs},Fn.Code{rt}}:
      {rs(y) == qs(x) : A} & {rt(y) == qt(x) : B}
