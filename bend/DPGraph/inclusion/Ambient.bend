import Base
import ../semantic/Function.bend as Fn

# Arbitrary subsets are presented by injective carriers with live ambient values.
# No membership decision procedure or finite enumeration is required.
# [impl->req~predicate-unary-maps~1]
def Equal(-A: Data, -B: Data, -U: Data, fa: Fn.Code<A,U>, fb: Fn.Code<B,U>, -a: A, -b: B) -> Data:
  match fa fb:
    case Fn.Code{f} Fn.Code{g}:
      {f(a) == g(b) : U}

def Injective(-A: Data, -U: Data, +code: Fn.Code<A,U>) -> Type:
  @+x: A -> @+y: A -> Equal(A,A,U,code,code,x,y) -> {x == y : A}

def Valid(-A: Data, -U: Data, +code: Fn.Code<A,U>) -> Type:
  Fn.Realizes(A,U,code) & Injective(A,U,code)

type Embedding<-A: Data, -U: Data> is Type:
  Embedding{+code: Fn.Code<A,U>, valid: Valid(A,U,code)}

def identity(-A: Data) -> Embedding<A,A>:
  Embedding{Fn.identity(A),(Fn.realize_identity(A),x => y => eq => eq)}
