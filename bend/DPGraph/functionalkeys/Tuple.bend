import Base
import ../semantic/Function.bend as Fn
import ../bagkeys/Members.bend as Members
import ../bagkeys/Meaning.bend as Meaning
import ../signature/Index.bend as Index
import ./Function.bend as Function

# Arbitrary dependent indices include every finite arity and zero.
type Code<-N: Data, -A: Data, -B: N -> Data> is Data:
  Code{-run: @i: N -> A -> B(i)}

def component(-N: Data, -A: Data, -B: N -> Data, f: Code<N,A,B>, -i: N) -> Fn.Code<A,B(i)>:
  match f:
    case Code{ff}:
      Fn.Code{ff(i)}

def Sources(-N: Data, A: Data, i: N) -> Data:
  A

def members(-N: Data, -A: Data, -B: N -> Data, f: Code<N,A,B>) -> Members.Code<N,A,B,Sources(N,A),Sources(N,A)>:
  match f:
    case Code{ff}:
      Members.Code{i => a => a,ff,i => a => a}

# Pointwise equality avoids equality between function closures.
# [impl->req~predicate-key-functional~1]
def Same(-N: Data, -A: Data, -B: N -> Data, +f: Code<N,A,B>, -a: A, -b: A) -> Type:
  @+i: N -> Function.ValueSame(A,B(i),component(N,A,B,f,i),a,b)

def Injective(-N: Data, -A: Data, -B: N -> Data, +f: Code<N,A,B>) -> Type:
  @+a: A -> @+b: A -> Same(N,A,B,f,a,b) -> {a == b : A}

# [proof->req~predicate-key-functional~1]
def key_to_injective(-N: Data, -A: Data, -B: N -> Data, +f: Code<N,A,B>,
    key: Meaning.KeyLaw(N,A,B,Sources(N,A),Sources(N,A),members(N,A,B,f))) -> Injective(N,A,B,f):
  match f:
    case Code{ff}:
      a => b => same => key(a,b,i => Function.bag_of_value(A,B(i),Fn.Code{ff(i)},a,b,same(i)))

# [proof->req~predicate-key-functional~1]
def key_of_injective(-N: Data, -A: Data, -B: N -> Data, +f: Code<N,A,B>, injective: Injective(N,A,B,f)) ->
    Meaning.KeyLaw(N,A,B,Sources(N,A),Sources(N,A),members(N,A,B,f)):
  match f:
    case Code{ff}:
      a => b => bags => injective(a,b,i => Function.bag_to_value(A,B(i),Fn.Code{ff(i)},a,b,bags(i)))

def of_subsingleton(-N: Data, -A: Data, -B: N -> Data, +f: Code<N,A,B>, single: Meaning.SourceSubsingleton(A)) -> Injective(N,A,B,f):
  a => b => same => single(a,b)

# [proof->req~predicate-key-functional~1]
def zero_to_subsingleton(-A: Data, -B: Index.At(0n) -> Data, +f: Code<Index.At(0n),A,B>, injective: Injective(Index.At(0n),A,B,f)) -> Meaning.SourceSubsingleton(A):
  Meaning.zero_to_subsingleton(A,B,Sources(Index.At(0n),A),Sources(Index.At(0n),A),members(Index.At(0n),A,B,f),key_of_injective(Index.At(0n),A,B,f,injective))
