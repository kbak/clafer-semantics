import Base
import ../signature/Index.bend as Index
import ./Family.bend as Family

# SoSyM Table 3: every target has an actual incident member and link.
# [impl->req~predicate-cover~1]
def At(-N: Data, -B: Data, -A: N -> Data, -H: N -> Data, -I: N -> Data,
         +family: Family.Code<N,B,A,H,I>, -b: B) -> Type:
  &i: N -> (&h: H(i) -> Family.TargetAt(N,B,A,H,I,family,i,h,b))

def Cover(-N: Data, -B: Data, -A: N -> Data, -H: N -> Data, -I: N -> Data,
            +family: Family.Code<N,B,A,H,I>) -> Type:
  @+b: B -> At(N,B,A,H,I,family,b)

# Accepted Q8 correction, SoSyM Section 6.1.2/Figure 21: different
# members cannot share a target, even when their source objects coincide.
# [impl->req~predicate-disjointness~1]
def Disjoint(-N: Data, -B: Data, -A: N -> Data, -H: N -> Data, -I: N -> Data,
               +family: Family.Code<N,B,A,H,I>) -> Type:
  @+i: N -> @+j: N -> @+h: H(i) -> @+k: H(j) ->
    Family.TargetSame(N,B,A,H,I,family,i,j,h,k) -> {i == j : N}

def zero_at(-B: Data, -A: Index.At(0n) -> Data, -H: Index.At(0n) -> Data, -I: Index.At(0n) -> Data,
              -family: Family.Code<Index.At(0n),B,A,H,I>, -b: B,
              result: At(Index.At(0n),B,A,H,I,family,b)) -> Empty:
  match result:
    case (i,rest):
      i

# [proof->req~predicate-cover~1]
def zero_to_empty(-B: Data, -A: Index.At(0n) -> Data, -H: Index.At(0n) -> Data, -I: Index.At(0n) -> Data,
                    +family: Family.Code<Index.At(0n),B,A,H,I>, cover: Cover(Index.At(0n),B,A,H,I,family)) -> (@+b: B -> Empty):
  b => zero_at(B,A,H,I,family,b,cover(b))

# [proof->req~predicate-cover~1]
def zero_of_empty(-B: Data, -A: Index.At(0n) -> Data, -H: Index.At(0n) -> Data, -I: Index.At(0n) -> Data,
                    +family: Family.Code<Index.At(0n),B,A,H,I>, empty: @+b: B -> Empty) -> Cover(Index.At(0n),B,A,H,I,family):
  b => Index.absurd(At(Index.At(0n),B,A,H,I,family,b),empty(b))

# [proof->req~predicate-disjointness~1]
def zero_disjoint(-B: Data, -A: Index.At(0n) -> Data, -H: Index.At(0n) -> Data, -I: Index.At(0n) -> Data,
                    +family: Family.Code<Index.At(0n),B,A,H,I>) -> Disjoint(Index.At(0n),B,A,H,I,family):
  i => j => h => k => same => Index.absurd({i == j : Index.At(0n)},i)
