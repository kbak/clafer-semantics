import Base
import ../signature/Index.bend as Index
import ./Members.bend as Members
import ./Bag.bend as Bag

# Each component compares complete bags of original link identities.
def AllBags(-N: Data, -A: Data, -B: N -> Data, -H: N -> Data, -I: N -> Data,
              +family: Members.Code<N,A,B,H,I>, -a: A, -b: A) -> Type:
  @+i: N -> Bag.BagEquiv(A,B(i),H(i),H(i),I(i),I(i),Members.member(N,A,B,H,I,family,i),Members.member(N,A,B,H,I,family,i),Members.key(N,A,B,H,I,family,i),Members.key(N,A,B,H,I,family,i),a,b)

# SoSyM Table 3/Figure 21c. No member totality or set-valuedness is assumed.
# [impl->req~predicate-key~1]
def KeyLaw(-N: Data, -A: Data, -B: N -> Data, -H: N -> Data, -I: N -> Data,
             +family: Members.Code<N,A,B,H,I>) -> Type:
  @+a: A -> @+b: A -> AllBags(N,A,B,H,I,family,a,b) -> {a == b : A}

def SourceSubsingleton(-A: Data) -> Type:
  @+a: A -> @+b: A -> {a == b : A}

# [proof->req~predicate-key~1]
def zero_to_subsingleton(-A: Data, -B: Index.At(0n) -> Data, -H: Index.At(0n) -> Data, -I: Index.At(0n) -> Data,
                           +family: Members.Code<Index.At(0n),A,B,H,I>, key: KeyLaw(Index.At(0n),A,B,H,I,family)) -> SourceSubsingleton(A):
  a => b => key(a,b,i => Index.absurd(Bag.BagEquiv(A,B(i),H(i),H(i),I(i),I(i),Members.member(Index.At(0n),A,B,H,I,family,i),Members.member(Index.At(0n),A,B,H,I,family,i),Members.key(Index.At(0n),A,B,H,I,family,i),Members.key(Index.At(0n),A,B,H,I,family,i),a,b),i))

# [proof->req~predicate-key~1]
def of_subsingleton(-N: Data, -A: Data, -B: N -> Data, -H: N -> Data, -I: N -> Data,
                      +family: Members.Code<N,A,B,H,I>, single: SourceSubsingleton(A)) -> KeyLaw(N,A,B,H,I,family):
  a => b => bags => single(a,b)

# [proof->req~predicate-key~1]
def zero_of_subsingleton(-A: Data, -B: Index.At(0n) -> Data, -H: Index.At(0n) -> Data, -I: Index.At(0n) -> Data,
                           +family: Members.Code<Index.At(0n),A,B,H,I>, single: SourceSubsingleton(A)) -> KeyLaw(Index.At(0n),A,B,H,I,family):
  of_subsingleton(Index.At(0n),A,B,H,I,family,single)
