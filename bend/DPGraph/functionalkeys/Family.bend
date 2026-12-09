import Base
import ../semantic/Function.bend as Fn
import ../support/Core.bend as Key
import ../predicates/Unary.bend as Unary
import ./Normalize.bend as Normalize
import ../bagkeys/Members.bend as Members
import ../bagkeys/Meaning.bend as Meaning
import ../bagkeys/Transport.bend as Transport
import ./Tuple.bend as Tuple

# The two independent normalizations are the unchanged bag-key transport packet.
def Isos(-N: Data, -A: Data, -B: N -> Data, -H: N -> Data, -I: N -> Data,
    +q: Members.Code<N,A,B,H,I>, +f: Tuple.Code<N,A,B>) -> Type:
  Transport.Isos(N,A,B,H,Tuple.Sources(N,A),I,Tuple.Sources(N,A),q,Tuple.members(N,A,B,f))

# [proof->req~predicate-key-functional~1]
def key_to_tuple(-N: Data, -A: Data, -B: N -> Data, -H: N -> Data, -I: N -> Data,
    +q: Members.Code<N,A,B,H,I>, +f: Tuple.Code<N,A,B>, isos: Isos(N,A,B,H,I,q,f),
    key: Meaning.KeyLaw(N,A,B,H,I,q)) -> Tuple.Injective(N,A,B,f):
  Tuple.key_to_injective(N,A,B,f,Transport.key_forward(N,A,B,H,Tuple.Sources(N,A),I,Tuple.Sources(N,A),q,Tuple.members(N,A,B,f),isos,key))

# [proof->req~predicate-key-functional~1]
def key_of_tuple(-N: Data, -A: Data, -B: N -> Data, -H: N -> Data, -I: N -> Data,
    +q: Members.Code<N,A,B,H,I>, +f: Tuple.Code<N,A,B>, isos: Isos(N,A,B,H,I,q,f),
    injective: Tuple.Injective(N,A,B,f)) -> Meaning.KeyLaw(N,A,B,H,I,q):
  Transport.key_backward(N,A,B,H,Tuple.Sources(N,A),I,Tuple.Sources(N,A),q,Tuple.members(N,A,B,f),isos,Tuple.key_of_injective(N,A,B,f,injective))


# Each independently consumed normalization has the same fixed value descriptor.
def Input(-N: Data, -A: Data, -B: N -> Data, -H: N -> Data, -I: N -> Data,
    +q: Members.Code<N,A,B,H,I>, +f: Tuple.Code<N,A,B>, -i: N) -> Type:
  Normalize.Certificate<A,B(i),H(i),Members.member(N,A,B,H,I,q,i),Tuple.component(N,A,B,f,i)> &
    (Key.Respect(A,B(i),H(i),I(i),Members.member(N,A,B,H,I,q,i),Members.key(N,A,B,H,I,q,i)) &
     Unary.SingleValued(A,B(i),H(i),I(i),Members.member(N,A,B,H,I,q,i),Members.key(N,A,B,H,I,q,i)))

def normalize_pair(-N: Data, -A: Data, -B: N -> Data, -H: N -> Data, -I: N -> Data,
    +q: Members.Code<N,A,B,H,I>, +f: Tuple.Code<N,A,B>, -i: N,
    pair: Input(N,A,B,H,I,q,f,i) & Input(N,A,B,H,I,q,f,i)) ->
    (Transport.MemberIso(N,A,B,H,Tuple.Sources(N,A),I,Tuple.Sources(N,A),q,Tuple.members(N,A,B,f),i) &
     Transport.MemberIso(N,A,B,H,Tuple.Sources(N,A),I,Tuple.Sources(N,A),q,Tuple.members(N,A,B,f),i)):
  match f:
    case Tuple.Code{ff}:
      match pair:
        case ((first,(respect,single)),(second,(respect2,single2))):
          (Normalize.iso(A,B(i),H(i),I(i),Members.member(N,A,B,H,I,q,i),Members.key(N,A,B,H,I,q,i),Fn.Code{ff(i)},first,respect,single),
           Normalize.iso(A,B(i),H(i),I(i),Members.member(N,A,B,H,I,q,i),Members.key(N,A,B,H,I,q,i),Fn.Code{ff(i)},second,respect2,single2))

# [proof->req~predicate-key-functional~1]
def normalizations(-N: Data, -A: Data, -B: N -> Data, -H: N -> Data, -I: N -> Data,
    +q: Members.Code<N,A,B,H,I>, +f: Tuple.Code<N,A,B>,
    inputs: @+i: N -> (Input(N,A,B,H,I,q,f,i) & Input(N,A,B,H,I,q,f,i))) -> Isos(N,A,B,H,I,q,f):
  i => normalize_pair(N,A,B,H,I,q,f,i,inputs(i))
