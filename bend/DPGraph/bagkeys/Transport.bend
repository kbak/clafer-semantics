import Base
import ../isomorphism/Iso.bend as Iso
import ./Members.bend as Members
import ./Bag.bend as Bag
import ./Meaning.bend as Meaning

# Two independent witnesses support the two source-fiber actions. Their fixed
# member descriptions agree; their particular relabelings need not coincide.
def MemberIso(-N: Data, -A: Data, -B: N -> Data, -H: N -> Data, -K: N -> Data, -I: N -> Data, -J: N -> Data,
                +f: Members.Code<N,A,B,H,I>, +g: Members.Code<N,A,B,K,J>, -i: N) -> Type:
  Iso.Iso<A,B(i),H(i),K(i),I(i),J(i),Members.member(N,A,B,H,I,f,i),Members.member(N,A,B,K,J,g,i),Members.key(N,A,B,H,I,f,i),Members.key(N,A,B,K,J,g,i)>

# [impl->req~span-representation~1]
def Isos(-N: Data, -A: Data, -B: N -> Data, -H: N -> Data, -K: N -> Data, -I: N -> Data, -J: N -> Data,
           +f: Members.Code<N,A,B,H,I>, +g: Members.Code<N,A,B,K,J>) -> Type:
  @+i: N -> (MemberIso(N,A,B,H,K,I,J,f,g,i) & MemberIso(N,A,B,H,K,I,J,f,g,i))

def bags_forward_at(-N: Data, -A: Data, -B: N -> Data, -H: N -> Data, -K: N -> Data, -I: N -> Data, -J: N -> Data,
                      +f: Members.Code<N,A,B,H,I>, +g: Members.Code<N,A,B,K,J>, -i: N, -a: A, -b: A,
                      pair: MemberIso(N,A,B,H,K,I,J,f,g,i) & MemberIso(N,A,B,H,K,I,J,f,g,i),
                      bag: Bag.BagEquiv(A,B(i),H(i),H(i),I(i),I(i),Members.member(N,A,B,H,I,f,i),Members.member(N,A,B,H,I,f,i),Members.key(N,A,B,H,I,f,i),Members.key(N,A,B,H,I,f,i),a,b)) ->
    Bag.BagEquiv(A,B(i),K(i),K(i),J(i),J(i),Members.member(N,A,B,K,J,g,i),Members.member(N,A,B,K,J,g,i),Members.key(N,A,B,K,J,g,i),Members.key(N,A,B,K,J,g,i),a,b):
  match pair:
    case (first,second):
      Bag.forward(A,B(i),H(i),K(i),I(i),J(i),Members.member(N,A,B,H,I,f,i),Members.member(N,A,B,K,J,g,i),Members.key(N,A,B,H,I,f,i),Members.key(N,A,B,K,J,g,i),a,b,first,second,bag)

def bags_backward_at(-N: Data, -A: Data, -B: N -> Data, -H: N -> Data, -K: N -> Data, -I: N -> Data, -J: N -> Data,
                       +f: Members.Code<N,A,B,H,I>, +g: Members.Code<N,A,B,K,J>, -i: N, -a: A, -b: A,
                       pair: MemberIso(N,A,B,H,K,I,J,f,g,i) & MemberIso(N,A,B,H,K,I,J,f,g,i),
                       bag: Bag.BagEquiv(A,B(i),K(i),K(i),J(i),J(i),Members.member(N,A,B,K,J,g,i),Members.member(N,A,B,K,J,g,i),Members.key(N,A,B,K,J,g,i),Members.key(N,A,B,K,J,g,i),a,b)) ->
    Bag.BagEquiv(A,B(i),H(i),H(i),I(i),I(i),Members.member(N,A,B,H,I,f,i),Members.member(N,A,B,H,I,f,i),Members.key(N,A,B,H,I,f,i),Members.key(N,A,B,H,I,f,i),a,b):
  match pair:
    case (first,second):
      Bag.backward(A,B(i),H(i),K(i),I(i),J(i),Members.member(N,A,B,H,I,f,i),Members.member(N,A,B,K,J,g,i),Members.key(N,A,B,H,I,f,i),Members.key(N,A,B,K,J,g,i),a,b,first,second,bag)

# [proof->req~predicate-key~1]
def bags_forward(-N: Data, -A: Data, -B: N -> Data, -H: N -> Data, -K: N -> Data, -I: N -> Data, -J: N -> Data,
                   +f: Members.Code<N,A,B,H,I>, +g: Members.Code<N,A,B,K,J>, isos: Isos(N,A,B,H,K,I,J,f,g), -a: A, -b: A,
                   bags: Meaning.AllBags(N,A,B,H,I,f,a,b)) -> Meaning.AllBags(N,A,B,K,J,g,a,b):
  i => bags_forward_at(N,A,B,H,K,I,J,f,g,i,a,b,isos(i),bags(i))

# [proof->req~predicate-key~1]
def bags_backward(-N: Data, -A: Data, -B: N -> Data, -H: N -> Data, -K: N -> Data, -I: N -> Data, -J: N -> Data,
                    +f: Members.Code<N,A,B,H,I>, +g: Members.Code<N,A,B,K,J>, isos: Isos(N,A,B,H,K,I,J,f,g), -a: A, -b: A,
                    bags: Meaning.AllBags(N,A,B,K,J,g,a,b)) -> Meaning.AllBags(N,A,B,H,I,f,a,b):
  i => bags_backward_at(N,A,B,H,K,I,J,f,g,i,a,b,isos(i),bags(i))

# [proof->req~predicate-key~1]
def key_forward(-N: Data, -A: Data, -B: N -> Data, -H: N -> Data, -K: N -> Data, -I: N -> Data, -J: N -> Data,
                  +f: Members.Code<N,A,B,H,I>, +g: Members.Code<N,A,B,K,J>, isos: Isos(N,A,B,H,K,I,J,f,g),
                  key: Meaning.KeyLaw(N,A,B,H,I,f)) -> Meaning.KeyLaw(N,A,B,K,J,g):
  a => b => bags => key(a,b,bags_backward(N,A,B,H,K,I,J,f,g,isos,a,b,bags))

# [proof->req~predicate-key~1]
def key_backward(-N: Data, -A: Data, -B: N -> Data, -H: N -> Data, -K: N -> Data, -I: N -> Data, -J: N -> Data,
                   +f: Members.Code<N,A,B,H,I>, +g: Members.Code<N,A,B,K,J>, isos: Isos(N,A,B,H,K,I,J,f,g),
                   key: Meaning.KeyLaw(N,A,B,K,J,g)) -> Meaning.KeyLaw(N,A,B,H,I,f):
  a => b => bags => key(a,b,bags_forward(N,A,B,H,K,I,J,f,g,isos,a,b,bags))

# [proof->req~span-representation~1]
def refl(-N: Data, -A: Data, -B: N -> Data, -H: N -> Data, -I: N -> Data, +f: Members.Code<N,A,B,H,I>) -> Isos(N,A,B,H,H,I,I,f,f):
  i => (Iso.refl(A,B(i),H(i),I(i),Members.member(N,A,B,H,I,f,i),Members.key(N,A,B,H,I,f,i)),
        Iso.refl(A,B(i),H(i),I(i),Members.member(N,A,B,H,I,f,i),Members.key(N,A,B,H,I,f,i)))
