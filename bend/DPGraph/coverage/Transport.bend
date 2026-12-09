import Base
import ../semantic/Function.bend as Fn
import ../span/Span.bend as Raw
import ../admitted/Span.bend as Ends
import ../isomorphism/Iso.bend as Iso
import ./Family.bend as Family
import ./Meaning.bend as Meaning

# One request supplies both independent member isomorphisms. The descriptions
# remain fixed across requests; no affine isomorphism value is duplicated.
# [impl->req~span-representation~1]
def MemberIso(-N: Data, -B: Data, -A: N -> Data, -H: N -> Data, -K: N -> Data, -I: N -> Data, -J: N -> Data,
                +f: Family.Code<N,B,A,H,I>, +g: Family.Code<N,B,A,K,J>, -i: N) -> Type:
  Iso.Iso<A(i),B,H(i),K(i),I(i),J(i),Family.member(N,B,A,H,I,f,i),Family.member(N,B,A,K,J,g,i),Family.key(N,B,A,H,I,f,i),Family.key(N,B,A,K,J,g,i)>

def Isos(-N: Data, -B: Data, -A: N -> Data, -H: N -> Data, -K: N -> Data, -I: N -> Data, -J: N -> Data,
           +f: Family.Code<N,B,A,H,I>, +g: Family.Code<N,B,A,K,J>) -> Type:
  @+i: N -> @+j: N -> (MemberIso(N,B,A,H,K,I,J,f,g,i) & MemberIso(N,B,A,H,K,I,J,f,g,j))

def flip_pair(-N: Data, -B: Data, -A: N -> Data, -H: N -> Data, -K: N -> Data, -I: N -> Data, -J: N -> Data,
                +f: Family.Code<N,B,A,H,I>, +g: Family.Code<N,B,A,K,J>, -i: N, -j: N,
                result: MemberIso(N,B,A,H,K,I,J,f,g,i) & MemberIso(N,B,A,H,K,I,J,f,g,j)) ->
    (MemberIso(N,B,A,K,H,J,I,g,f,i) & MemberIso(N,B,A,K,H,J,I,g,f,j)):
  match result:
    case (e,h):
      (Iso.symm(A(i),B,H(i),K(i),I(i),J(i),Family.member(N,B,A,H,I,f,i),Family.member(N,B,A,K,J,g,i),Family.key(N,B,A,H,I,f,i),Family.key(N,B,A,K,J,g,i),e),
       Iso.symm(A(j),B,H(j),K(j),I(j),J(j),Family.member(N,B,A,H,I,f,j),Family.member(N,B,A,K,J,g,j),Family.key(N,B,A,H,I,f,j),Family.key(N,B,A,K,J,g,j),h))

def flip(-N: Data, -B: Data, -A: N -> Data, -H: N -> Data, -K: N -> Data, -I: N -> Data, -J: N -> Data,
           +f: Family.Code<N,B,A,H,I>, +g: Family.Code<N,B,A,K,J>, isos: Isos(N,B,A,H,K,I,J,f,g)) -> Isos(N,B,A,K,H,J,I,g,f):
  i => j => flip_pair(N,B,A,H,K,I,J,f,g,i,j,isos(i,j))

def TargetImage(-N: Data, -B: Data, -A: N -> Data, -H: N -> Data, -K: N -> Data, -I: N -> Data, -J: N -> Data,
            +f: Family.Code<N,B,A,H,I>, +g: Family.Code<N,B,A,K,J>, -i: N, -h: H(i)) -> Type:
  &k: K(i) -> Family.Between(N,B,A,H,K,I,J,f,g,i,i,h,k)

def TargetPreimage(-N: Data, -B: Data, -A: N -> Data, -H: N -> Data, -K: N -> Data, -I: N -> Data, -J: N -> Data,
               +f: Family.Code<N,B,A,H,I>, +g: Family.Code<N,B,A,K,J>, -i: N, -k: K(i)) -> Type:
  &h: H(i) -> Family.Between(N,B,A,H,K,I,J,f,g,i,i,h,k)

def image_finish(-N: Data, -B: Data, -A: N -> Data, -H: N -> Data, -K: N -> Data, -I: N -> Data, -J: N -> Data,
                   +f: Family.Code<N,B,A,H,I>, +g: Family.Code<N,B,A,K,J>, -i: N, -h: H(i), -relation: Iso.Code<H(i),K(i)>,
                   result: Iso.ForwardAt(A(i),B,H(i),K(i),Family.member(N,B,A,H,I,f,i),Family.member(N,B,A,K,J,g,i),relation,h)) -> TargetImage(N,B,A,H,K,I,J,f,g,i,h):
  match f g:
    case Family.Code{fs,ft,fk} Family.Code{gs,gt,gk}:
      match result:
        case (k,Iso.Rel{core,Ends.Ends{es,et}}):
          (k,et)

def preimage_finish(-N: Data, -B: Data, -A: N -> Data, -H: N -> Data, -K: N -> Data, -I: N -> Data, -J: N -> Data,
                      +f: Family.Code<N,B,A,H,I>, +g: Family.Code<N,B,A,K,J>, -i: N, -k: K(i), -relation: Iso.Code<H(i),K(i)>,
                      result: Iso.BackwardAt(A(i),B,H(i),K(i),Family.member(N,B,A,H,I,f,i),Family.member(N,B,A,K,J,g,i),relation,k)) -> TargetPreimage(N,B,A,H,K,I,J,f,g,i,k):
  match f g:
    case Family.Code{fs,ft,fk} Family.Code{gs,gt,gk}:
      match result:
        case (h,Iso.Rel{core,Ends.Ends{es,et}}):
          (h,et)

# These actions return actual chosen supports and their target equations.
# [proof->req~span-representation~1]
def image(-N: Data, -B: Data, -A: N -> Data, -H: N -> Data, -K: N -> Data, -I: N -> Data, -J: N -> Data,
            +f: Family.Code<N,B,A,H,I>, +g: Family.Code<N,B,A,K,J>, -i: N, +h: H(i), e: MemberIso(N,B,A,H,K,I,J,f,g,i)) -> TargetImage(N,B,A,H,K,I,J,f,g,i,h):
  match e:
    case Iso.Iso{relation,forth,back,out,into}:
      image_finish(N,B,A,H,K,I,J,f,g,i,h,relation,Iso.lift_forward(A(i),B,H(i),K(i),Family.member(N,B,A,H,I,f,i),Family.member(N,B,A,K,J,g,i),relation,forth,h))

# [proof->req~span-representation~1]
def preimage(-N: Data, -B: Data, -A: N -> Data, -H: N -> Data, -K: N -> Data, -I: N -> Data, -J: N -> Data,
               +f: Family.Code<N,B,A,H,I>, +g: Family.Code<N,B,A,K,J>, -i: N, +k: K(i), e: MemberIso(N,B,A,H,K,I,J,f,g,i)) -> TargetPreimage(N,B,A,H,K,I,J,f,g,i,k):
  match e:
    case Iso.Iso{relation,forth,back,out,into}:
      preimage_finish(N,B,A,H,K,I,J,f,g,i,k,relation,Iso.lift_backward(A(i),B,H(i),K(i),Family.member(N,B,A,H,I,f,i),Family.member(N,B,A,K,J,g,i),relation,back,k))

def cover_finish(-N: Data, -B: Data, -A: N -> Data, -H: N -> Data, -K: N -> Data, -I: N -> Data, -J: N -> Data,
                   +f: Family.Code<N,B,A,H,I>, +g: Family.Code<N,B,A,K,J>, +i: N, -h: H(i), -b: B,
                   owned: Family.TargetAt(N,B,A,H,I,f,i,h,b), result: TargetImage(N,B,A,H,K,I,J,f,g,i,h)) -> Meaning.At(N,B,A,K,J,g,b):
  match f g:
    case Family.Code{fs,ft,fk} Family.Code{gs,gt,gk}:
      match result:
        case (k,same):
          (i,(k,Equal.trans(B,gt(i,k),ft(i,h),b,Equal.sym(B,ft(i,h),gt(i,k),same),owned)))

def cover_pair(-N: Data, -B: Data, -A: N -> Data, -H: N -> Data, -K: N -> Data, -I: N -> Data, -J: N -> Data,
                 +f: Family.Code<N,B,A,H,I>, +g: Family.Code<N,B,A,K,J>, +i: N, +h: H(i), -b: B,
                 owned: Family.TargetAt(N,B,A,H,I,f,i,h,b), result: MemberIso(N,B,A,H,K,I,J,f,g,i) & MemberIso(N,B,A,H,K,I,J,f,g,i)) -> Meaning.At(N,B,A,K,J,g,b):
  match result:
    case (e,other):
      cover_finish(N,B,A,H,K,I,J,f,g,i,h,b,owned,image(N,B,A,H,K,I,J,f,g,i,h,e))

def cover_selected(-N: Data, -B: Data, -A: N -> Data, -H: N -> Data, -K: N -> Data, -I: N -> Data, -J: N -> Data,
                     +f: Family.Code<N,B,A,H,I>, +g: Family.Code<N,B,A,K,J>, isos: Isos(N,B,A,H,K,I,J,f,g),
                     +i: N, +h: H(i), -b: B, owned: Family.TargetAt(N,B,A,H,I,f,i,h,b)) -> Meaning.At(N,B,A,K,J,g,b):
  cover_pair(N,B,A,H,K,I,J,f,g,i,h,b,owned,isos(i,i))

def cover_step(-N: Data, -B: Data, -A: N -> Data, -H: N -> Data, -K: N -> Data, -I: N -> Data, -J: N -> Data,
                 +f: Family.Code<N,B,A,H,I>, +g: Family.Code<N,B,A,K,J>, isos: Isos(N,B,A,H,K,I,J,f,g),
                 -b: B, result: Meaning.At(N,B,A,H,I,f,b)) -> Meaning.At(N,B,A,K,J,g,b):
  match result:
    case (i,(h,owned)):
      cover_selected(N,B,A,H,K,I,J,f,g,isos,i,h,b,owned)

# [proof->req~predicate-cover~1]
def cover_forward(-N: Data, -B: Data, -A: N -> Data, -H: N -> Data, -K: N -> Data, -I: N -> Data, -J: N -> Data,
                    +f: Family.Code<N,B,A,H,I>, +g: Family.Code<N,B,A,K,J>, isos: Isos(N,B,A,H,K,I,J,f,g),
                    cover: Meaning.Cover(N,B,A,H,I,f)) -> Meaning.Cover(N,B,A,K,J,g):
  b => cover_step(N,B,A,H,K,I,J,f,g,isos,b,cover(b))

# [proof->req~predicate-cover~1]
def cover_backward(-N: Data, -B: Data, -A: N -> Data, -H: N -> Data, -K: N -> Data, -I: N -> Data, -J: N -> Data,
                     +f: Family.Code<N,B,A,H,I>, +g: Family.Code<N,B,A,K,J>, isos: Isos(N,B,A,H,K,I,J,f,g),
                     cover: Meaning.Cover(N,B,A,K,J,g)) -> Meaning.Cover(N,B,A,H,I,f):
  cover_forward(N,B,A,K,H,J,I,g,f,flip(N,B,A,H,K,I,J,f,g,isos),cover)

def pull_targets(-N: Data, -B: Data, -A: N -> Data, -H: N -> Data, -K: N -> Data, -I: N -> Data, -J: N -> Data,
                   +f: Family.Code<N,B,A,H,I>, +g: Family.Code<N,B,A,K,J>, -i: N, -j: N, -x: H(i), -x2: H(j), -y: K(i), -y2: K(j),
                   same: Family.TargetSame(N,B,A,K,J,g,i,j,y,y2),
                   first: Family.Between(N,B,A,H,K,I,J,f,g,i,i,x,y), second: Family.Between(N,B,A,H,K,I,J,f,g,j,j,x2,y2)) -> Family.TargetSame(N,B,A,H,I,f,i,j,x,x2):
  match f g:
    case Family.Code{fs,ft,fk} Family.Code{gs,gt,gk}:
      Equal.trans(B,ft(i,x),gt(i,y),ft(j,x2),first,
        Equal.trans(B,gt(i,y),gt(j,y2),ft(j,x2),same,Equal.sym(B,ft(j,x2),gt(j,y2),second)))

def disjoint_at(-N: Data, -B: Data, -A: N -> Data, -H: N -> Data, -K: N -> Data, -I: N -> Data, -J: N -> Data,
                  +f: Family.Code<N,B,A,H,I>, +g: Family.Code<N,B,A,K,J>, disjoint: Meaning.Disjoint(N,B,A,H,I,f),
                  +i: N, +j: N, +x: H(i), +x2: H(j), -y: K(i), -y2: K(j), same: Family.TargetSame(N,B,A,K,J,g,i,j,y,y2),
                  first: Family.Between(N,B,A,H,K,I,J,f,g,i,i,x,y), second: Family.Between(N,B,A,H,K,I,J,f,g,j,j,x2,y2)) -> {i == j : N}:
  disjoint(i,j,x,x2,pull_targets(N,B,A,H,K,I,J,f,g,i,j,x,x2,y,y2,same,first,second))

def disjoint_finish(-N: Data, -B: Data, -A: N -> Data, -H: N -> Data, -K: N -> Data, -I: N -> Data, -J: N -> Data,
                      +f: Family.Code<N,B,A,H,I>, +g: Family.Code<N,B,A,K,J>, disjoint: Meaning.Disjoint(N,B,A,H,I,f),
                      +i: N, +j: N, -y: K(i), -y2: K(j), same: Family.TargetSame(N,B,A,K,J,g,i,j,y,y2),
                      first: TargetPreimage(N,B,A,H,K,I,J,f,g,i,y), second: TargetPreimage(N,B,A,H,K,I,J,f,g,j,y2)) -> {i == j : N}:
  match first:
    case (x,owned):
      match second:
        case (x2,owned2):
          disjoint_at(N,B,A,H,K,I,J,f,g,disjoint,i,j,x,x2,y,y2,same,owned,owned2)

def disjoint_pair(-N: Data, -B: Data, -A: N -> Data, -H: N -> Data, -K: N -> Data, -I: N -> Data, -J: N -> Data,
                    +f: Family.Code<N,B,A,H,I>, +g: Family.Code<N,B,A,K,J>, disjoint: Meaning.Disjoint(N,B,A,H,I,f),
                    +i: N, +j: N, +y: K(i), +y2: K(j), same: Family.TargetSame(N,B,A,K,J,g,i,j,y,y2),
                    result: MemberIso(N,B,A,H,K,I,J,f,g,i) & MemberIso(N,B,A,H,K,I,J,f,g,j)) -> {i == j : N}:
  match result:
    case (e,h):
      disjoint_finish(N,B,A,H,K,I,J,f,g,disjoint,i,j,y,y2,same,
        preimage(N,B,A,H,K,I,J,f,g,i,y,e),preimage(N,B,A,H,K,I,J,f,g,j,y2,h))

# [proof->req~predicate-disjointness~1]
def disjoint_forward(-N: Data, -B: Data, -A: N -> Data, -H: N -> Data, -K: N -> Data, -I: N -> Data, -J: N -> Data,
                       +f: Family.Code<N,B,A,H,I>, +g: Family.Code<N,B,A,K,J>, isos: Isos(N,B,A,H,K,I,J,f,g),
                       disjoint: Meaning.Disjoint(N,B,A,H,I,f)) -> Meaning.Disjoint(N,B,A,K,J,g):
  i => j => y => y2 => same => disjoint_pair(N,B,A,H,K,I,J,f,g,disjoint,i,j,y,y2,same,isos(i,j))

# [proof->req~predicate-disjointness~1]
def disjoint_backward(-N: Data, -B: Data, -A: N -> Data, -H: N -> Data, -K: N -> Data, -I: N -> Data, -J: N -> Data,
                        +f: Family.Code<N,B,A,H,I>, +g: Family.Code<N,B,A,K,J>, isos: Isos(N,B,A,H,K,I,J,f,g),
                        disjoint: Meaning.Disjoint(N,B,A,K,J,g)) -> Meaning.Disjoint(N,B,A,H,I,f):
  disjoint_forward(N,B,A,K,H,J,I,g,f,flip(N,B,A,H,K,I,J,f,g,isos),disjoint)

# A diagonal request supplies any individual member isomorphism.
def member_pair(-N: Data, -B: Data, -A: N -> Data, -H: N -> Data, -K: N -> Data, -I: N -> Data, -J: N -> Data,
                  -f: Family.Code<N,B,A,H,I>, -g: Family.Code<N,B,A,K,J>, -i: N,
                  result: MemberIso(N,B,A,H,K,I,J,f,g,i) & MemberIso(N,B,A,H,K,I,J,f,g,i)) -> MemberIso(N,B,A,H,K,I,J,f,g,i):
  match result:
    case (e,other):
      e

# [proof->req~span-representation~1]
def member(-N: Data, -B: Data, -A: N -> Data, -H: N -> Data, -K: N -> Data, -I: N -> Data, -J: N -> Data,
             +f: Family.Code<N,B,A,H,I>, +g: Family.Code<N,B,A,K,J>, isos: Isos(N,B,A,H,K,I,J,f,g), +i: N) -> MemberIso(N,B,A,H,K,I,J,f,g,i):
  member_pair(N,B,A,H,K,I,J,f,g,i,isos(i,i))

# [proof->req~span-representation~1]
def refl(-N: Data, -B: Data, -A: N -> Data, -H: N -> Data, -I: N -> Data,
           +f: Family.Code<N,B,A,H,I>) -> Isos(N,B,A,H,H,I,I,f,f):
  i => j => (Iso.refl(A(i),B,H(i),I(i),Family.member(N,B,A,H,I,f,i),Family.key(N,B,A,H,I,f,i)),
             Iso.refl(A(j),B,H(j),I(j),Family.member(N,B,A,H,I,f,j),Family.key(N,B,A,H,I,f,j)))
