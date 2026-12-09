import Base
import ../../DPGraph/semantic/Function.bend as Fn
import ../../DPGraph/isomorphism/Iso.bend as Relation

# A fixed total bijective relation on original argument occurrences. Its target
# equation is separate from the two live lookup directions, so one pointwise
# equality proof is sufficient to construct the complete relation witness.
def Out(-L: Data,-K: Data,-code: Relation.Code<L,K>) -> Type:
  @+x: L -> @+y: K -> @+z: K -> Relation.Core(L,K,code,x,y) -> Relation.Core(L,K,code,x,z) -> {y == z : K}

def Into(-L: Data,-K: Data,-code: Relation.Code<L,K>) -> Type:
  @+x: L -> @+y: L -> @+z: K -> Relation.Core(L,K,code,x,z) -> Relation.Core(L,K,code,y,z) -> {x == y : L}

def Preserves(-L: Data,-K: Data,-E: Data,left: Fn.Code<L,E>,right: Fn.Code<K,E>,-code: Relation.Code<L,K>) -> Type:
  match left right:
    case Fn.Code{l} Fn.Code{r}: @+x: L -> @+y: K -> Relation.Core(L,K,code,x,y) -> {r(y) == l(x) : E}

# SoSyM Figure 23: a bag is a bijection of occurrences preserving mapped arrows,
# not equality at each index and not equality of the set of target arrows.
# [impl->req~clafer-mcs-formulas~1]
type Bijection<-L: Data,-K: Data,-E: Data,-left: Fn.Code<L,E>,-right: Fn.Code<K,E>> is Type:
  Bijection{+code: Relation.Code<L,K>,
    forth: @+x: L -> &y: K -> Relation.Core(L,K,code,x,y),
    back: @+y: K -> &x: L -> Relation.Core(L,K,code,x,y),
    out: Out(L,K,code),into: Into(L,K,code),preserves: Preserves(L,K,E,left,right,code)}

def identity(-L: Data) -> Relation.Code<L,L>:
  Relation.Code{x => y => {x == y : L}}

def identity_out(-L: Data,-x: L,-y: L,-z: L,first: Relation.Core(L,L,identity(L),x,y),second: Relation.Core(L,L,identity(L),x,z)) -> {y == z : L}:
  match first second:
    case Relation.Witness{xy} Relation.Witness{xz}: Equal.trans(L,y,x,z,Equal.sym(L,x,y,xy),xz)

def identity_into(-L: Data,-x: L,-y: L,-z: L,first: Relation.Core(L,L,identity(L),x,z),second: Relation.Core(L,L,identity(L),y,z)) -> {x == y : L}:
  match first second:
    case Relation.Witness{xz} Relation.Witness{yz}: Equal.trans(L,x,z,y,xz,Equal.sym(L,y,z,yz))

def PreservesAt(-L: Data,-K: Data,-E: Data,left: Fn.Code<L,E>,right: Fn.Code<K,E>,-x: L,-y: K) -> Data:
  match left right:
    case Fn.Code{l} Fn.Code{r}: {r(y) == l(x) : E}

def identity_preserves(-L: Data,-E: Data,+left: Fn.Code<L,E>,+right: Fn.Code<L,E>,same: Fn.Same(L,E,left,right),+x: L,+y: L,core: Relation.Core(L,L,identity(L),x,y)) ->
    PreservesAt(L,L,E,left,right,x,y):
  match left right:
    case Fn.Code{l} Fn.Code{r}:
      match core:
        case Relation.Witness{xy}: Equal.trans(E,r(y),r(x),l(x),Equal.cong(L,E,r,y,x,Equal.sym(L,x,y,xy)),Equal.sym(E,l(x),r(x),same(x)))

# The single Same callback is used only by the global target-preservation law.
# [proof->req~clafer-mcs-formulas~1]
def same_targets(-L: Data,-E: Data,+left: Fn.Code<L,E>,+right: Fn.Code<L,E>,same: Fn.Same(L,E,left,right)) -> Bijection<L,L,E,left,right>:
  match left right:
    case Fn.Code{l} Fn.Code{r}:
      Bijection{identity(L),x => (x,Relation.Witness{{==}}),x => (x,Relation.Witness{{==}}),
        x => y => z => first => second => identity_out(L,x,y,z,first,second),
        x => y => z => first => second => identity_into(L,x,y,z,first,second),
        x => y => core => identity_preserves(L,E,Fn.Code{l},Fn.Code{r},same,x,y,core)}

# [proof->req~clafer-mcs-formulas~1]
def refl(-L: Data,-E: Data,+target: Fn.Code<L,E>) -> Bijection<L,L,E,target,target>:
  same_targets(L,E,target,target,Fn.refl(L,E,target))

def flip(-L: Data,-K: Data,+code: Relation.Code<L,K>) -> Relation.Code<K,L>:
  Relation.Code{y => x => Relation.Core(L,K,code,x,y)}

def flip_image(-L: Data,-K: Data,+code: Relation.Code<L,K>,-x: L,image: &y: K -> Relation.Core(L,K,code,x,y)) ->
    &y: K -> Relation.Core(K,L,flip(L,K,code),y,x):
  match image:
    case (y,core): (y,Relation.Witness{core})

def unflip(-L: Data,-K: Data,-code: Relation.Code<L,K>,-x: L,-y: K,core: Relation.Core(K,L,flip(L,K,code),y,x)) -> Relation.Core(L,K,code,x,y):
  match core:
    case Relation.Witness{original}: original

def reverse_preserves(-L: Data,-K: Data,-E: Data,+left: Fn.Code<L,E>,+right: Fn.Code<K,E>,+code: Relation.Code<L,K>,preserves: Preserves(L,K,E,left,right,code),+x: L,+y: K,core: Relation.Core(K,L,flip(L,K,code),y,x)) -> PreservesAt(K,L,E,right,left,y,x):
  match left right:
    case Fn.Code{l} Fn.Code{r}: Equal.sym(E,r(y),l(x),preserves(x,y,unflip(L,K,code,x,y,core)))

def flip_preimage(-L: Data,-K: Data,+code: Relation.Code<L,K>,-y: K,image: &x: L -> Relation.Core(L,K,code,x,y)) ->
    &x: L -> Relation.Core(K,L,flip(L,K,code),y,x):
  match image:
    case (x,core): (x,Relation.Witness{core})

# [proof->req~clafer-mcs-formulas~1]
def symm(-L: Data,-K: Data,-E: Data,+left: Fn.Code<L,E>,+right: Fn.Code<K,E>,same: Bijection<L,K,E,left,right>) -> Bijection<K,L,E,right,left>:
  match left right:
    case Fn.Code{l} Fn.Code{r}:
      match same:
        case Bijection{code,forth,back,out,into,preserves}:
          Bijection{flip(L,K,code),
            y => flip_preimage(L,K,code,y,back(y)),
            x => flip_image(L,K,code,x,forth(x)),
            y => x => z => first => second => into(x,z,y,unflip(L,K,code,x,y,first),unflip(L,K,code,z,y,second)),
            x => y => z => first => second => out(z,x,y,unflip(L,K,code,z,x,first),unflip(L,K,code,z,y,second)),
            y => x => core => reverse_preserves(L,K,E,Fn.Code{l},Fn.Code{r},code,preserves,x,y,core)}
