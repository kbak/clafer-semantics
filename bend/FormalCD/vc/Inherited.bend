import Base
import ../integer/Integer.bend as Z
import ../../DPGraph/semantic/Function.bend as Fn
import ../../DPGraph/span/Span.bend as Raw
import ../../DPGraph/support/Core.bend as Key
import ../../DPGraph/family/Family.bend as Family

# Figure 21a-b: follow actual inclusion and version links, not reduced pairs.
# The integer descriptor is the ambient decoder after the version target embedding.
# [impl->req~formalcd-vc-semantics~1]
type Code<-A: Data, -C: Data, -B: Data, -H: Data, -V: Data> is Data:
  Code{+inclusion: Raw.Code<A,C,H>, +version: Raw.Code<C,B,V>, +integer: Fn.Code<B,Z.Integer>}

def inclusion(-A: Data, -C: Data, -B: Data, -H: Data, -V: Data, c: Code<A,C,B,H,V>) -> Raw.Code<A,C,H>:
  match c:
    case Code{i,v,d}: i

def version(-A: Data, -C: Data, -B: Data, -H: Data, -V: Data, c: Code<A,C,B,H,V>) -> Raw.Code<C,B,V>:
  match c:
    case Code{i,v,d}: v

def decoder(-A: Data, -C: Data, -B: Data, -H: Data, -V: Data, c: Code<A,C,B,H,V>) -> Fn.Code<B,Z.Integer>:
  match c:
    case Code{i,v,d}: d

def link_value(-A: Data, -C: Data, -B: Data, -H: Data, -V: Data, c: Code<A,C,B,H,V>) -> Fn.Code<V,Z.Integer>:
  match c:
    case Code{i,v,d}: Fn.compose(V,B,Z.Integer,Raw.target(C,B,V,v),d)

def Decoded(-A: Data, -C: Data, -B: Data, -H: Data, -V: Data, c: Code<A,C,B,H,V>, -v: V, -n: Z.Integer) -> Data:
  match c:
    case Code{inc,Raw.Code{vs,Fn.Code{vt}},Fn.Code{d}}: {n == d(vt(v)) : Z.Integer}

def decoded(-A: Data, -C: Data, -B: Data, -H: Data, -V: Data, +c: Code<A,C,B,H,V>, -v: V, -n: Z.Integer,
  at: Fn.At(V,Z.Integer,link_value(A,C,B,H,V,c),v,n)) -> Decoded(A,C,B,H,V,c,v,n):
  match c:
    case Code{inc,Raw.Code{vs,Fn.Code{vt}},Fn.Code{d}}: at

def decoded_at(-A: Data, -C: Data, -B: Data, -H: Data, -V: Data, +c: Code<A,C,B,H,V>, -v: V, -n: Z.Integer,
  at: Decoded(A,C,B,H,V,c,v,n)) -> Fn.At(V,Z.Integer,link_value(A,C,B,H,V,c),v,n):
  match c:
    case Code{inc,Raw.Code{vs,Fn.Code{vt}},Fn.Code{d}}: at

# Source membership and matching certificates add no link identities.
# [impl->req~formalcd-vc-semantics~1]
type Witness<-A: Data, -C: Data, -B: Data, -H: Data, -V: Data,
             -c: Code<A,C,B,H,V>, -a: A, -n: Z.Integer> is Data:
  Witness{+inclusion_link: H, +version_link: V,
    +owned: Family.Member(A,C,H,inclusion(A,C,B,H,V,c),a,inclusion_link),
    +joined: Key.Matching(A,C,B,H,V,inclusion(A,C,B,H,V,c),version(A,C,B,H,V,c),inclusion_link,version_link),
    +decoded: Decoded(A,C,B,H,V,c,version_link,n)}

# A live functional value retains its original navigation witness.
def Unique(-A: Data, -C: Data, -B: Data, -H: Data, -V: Data,
           +c: Code<A,C,B,H,V>, -a: A, -n: Z.Integer) -> Type:
  @+m: Z.Integer -> Witness<A,C,B,H,V,c,a,m> -> {m == n : Z.Integer}

type Value<-A: Data, -C: Data, -B: Data, -H: Data, -V: Data,
           -c: Code<A,C,B,H,V>, -a: A> is Type:
  Value{+integer: Z.Integer, +witness: Witness<A,C,B,H,V,c,a,integer>, unique: Unique(A,C,B,H,V,c,a,integer)}

def Values(-A: Data, -C: Data, -B: Data, -H: Data, -V: Data, +c: Code<A,C,B,H,V>) -> Type:
  @+a: A -> Value<A,C,B,H,V,c,a>

# [proof->req~formalcd-vc-semantics~1]
def cast_source(-A: Data, -C: Data, -B: Data, -H: Data, -V: Data,
                +c: Code<A,C,B,H,V>, -a: A, -b: A, same: {a == b : A}, -n: Z.Integer,
                witness: Witness<A,C,B,H,V,c,a,n>) -> Witness<A,C,B,H,V,c,b,n>:
  %same : Witness<A,C,B,H,V,c,_,n>
  witness

def witness(-A: Data, -C: Data, -B: Data, -H: Data, -V: Data,
  -c: Code<A,C,B,H,V>, -a: A, -n: Z.Integer, +h: H, +v: V,
  +owned: Family.Member(A,C,H,inclusion(A,C,B,H,V,c),a,h),
  +joined: Key.Matching(A,C,B,H,V,inclusion(A,C,B,H,V,c),version(A,C,B,H,V,c),h,v),
  +decoded: Decoded(A,C,B,H,V,c,v,n)) -> Witness<A,C,B,H,V,c,a,n>:
  Witness{h,v,owned,joined,decoded}

def fold(-A: Data, -C: Data, -B: Data, -H: Data, -V: Data, -T: Type,
  +c: Code<A,C,B,H,V>, -a: A, -n: Z.Integer,
  finish: @+h: H -> @+v: V -> Family.Member(A,C,H,inclusion(A,C,B,H,V,c),a,h) -> Key.Matching(A,C,B,H,V,inclusion(A,C,B,H,V,c),version(A,C,B,H,V,c),h,v) -> Decoded(A,C,B,H,V,c,v,n) -> T,
  proof: Witness<A,C,B,H,V,c,a,n>) -> T:
  match proof:
    case Witness{h,v,owned,joined,decoded}: finish(h,v,owned,joined,decoded)
