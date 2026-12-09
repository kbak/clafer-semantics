import Base
import ../semantic/Function.bend as Fn
import ../span/Span.bend as Raw
import ../admitted/Span.bend as Ends
import ../family/Family.bend as Family
import ../support/Core.bend as Key
import ../predicates/Unary.bend as Unary
import ../isomorphism/Iso.bend as Iso
import ./Ambient.bend as Ambient

# SoSyM A.1/Table 2: literal inclusion fixes the underlying ambient object.
def LiteralAt(-U: Data, -A: Data, -B: Data, -H: Data,
                q: Raw.Code<A,B,H>, fa: Fn.Code<A,U>, fb: Fn.Code<B,U>, -h: H) -> Data:
  match q fa fb:
    case Raw.Code{Fn.Code{s},Fn.Code{t}} Fn.Code{av} Fn.Code{bv}:
      {bv(t(h)) == av(s(h)) : U}

def Literal(-U: Data, -A: Data, -B: Data, -H: Data,
              +q: Raw.Code<A,B,H>, +fa: Fn.Code<A,U>, +fb: Fn.Code<B,U>) -> Type:
  @+h: H -> LiteralAt(U,A,B,H,q,fa,fb,h)

# Both competing supports are queried together; identity compares original keys.
def UniqueAt(-A: Data, -B: Data, -H: Data, -I: Data, +q: Raw.Code<A,B,H>, +key: Fn.Code<H,I>, -a: A) -> Type:
  @+x: H -> @+y: H -> Family.Member(A,B,H,q,a,x) -> Family.Member(A,B,H,q,a,y) -> Key.Same(H,I,key,x,y)

# [impl->req~predicate-unary-maps~1]
type At<-U: Data, -A: Data, -B: Data, -H: Data, -I: Data,
        -q: Raw.Code<A,B,H>, -key: Fn.Code<H,I>, -fa: Fn.Code<A,U>, -fb: Fn.Code<B,U>, -a: A> is Type:
  At{+link: H, +target: B, +source: Family.Member(A,B,H,q,a,link),
     +target_eq: Ends.EqAt(H,B,B,Raw.target(A,B,H,q),Fn.identity(B),link,target),
     +literal: Ambient.Equal(B,A,U,fb,fa,target,a), unique: UniqueAt(A,B,H,I,q,key,a)}

# On valid presentations and ambient embeddings this is exactly literal inclusion.
# [impl->req~predicate-unary-maps~1]
def Inclusion(-U: Data, -A: Data, -B: Data, -H: Data, -I: Data,
                +q: Raw.Code<A,B,H>, +key: Fn.Code<H,I>, +fa: Fn.Code<A,U>, +fb: Fn.Code<B,U>) -> Type:
  @+a: A -> At<U,A,B,H,I,q,key,fa,fb,a>

def Standard(-U: Data, -A: Data, -B: Data, -H: Data, -I: Data,
               +q: Raw.Code<A,B,H>, +key: Fn.Code<H,I>, +fa: Fn.Code<A,U>, +fb: Fn.Code<B,U>) -> Type:
  Unary.Total(A,B,H,q) & (Unary.SingleValued(A,B,H,I,q,key) & Literal(U,A,B,H,q,fa,fb))

def unique_of_single(-A: Data, -B: Data, -H: Data, -I: Data,
                      +q: Raw.Code<A,B,H>, +key: Fn.Code<H,I>, single: Unary.SingleValued(A,B,H,I,q,key), -a: A) -> UniqueAt(A,B,H,I,q,key,a):
  match q:
    case Raw.Code{Fn.Code{s},t}:
      x => y => sx => sy => single(x,y,Equal.trans(A,s(x),a,s(y),sx,Equal.sym(A,s(y),a,sy)))

def from_target_at(-U: Data, -A: Data, -B: Data, -H: Data, -I: Data,
                    +q: Raw.Code<A,B,H>, +key: Fn.Code<H,I>, +fa: Fn.Code<A,U>, +fb: Fn.Code<B,U>,
                    -a: A, +h: H, +b: B, +owned: Family.Member(A,B,H,q,a,h),
                    unique: UniqueAt(A,B,H,I,q,key,a), literal: LiteralAt(U,A,B,H,q,fa,fb,h),
                    +target: Ends.EqAt(B,H,B,Fn.identity(B),Raw.target(A,B,H,q),b,h)) -> At<U,A,B,H,I,q,key,fa,fb,a>:
  match q fa fb:
    case Raw.Code{Fn.Code{s},Fn.Code{t}} Fn.Code{av} Fn.Code{bv}:
      At{h,b,owned,Equal.sym(B,b,t(h),target),
        Equal.trans(U,bv(b),bv(t(h)),av(a),Equal.cong(B,U,bv,b,t(h),target),
          Equal.trans(U,bv(t(h)),av(s(h)),av(a),literal,Equal.cong(A,U,av,s(h),a,owned))),unique}

def from_target(-U: Data, -A: Data, -B: Data, -H: Data, -I: Data,
                 +q: Raw.Code<A,B,H>, +key: Fn.Code<H,I>, +fa: Fn.Code<A,U>, +fb: Fn.Code<B,U>,
                 -a: A, +h: H, owned: Family.Member(A,B,H,q,a,h), unique: UniqueAt(A,B,H,I,q,key,a),
                 literal: LiteralAt(U,A,B,H,q,fa,fb,h), result: Fn.RealizationAt(H,B,Raw.target(A,B,H,q),h)) -> At<U,A,B,H,I,q,key,fa,fb,a>:
  match q:
    case Raw.Code{s,Fn.Code{t}}:
      match result:
        case (b,target):
          from_target_at(U,A,B,H,I,q,key,fa,fb,a,h,b,owned,unique,literal,target)

def from_link(-U: Data, -A: Data, -B: Data, -H: Data, -I: Data,
               +q: Raw.Code<A,B,H>, +key: Fn.Code<H,I>, +fa: Fn.Code<A,U>, +fb: Fn.Code<B,U>,
               target: Fn.Realizes(H,B,Raw.target(A,B,H,q)), single: Unary.SingleValued(A,B,H,I,q,key), literal: Literal(U,A,B,H,q,fa,fb),
               -a: A, +h: H, owned: Family.Member(A,B,H,q,a,h)) -> At<U,A,B,H,I,q,key,fa,fb,a>:
  from_target(U,A,B,H,I,q,key,fa,fb,a,h,owned,unique_of_single(A,B,H,I,q,key,single,a),literal(h),target(h))

def from_total(-U: Data, -A: Data, -B: Data, -H: Data, -I: Data,
                +q: Raw.Code<A,B,H>, +key: Fn.Code<H,I>, +fa: Fn.Code<A,U>, +fb: Fn.Code<B,U>,
                target: Fn.Realizes(H,B,Raw.target(A,B,H,q)), single: Unary.SingleValued(A,B,H,I,q,key), literal: Literal(U,A,B,H,q,fa,fb),
                -a: A, result: &h: H -> Family.Member(A,B,H,q,a,h)) -> At<U,A,B,H,I,q,key,fa,fb,a>:
  match result:
    case (h,owned):
      from_link(U,A,B,H,I,q,key,fa,fb,target,single,literal,a,h,owned)

# [proof->req~predicate-unary-maps~1]
def from_standard(-U: Data, -A: Data, -B: Data, -H: Data, -I: Data,
                   +q: Raw.Code<A,B,H>, +key: Fn.Code<H,I>, +fa: Fn.Code<A,U>, +fb: Fn.Code<B,U>,
                   target: Fn.Realizes(H,B,Raw.target(A,B,H,q)), standard: Standard(U,A,B,H,I,q,key,fa,fb)) -> Inclusion(U,A,B,H,I,q,key,fa,fb):
  match standard:
    case (total,(single,literal)):
      a => from_total(U,A,B,H,I,q,key,fa,fb,target,single,literal,a,total(a))

def at_total(-U: Data, -A: Data, -B: Data, -H: Data, -I: Data,
             -q: Raw.Code<A,B,H>, -key: Fn.Code<H,I>, -fa: Fn.Code<A,U>, -fb: Fn.Code<B,U>, -a: A,
             at: At<U,A,B,H,I,q,key,fa,fb,a>) -> (&h: H -> Family.Member(A,B,H,q,a,h)):
  match at:
    case At{h,b,source,target,literal,unique}:
      (h,source)

# Projections consume their own inclusion evidence; no affine proof is duplicated.
# [proof->req~predicate-unary-maps~1]
def to_total(-U: Data, -A: Data, -B: Data, -H: Data, -I: Data,
              +q: Raw.Code<A,B,H>, +key: Fn.Code<H,I>, +fa: Fn.Code<A,U>, +fb: Fn.Code<B,U>, inclusion: Inclusion(U,A,B,H,I,q,key,fa,fb)) -> Unary.Total(A,B,H,q):
  a => at_total(U,A,B,H,I,q,key,fa,fb,a,inclusion(a))

def single_finish(-U: Data, -A: Data, -B: Data, -H: Data, -I: Data,
                   +q: Raw.Code<A,B,H>, +key: Fn.Code<H,I>, +fa: Fn.Code<A,U>, +fb: Fn.Code<B,U>, -a: A, +x: H, +y: H,
                   sx: Family.Member(A,B,H,q,a,x), sy: Family.Member(A,B,H,q,a,y), at: At<U,A,B,H,I,q,key,fa,fb,a>) -> Key.Same(H,I,key,x,y):
  match at:
    case At{h,b,source,target,literal,unique}:
      unique(x,y,sx,sy)

def single_image(-U: Data, -A: Data, -B: Data, -H: Data, -I: Data,
                  +q: Raw.Code<A,B,H>, +key: Fn.Code<H,I>, +fa: Fn.Code<A,U>, +fb: Fn.Code<B,U>, inclusion: Inclusion(U,A,B,H,I,q,key,fa,fb),
                  +x: H, +y: H, eq: Ends.EqAt(H,H,A,Raw.source(A,B,H,q),Raw.source(A,B,H,q),x,y),
                  image: Fn.RealizationAt(H,A,Raw.source(A,B,H,q),x)) -> Key.Same(H,I,key,x,y):
  match q:
    case Raw.Code{Fn.Code{s},t}:
      match image:
        case (a,realized):
          +owned: {s(x) == a : A} = Equal.sym(A,a,s(x),realized)
          single_finish(U,A,B,H,I,q,key,fa,fb,a,x,y,owned,Equal.trans(A,s(y),s(x),a,Equal.sym(A,s(x),s(y),eq),owned),inclusion(a))

# [proof->req~predicate-unary-maps~1]
def to_single(-U: Data, -A: Data, -B: Data, -H: Data, -I: Data,
               +q: Raw.Code<A,B,H>, +key: Fn.Code<H,I>, +fa: Fn.Code<A,U>, +fb: Fn.Code<B,U>,
               source: Fn.Realizes(H,A,Raw.source(A,B,H,q)), inclusion: Inclusion(U,A,B,H,I,q,key,fa,fb)) -> Unary.SingleValued(A,B,H,I,q,key):
  x => y => eq => single_image(U,A,B,H,I,q,key,fa,fb,inclusion,x,y,eq,source(x))

# [proof->req~predicate-unary-maps~1]
def to_set(-U: Data, -A: Data, -B: Data, -H: Data, -I: Data,
            +q: Raw.Code<A,B,H>, +key: Fn.Code<H,I>, +fa: Fn.Code<A,U>, +fb: Fn.Code<B,U>,
            source: Fn.Realizes(H,A,Raw.source(A,B,H,q)), inclusion: Inclusion(U,A,B,H,I,q,key,fa,fb)) -> Unary.SetValued(A,B,H,I,q,key):
  Unary.single_to_set(A,B,H,I,q,key,to_single(U,A,B,H,I,q,key,fa,fb,source,inclusion))

def literal_ends(-U: Data, -A: Data, -B: Data, -H: Data,
                  +q: Raw.Code<A,B,H>, +fa: Fn.Code<A,U>, +fb: Fn.Code<B,U>, -a: A, -x: H, -h: H, -b: B,
                  owned: Family.Member(A,B,H,q,a,x), target: Ends.EqAt(H,B,B,Raw.target(A,B,H,q),Fn.identity(B),h,b),
                  literal: Ambient.Equal(B,A,U,fb,fa,b,a), ends: Ends.Ends<A,B,H,H,q,q,x,h>) -> LiteralAt(U,A,B,H,q,fa,fb,x):
  match q fa fb:
    case Raw.Code{Fn.Code{s},Fn.Code{t}} Fn.Code{av} Fn.Code{bv}:
      match ends:
        case Ends.Ends{es,et}:
          Equal.trans(U,bv(t(x)),bv(t(h)),av(s(x)),Equal.cong(B,U,bv,t(x),t(h),et),
            Equal.trans(U,bv(t(h)),bv(b),av(s(x)),Equal.cong(B,U,bv,t(h),b,target),
              Equal.trans(U,bv(b),av(a),av(s(x)),literal,Equal.cong(A,U,av,a,s(x),Equal.sym(A,s(x),a,owned)))))

def literal_at(-U: Data, -A: Data, -B: Data, -H: Data, -I: Data,
                +q: Raw.Code<A,B,H>, +key: Fn.Code<H,I>, +fa: Fn.Code<A,U>, +fb: Fn.Code<B,U>,
                respect: Key.Respect(A,B,H,I,q,key), -a: A, +x: H, +owned: Family.Member(A,B,H,q,a,x),
                at: At<U,A,B,H,I,q,key,fa,fb,a>) -> LiteralAt(U,A,B,H,q,fa,fb,x):
  match at:
    case At{h,b,source,target,literal,unique}:
      literal_ends(U,A,B,H,q,fa,fb,a,x,h,b,owned,target,literal,respect(x,h,unique(x,h,owned,source)))

def literal_image(-U: Data, -A: Data, -B: Data, -H: Data, -I: Data,
                   +q: Raw.Code<A,B,H>, +key: Fn.Code<H,I>, +fa: Fn.Code<A,U>, +fb: Fn.Code<B,U>,
                   respect: Key.Respect(A,B,H,I,q,key), inclusion: Inclusion(U,A,B,H,I,q,key,fa,fb), +x: H,
                   image: Fn.RealizationAt(H,A,Raw.source(A,B,H,q),x)) -> LiteralAt(U,A,B,H,q,fa,fb,x):
  match q:
    case Raw.Code{Fn.Code{s},t}:
      match image:
        case (a,realized):
          literal_at(U,A,B,H,I,q,key,fa,fb,respect,a,x,Equal.sym(A,a,s(x),realized),inclusion(a))

# Endpoint respect ensures the chosen link's literal equality holds for every support.
# [proof->req~predicate-unary-maps~1]
def to_literal(-U: Data, -A: Data, -B: Data, -H: Data, -I: Data,
                +q: Raw.Code<A,B,H>, +key: Fn.Code<H,I>, +fa: Fn.Code<A,U>, +fb: Fn.Code<B,U>,
                source: Fn.Realizes(H,A,Raw.source(A,B,H,q)), respect: Key.Respect(A,B,H,I,q,key),
                inclusion: Inclusion(U,A,B,H,I,q,key,fa,fb)) -> Literal(U,A,B,H,q,fa,fb):
  x => literal_image(U,A,B,H,I,q,key,fa,fb,respect,inclusion,x,source(x))

# Image containment is witnessed by an actual element of the target carrier.
def Subset(-U: Data, -A: Data, -B: Data, +fa: Fn.Code<A,U>, +fb: Fn.Code<B,U>) -> Type:
  @+a: A -> (&b: B -> Ambient.Equal(B,A,U,fb,fa,b,a))

def subset_at(-U: Data, -A: Data, -B: Data, -H: Data, -I: Data,
               -q: Raw.Code<A,B,H>, -key: Fn.Code<H,I>, +fa: Fn.Code<A,U>, +fb: Fn.Code<B,U>, -a: A,
               at: At<U,A,B,H,I,q,key,fa,fb,a>) -> (&b: B -> Ambient.Equal(B,A,U,fb,fa,b,a)):
  match at:
    case At{h,b,source,target,literal,unique}:
      (b,literal)

# [proof->req~predicate-unary-maps~1]
def subset(-U: Data, -A: Data, -B: Data, -H: Data, -I: Data,
            +q: Raw.Code<A,B,H>, +key: Fn.Code<H,I>, +fa: Fn.Code<A,U>, +fb: Fn.Code<B,U>,
            inclusion: Inclusion(U,A,B,H,I,q,key,fa,fb)) -> Subset(U,A,B,fa,fb):
  a => subset_at(U,A,B,H,I,q,key,fa,fb,a,inclusion(a))

# The unique semantic link at a targets the very same ambient object.
type IdentityAt<-U: Data, -A: Data, -B: Data, -H: Data, -I: Data,
                -q: Raw.Code<A,B,H>, -key: Fn.Code<H,I>, -fa: Fn.Code<A,U>, -fb: Fn.Code<B,U>, -a: A> is Type:
  IdentityAt{+link: H, +target: B, +source: Family.Member(A,B,H,q,a,link),
             +target_eq: Ends.EqAt(H,B,B,Raw.target(A,B,H,q),Fn.identity(B),link,target),
             +literal: Ambient.Equal(B,A,U,fb,fa,target,a),
             unique: @+other: H -> Family.Member(A,B,H,q,a,other) -> Key.Same(H,I,key,other,link)}

def identity_at(-U: Data, -A: Data, -B: Data, -H: Data, -I: Data,
                 +q: Raw.Code<A,B,H>, +key: Fn.Code<H,I>, +fa: Fn.Code<A,U>, +fb: Fn.Code<B,U>, -a: A,
                 at: At<U,A,B,H,I,q,key,fa,fb,a>) -> IdentityAt<U,A,B,H,I,q,key,fa,fb,a>:
  match at:
    case At{h,b,source,target,literal,unique}:
      IdentityAt{h,b,source,target,literal,other => owned => unique(other,h,owned,source)}

# [proof->req~predicate-unary-maps~1]
def identity(-U: Data, -A: Data, -B: Data, -H: Data, -I: Data,
              +q: Raw.Code<A,B,H>, +key: Fn.Code<H,I>, +fa: Fn.Code<A,U>, +fb: Fn.Code<B,U>,
              inclusion: Inclusion(U,A,B,H,I,q,key,fa,fb), +a: A) -> IdentityAt<U,A,B,H,I,q,key,fa,fb,a>:
  identity_at(U,A,B,H,I,q,key,fa,fb,a,inclusion(a))

def source_owned(-A: Data, -B: Data, -H: Data, -K: Data, +q: Raw.Code<A,B,H>, +r: Raw.Code<A,B,K>,
                  -a: A, -x: H, -y: K, owned: Family.Member(A,B,K,r,a,y), ends: Ends.Ends<A,B,H,K,q,r,x,y>) -> Family.Member(A,B,H,q,a,x):
  match q r:
    case Raw.Code{Fn.Code{qs},qt} Raw.Code{Fn.Code{rs},rt}:
      match ends:
        case Ends.Ends{es,et}:
          Equal.trans(A,qs(x),rs(y),a,es,owned)

def transport_unique_at(-A: Data, -B: Data, -H: Data, -K: Data, -I: Data, -J: Data,
                         +q: Raw.Code<A,B,H>, +r: Raw.Code<A,B,K>, +fi: Fn.Code<H,I>, +gi: Fn.Code<K,J>, +relation: Iso.Code<H,K>,
                         out: Iso.Out(A,B,H,K,I,J,q,r,fi,gi,relation), -a: A, unique: UniqueAt(A,B,H,I,q,fi,a),
                         +x: H, +x2: H, +y: K, +y2: K, owned: Family.Member(A,B,K,r,a,y), owned2: Family.Member(A,B,K,r,a,y2),
                         +first: Iso.Rel<A,B,H,K,q,r,relation,x,y>, +second: Iso.Rel<A,B,H,K,q,r,relation,x2,y2>) -> Key.Same(K,J,gi,y,y2):
  out(x,x2,y,y2,unique(x,x2,
    source_owned(A,B,H,K,q,r,a,x,y,owned,Iso.endpoints(A,B,H,K,q,r,relation,x,y,first)),
    source_owned(A,B,H,K,q,r,a,x2,y2,owned2,Iso.endpoints(A,B,H,K,q,r,relation,x2,y2,second))),first,second)

def transport_unique_step(-A: Data, -B: Data, -H: Data, -K: Data, -I: Data, -J: Data,
                           +q: Raw.Code<A,B,H>, +r: Raw.Code<A,B,K>, +fi: Fn.Code<H,I>, +gi: Fn.Code<K,J>, +relation: Iso.Code<H,K>,
                           out: Iso.Out(A,B,H,K,I,J,q,r,fi,gi,relation), -a: A, unique: UniqueAt(A,B,H,I,q,fi,a),
                           +y: K, +y2: K, owned: Family.Member(A,B,K,r,a,y), owned2: Family.Member(A,B,K,r,a,y2),
                           result: Iso.BackAt(A,B,H,K,q,r,relation,y,y2)) -> Key.Same(K,J,gi,y,y2):
  match result:
    case (x,(x2,(first,second))):
      transport_unique_at(A,B,H,K,I,J,q,r,fi,gi,relation,out,a,unique,x,x2,y,y2,owned,owned2,first,second)

def transport_unique(-A: Data, -B: Data, -H: Data, -K: Data, -I: Data, -J: Data,
                      +q: Raw.Code<A,B,H>, +r: Raw.Code<A,B,K>, +fi: Fn.Code<H,I>, +gi: Fn.Code<K,J>, +relation: Iso.Code<H,K>,
                      back: Iso.Back(A,B,H,K,q,r,relation), out: Iso.Out(A,B,H,K,I,J,q,r,fi,gi,relation),
                      -a: A, unique: UniqueAt(A,B,H,I,q,fi,a)) -> UniqueAt(A,B,K,J,r,gi,a):
  y => y2 => owned => owned2 => transport_unique_step(A,B,H,K,I,J,q,r,fi,gi,relation,out,a,unique,y,y2,owned,owned2,back(y,y2))

def transport_finish(-U: Data, -A: Data, -B: Data, -H: Data, -K: Data, -J: Data,
                      +q: Raw.Code<A,B,H>, +r: Raw.Code<A,B,K>, +gi: Fn.Code<K,J>, +fa: Fn.Code<A,U>, +fb: Fn.Code<B,U>, +relation: Iso.Code<H,K>,
                      -a: A, -h: H, +b: B, owned: Family.Member(A,B,H,q,a,h),
                      target: Ends.EqAt(H,B,B,Raw.target(A,B,H,q),Fn.identity(B),h,b), literal: Ambient.Equal(B,A,U,fb,fa,b,a),
                      unique: UniqueAt(A,B,K,J,r,gi,a), result: Iso.ForwardAt(A,B,H,K,q,r,relation,h)) -> At<U,A,B,K,J,r,gi,fa,fb,a>:
  match q r:
    case Raw.Code{Fn.Code{qs},Fn.Code{qt}} Raw.Code{Fn.Code{rs},Fn.Code{rt}}:
      match result:
        case (y,Iso.Rel{core,Ends.Ends{es,et}}):
          At{y,b,Equal.trans(A,rs(y),qs(h),a,Equal.sym(A,qs(h),rs(y),es),owned),
            Equal.trans(B,rt(y),qt(h),b,Equal.sym(B,qt(h),rt(y),et),target),literal,unique}

def transport_at(-U: Data, -A: Data, -B: Data, -H: Data, -K: Data, -I: Data, -J: Data,
                  +q: Raw.Code<A,B,H>, +r: Raw.Code<A,B,K>, +fi: Fn.Code<H,I>, +gi: Fn.Code<K,J>, +fa: Fn.Code<A,U>, +fb: Fn.Code<B,U>, +relation: Iso.Code<H,K>,
                  forth: Iso.Forth(A,B,H,K,q,r,relation), back: Iso.Back(A,B,H,K,q,r,relation), out: Iso.Out(A,B,H,K,I,J,q,r,fi,gi,relation),
                  -a: A, at: At<U,A,B,H,I,q,fi,fa,fb,a>) -> At<U,A,B,K,J,r,gi,fa,fb,a>:
  match at:
    case At{h,b,source,target,literal,unique}:
      transport_finish(U,A,B,H,K,J,q,r,gi,fa,fb,relation,a,h,b,source,target,literal,
        transport_unique(A,B,H,K,I,J,q,r,fi,gi,relation,back,out,a,unique),Iso.lift_forward(A,B,H,K,q,r,relation,forth,h))

# The chosen literal witness and the pairwise uniqueness law use separate lifts.
# [proof->req~predicate-unary-maps~1]
def iso_forward(-U: Data, -A: Data, -B: Data, -H: Data, -K: Data, -I: Data, -J: Data,
                 +q: Raw.Code<A,B,H>, +r: Raw.Code<A,B,K>, +fi: Fn.Code<H,I>, +gi: Fn.Code<K,J>, +fa: Fn.Code<A,U>, +fb: Fn.Code<B,U>,
                 e: Iso.Iso<A,B,H,K,I,J,q,r,fi,gi>, inclusion: Inclusion(U,A,B,H,I,q,fi,fa,fb)) -> Inclusion(U,A,B,K,J,r,gi,fa,fb):
  match e:
    case Iso.Iso{relation,forth,back,out,into}:
      a => transport_at(U,A,B,H,K,I,J,q,r,fi,gi,fa,fb,relation,forth,back,out,a,inclusion(a))

# [proof->req~predicate-unary-maps~1]
def iso_backward(-U: Data, -A: Data, -B: Data, -H: Data, -K: Data, -I: Data, -J: Data,
                  +q: Raw.Code<A,B,H>, +r: Raw.Code<A,B,K>, +fi: Fn.Code<H,I>, +gi: Fn.Code<K,J>, +fa: Fn.Code<A,U>, +fb: Fn.Code<B,U>,
                  e: Iso.Iso<A,B,H,K,I,J,q,r,fi,gi>, inclusion: Inclusion(U,A,B,K,J,r,gi,fa,fb)) -> Inclusion(U,A,B,H,I,q,fi,fa,fb):
  iso_forward(U,A,B,K,H,J,I,r,q,gi,fi,fa,fb,Iso.symm(A,B,H,K,I,J,q,r,fi,gi,e),inclusion)
