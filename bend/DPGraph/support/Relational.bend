import Base
import ../semantic/Function.bend as Fn
import ../span/Span.bend as Raw
import ../admitted/Span.bend as Ends
import ../admitted/Pair.bend as Pair
import ./Core.bend as Core

# A relation identifies supports precisely by their endpoint pair (SoSyM B.1).
# No decision procedure for membership or enumeration of supports is needed.
# [impl->req~span-set-valuedness~1]
def key(-A: Data, -B: Data, -H: Data, q: Raw.Code<A,B,H>) -> Fn.Code<H,Pair.LinkPair<A,B>>:
  match q:
    case Raw.Code{Fn.Code{s},Fn.Code{t}}:
      Fn.Code{h => Pair.LinkPair{s(h),t(h)}}

def injective(-A: Data, -B: Data, -H: Data, +q: Raw.Code<A,B,H>, +x: H, +y: H,
              ends: Ends.Ends<A,B,H,H,q,q,x,y>) -> Core.Same(H,Pair.LinkPair<A,B>,key(A,B,H,q),x,y):
  match q:
    case Raw.Code{Fn.Code{s},Fn.Code{t}}:
      match ends:
        case Ends.Ends{es,et}:
          Pair.ext(A,B,s(x),s(y),t(x),t(y),es,et)

def respects(-A: Data, -B: Data, -H: Data, +q: Raw.Code<A,B,H>, +x: H, +y: H,
             +eq: Core.Same(H,Pair.LinkPair<A,B>,key(A,B,H,q),x,y)) -> Ends.Ends<A,B,H,H,q,q,x,y>:
  match q:
    case Raw.Code{Fn.Code{s},Fn.Code{t}}:
      Ends.Ends{
        Equal.cong(Pair.LinkPair<A,B>,A,Pair.left(A,B),Pair.LinkPair{s(x),t(x)},Pair.LinkPair{s(y),t(y)},eq),
        Equal.cong(Pair.LinkPair<A,B>,B,Pair.right(A,B),Pair.LinkPair{s(x),t(x)},Pair.LinkPair{s(y),t(y)},eq)}

def realize_at(-A: Data, -B: Data, -H: Data, +q: Raw.Code<A,B,H>, -h: H,
               source: Fn.RealizationAt(H,A,Raw.source(A,B,H,q),h), target: Fn.RealizationAt(H,B,Raw.target(A,B,H,q),h)) ->
    Fn.RealizationAt(H,Pair.LinkPair<A,B>,key(A,B,H,q),h):
  match q:
    case Raw.Code{Fn.Code{s},Fn.Code{t}}:
      match source:
        case (a,hs):
          match target:
            case (b,ht):
              (Pair.LinkPair{a,b},Pair.ext(A,B,a,s(h),b,t(h),hs,ht))

def key_live(-A: Data, -B: Data, -H: Data, +q: Raw.Code<A,B,H>, valid: Raw.Valid(A,B,H,q)) -> Fn.Realizes(H,Pair.LinkPair<A,B>,key(A,B,H,q)):
  match q:
    case Raw.Code{Fn.Code{s},Fn.Code{t}}:
      match valid:
        case (sv,tv):
          h => realize_at(A,B,H,q,h,sv(h),tv(h))

def SingleValued(-A: Data, -B: Data, -H: Data, -q: Raw.Code<A,B,H>) -> Type:
  @+a: A -> @+b: B -> @+b2: B -> Raw.Red(A,B,H,q,a,b) -> Raw.Red(A,B,H,q,a,b2) -> {b == b2 : B}

def ConverseSingleValued(-A: Data, -B: Data, -H: Data, -q: Raw.Code<A,B,H>) -> Type:
  @+b: B -> @+a: A -> @+a2: A -> Raw.Red(A,B,H,q,a,b) -> Raw.Red(A,B,H,q,a2,b) -> {a == a2 : A}

# These sufficient conditions are about partial relations; no totality is added.
# [proof->req~span-relation-composition~1]
def first_unique(-A: Data, -B: Data, -C: Data, -H: Data, -K: Data,
                 +q: Raw.Code<A,B,H>, +r: Raw.Code<B,C,K>, single: SingleValued(A,B,H,q)) ->
    Core.UniqueIntermediate(A,B,C,H,K,q,r):
  a => c => b => b2 => hab => hbc => hab2 => hb2c => single(a,b,b2,hab,hab2)

# [proof->req~span-relation-composition~1]
def converse_second_unique(-A: Data, -B: Data, -C: Data, -H: Data, -K: Data,
                           +q: Raw.Code<A,B,H>, +r: Raw.Code<B,C,K>, single: ConverseSingleValued(B,C,K,r)) ->
    Core.UniqueIntermediate(A,B,C,H,K,q,r):
  a => c => b => b2 => hab => hbc => hab2 => hb2c => single(c,b,b2,hbc,hb2c)

# Relations use endpoint pairs as identity keys, even with duplicate supports.
def CompositeInjective(-A: Data, -B: Data, -C: Data, -H: Data, -K: Data,
                       +q: Raw.Code<A,B,H>, +r: Raw.Code<B,C,K>) -> Type:
  Core.Injective(A,C,Core.Pullback<A,B,C,H,K,q,r>,Pair.LinkPair<Pair.LinkPair<A,B>,Pair.LinkPair<B,C>>,
    Core.composition(A,B,C,H,K,q,r),
    Core.pullback_key(A,B,C,H,K,Pair.LinkPair<A,B>,Pair.LinkPair<B,C>,q,r,key(A,B,H,q),key(B,C,K,r)))

# [proof->req~span-relation-composition~1]
def injective_of_unique(-A: Data, -B: Data, -C: Data, -H: Data, -K: Data,
                        +q: Raw.Code<A,B,H>, +r: Raw.Code<B,C,K>,
                        qv: Core.Valid(A,B,H,Pair.LinkPair<A,B>,q,key(A,B,H,q)),
                        rv: Core.Valid(B,C,K,Pair.LinkPair<B,C>,r,key(B,C,K,r)),
                        unique: Core.UniqueIntermediate(A,B,C,H,K,q,r)) -> CompositeInjective(A,B,C,H,K,q,r):
  Core.injective_of_unique(A,B,C,H,K,Pair.LinkPair<A,B>,Pair.LinkPair<B,C>,q,r,key(A,B,H,q),key(B,C,K,r),
    qv,rv,injective(A,B,H,q),injective(B,C,K,r),unique)

# [proof->req~span-relation-composition~1]
def unique_of_injective(-A: Data, -B: Data, -C: Data, -H: Data, -K: Data,
                        +q: Raw.Code<A,B,H>, +r: Raw.Code<B,C,K>,
                        qv: Core.Valid(A,B,H,Pair.LinkPair<A,B>,q,key(A,B,H,q)),
                        rv: Core.Valid(B,C,K,Pair.LinkPair<B,C>,r,key(B,C,K,r)),
                        inj: CompositeInjective(A,B,C,H,K,q,r)) -> Core.UniqueIntermediate(A,B,C,H,K,q,r):
  Core.unique_of_injective(A,B,C,H,K,Pair.LinkPair<A,B>,Pair.LinkPair<B,C>,q,r,key(A,B,H,q),key(B,C,K,r),qv,rv,inj)

# [proof->req~span-relation-composition~1]
def of_first_single(-A: Data, -B: Data, -C: Data, -H: Data, -K: Data,
                    +q: Raw.Code<A,B,H>, +r: Raw.Code<B,C,K>,
                    qv: Core.Valid(A,B,H,Pair.LinkPair<A,B>,q,key(A,B,H,q)),
                    rv: Core.Valid(B,C,K,Pair.LinkPair<B,C>,r,key(B,C,K,r)),
                    single: SingleValued(A,B,H,q)) -> CompositeInjective(A,B,C,H,K,q,r):
  injective_of_unique(A,B,C,H,K,q,r,qv,rv,first_unique(A,B,C,H,K,q,r,single))

# [proof->req~span-relation-composition~1]
def of_converse_second_single(-A: Data, -B: Data, -C: Data, -H: Data, -K: Data,
                              +q: Raw.Code<A,B,H>, +r: Raw.Code<B,C,K>,
                              qv: Core.Valid(A,B,H,Pair.LinkPair<A,B>,q,key(A,B,H,q)),
                              rv: Core.Valid(B,C,K,Pair.LinkPair<B,C>,r,key(B,C,K,r)),
                              single: ConverseSingleValued(B,C,K,r)) -> CompositeInjective(A,B,C,H,K,q,r):
  injective_of_unique(A,B,C,H,K,q,r,qv,rv,converse_second_unique(A,B,C,H,K,q,r,single))
