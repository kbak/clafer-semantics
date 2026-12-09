import Base

# SoSyM B.1 mappings and Table 3/A.1: relation reduction preserves values.
import ../semantic/Function.bend as Fn
import ../span/Span.bend as Raw
import ../admitted/Span.bend as Ends
import ../support/Core.bend as Key
import ../family/Family.bend as Family
import ../bagkeys/Fiber.bend as Fiber
import ../predicates/Unary.bend as Unary
import ../multiplicity/Meaning.bend as Multiplicity
import ./One.bend as One
import ../multiplicity/Range.bend as Range

# Unique reduced targets are a separate law from unique original link keys.
# [impl->req~reusable-span-laws~1]
def UniqueTargets(-A: Data, -B: Data, -H: Data, +q: Raw.Code<A,B,H>) -> Type:
  @+a: A -> @+b: B -> @+c: B -> Raw.Red(A,B,H,q,a,b) -> Raw.Red(A,B,H,q,a,c) -> {b == c : B}

type At<-A: Data, -B: Data, -H: Data, -q: Raw.Code<A,B,H>, -a: A> is Type:
  At{+target: B, witness: Raw.Red(A,B,H,q,a,target),
    unique: @+b: B -> @+c: B -> Raw.Red(A,B,H,q,a,b) -> Raw.Red(A,B,H,q,a,c) -> {b == c : B}}

def Meaning(-A: Data, -B: Data, -H: Data, -q: Raw.Code<A,B,H>) -> Type:
  @+a: A -> At<A,B,H,q,a>

def unique_at(-A: Data, -B: Data, -H: Data, -I: Data,
                -s: H -> A, -t: H -> B, +key: Fn.Code<H,I>, -a: A, -b: B, -c: B,
                single: One.Single(Family.Fiber<A,B,H,Raw.Code{Fn.Code{s},Fn.Code{t}},a>,I,Fiber.key(A,B,H,I,Raw.Code{Fn.Code{s},Fn.Code{t}},key,a)),
                respect: Key.Respect(A,B,H,I,Raw.Code{Fn.Code{s},Fn.Code{t}},key),
                +h: H, +k: H, +hs: {s(h) == a : A}, ht: {t(h) == b : B}, +ks: {s(k) == a : A}, kt: {t(k) == c : B}) -> {b == c : B}:
  Equal.trans(B,b,t(h),c,Equal.sym(B,t(h),b,ht),Equal.trans(B,t(h),t(k),c,
    Key.target_ends(A,B,H,Raw.Code{Fn.Code{s},Fn.Code{t}},h,k,respect(h,k,Fiber.same_forward(A,B,H,I,Raw.Code{Fn.Code{s},Fn.Code{t}},key,a,Family.Fiber{h,hs},Family.Fiber{k,ks},single(Family.Fiber{h,hs},Family.Fiber{k,ks})))),kt))

def unique_ends(-A: Data, -B: Data, -H: Data, -I: Data,
                 -s: H -> A, -t: H -> B, +key: Fn.Code<H,I>, -a: A, -b: B, -c: B,
                 single: One.Single(Family.Fiber<A,B,H,Raw.Code{Fn.Code{s},Fn.Code{t}},a>,I,Fiber.key(A,B,H,I,Raw.Code{Fn.Code{s},Fn.Code{t}},key,a)),
                 respect: Key.Respect(A,B,H,I,Raw.Code{Fn.Code{s},Fn.Code{t}},key),
                 first: Raw.Red(A,B,H,Raw.Code{Fn.Code{s},Fn.Code{t}},a,b), second: Raw.Red(A,B,H,Raw.Code{Fn.Code{s},Fn.Code{t}},a,c)) -> {b == c : B}:
  match first:
    case (h,(hs,ht)):
      match second:
        case (k,(ks,kt)):
          unique_at(A,B,H,I,s,t,key,a,b,c,single,respect,h,k,hs,ht,ks,kt)

def at_target(-A: Data, -B: Data, -H: Data, -I: Data, -s: H -> A, -t: H -> B, +key: Fn.Code<H,I>, -a: A,
                +h: H, +owned: {s(h) == a : A},
                single: One.Single(Family.Fiber<A,B,H,Raw.Code{Fn.Code{s},Fn.Code{t}},a>,I,Fiber.key(A,B,H,I,Raw.Code{Fn.Code{s},Fn.Code{t}},key,a)),
                respect: Key.Respect(A,B,H,I,Raw.Code{Fn.Code{s},Fn.Code{t}},key), result: &b: B -> {b == t(h) : B}) -> At<A,B,H,Raw.Code{Fn.Code{s},Fn.Code{t}},a>:
  match result:
    case (b,eq):
      At{b,(h,(owned,Equal.sym(B,b,t(h),eq))),b => c => first => second => unique_ends(A,B,H,I,s,t,key,a,b,c,single,respect,first,second)}

def at_characterized(-A: Data, -B: Data, -H: Data, -I: Data, +q: Raw.Code<A,B,H>, +key: Fn.Code<H,I>, -a: A,
                       target: Fn.Realizes(H,B,Raw.target(A,B,H,q)), respect: Key.Respect(A,B,H,I,q,key),
                       result: Family.Fiber<A,B,H,q,a> & One.Single(Family.Fiber<A,B,H,q,a>,I,Fiber.key(A,B,H,I,q,key,a))) -> At<A,B,H,q,a>:
  match q:
    case Raw.Code{Fn.Code{s},Fn.Code{t}}:
      match result:
        case (Family.Fiber{+h,owned},single):
          at_target(A,B,H,I,s,t,key,a,h,owned,single,respect,target(h))

# [proof->req~reusable-span-laws~1]
def of_one(-A: Data, -B: Data, -H: Data, -I: Data, +q: Raw.Code<A,B,H>, +key: Fn.Code<H,I>,
             target: Fn.Realizes(H,B,Raw.target(A,B,H,q)), respect: Key.Respect(A,B,H,I,q,key),
             one: Multiplicity.TargetMultiplicity(A,B,H,I,q,key,One.range())) -> Meaning(A,B,H,q):
  a => at_characterized(A,B,H,I,q,key,a,target,respect,One.characterize(Family.Fiber<A,B,H,q,a>,I,Fiber.key(A,B,H,I,q,key,a),one(a)))

def total_at(-A: Data, -B: Data, -H: Data, +q: Raw.Code<A,B,H>, -a: A, at: At<A,B,H,q,a>) -> (&h: H -> Family.Member(A,B,H,q,a,h)):
  match q:
    case Raw.Code{Fn.Code{s},Fn.Code{t}}:
      match at:
        case At{b,(h,(source,target)),only}:
          (h,source)

# [proof->req~reusable-span-laws~1]
def to_total(-A: Data, -B: Data, -H: Data, +q: Raw.Code<A,B,H>, unique: Meaning(A,B,H,q)) -> Unary.Total(A,B,H,q):
  a => total_at(A,B,H,q,a,unique(a))

def fibers_targets(-A: Data, -B: Data, -H: Data, -I: Data, -s: H -> A, -t: H -> B, +key: Fn.Code<H,I>, +a: A,
    +x: Family.Fiber<A,B,H,Raw.Code{Fn.Code{s},Fn.Code{t}},a>, +y: Family.Fiber<A,B,H,Raw.Code{Fn.Code{s},Fn.Code{t}},a>, set: Unary.SetValued(A,B,H,I,Raw.Code{Fn.Code{s},Fn.Code{t}},key),
    unique: @+b: B -> @+c: B -> Raw.Red(A,B,H,Raw.Code{Fn.Code{s},Fn.Code{t}},a,b) -> Raw.Red(A,B,H,Raw.Code{Fn.Code{s},Fn.Code{t}},a,c) -> {b == c : B}, +b: B, +c: B,
    +bx: {b == t(Family.index(A,B,H,Raw.Code{Fn.Code{s},Fn.Code{t}},a,x)) : B}, +cy: {c == t(Family.index(A,B,H,Raw.Code{Fn.Code{s},Fn.Code{t}},a,y)) : B}) -> Key.Same(Family.Fiber<A,B,H,Raw.Code{Fn.Code{s},Fn.Code{t}},a>,I,Fiber.key(A,B,H,I,Raw.Code{Fn.Code{s},Fn.Code{t}},key,a),x,y):
  match x y:
    case Family.Fiber{h,hs} Family.Fiber{k,ks}:
      Fiber.same_backward(A,B,H,I,Raw.Code{Fn.Code{s},Fn.Code{t}},key,a,x,y,set(h,k,
        Ends.Ends{Unary.fiber_sources(A,B,H,Raw.Code{Fn.Code{s},Fn.Code{t}},a,x,y),
          Equal.trans(B,t(h),b,t(k),Equal.sym(B,b,t(h),bx),Equal.trans(B,b,c,t(k),
            unique(b,c,(h,(hs,Equal.sym(B,b,t(h),bx))),(k,(ks,Equal.sym(B,c,t(k),cy)))),cy))}))

def fibers_results(-A: Data, -B: Data, -H: Data, -I: Data, -s: H -> A, -t: H -> B, +key: Fn.Code<H,I>, +a: A,
    +x: Family.Fiber<A,B,H,Raw.Code{Fn.Code{s},Fn.Code{t}},a>, +y: Family.Fiber<A,B,H,Raw.Code{Fn.Code{s},Fn.Code{t}},a>, set: Unary.SetValued(A,B,H,I,Raw.Code{Fn.Code{s},Fn.Code{t}},key),
    unique: @+b: B -> @+c: B -> Raw.Red(A,B,H,Raw.Code{Fn.Code{s},Fn.Code{t}},a,b) -> Raw.Red(A,B,H,Raw.Code{Fn.Code{s},Fn.Code{t}},a,c) -> {b == c : B},
    first: &b: B -> {b == t(Family.index(A,B,H,Raw.Code{Fn.Code{s},Fn.Code{t}},a,x)) : B}, second: &c: B -> {c == t(Family.index(A,B,H,Raw.Code{Fn.Code{s},Fn.Code{t}},a,y)) : B}) -> Key.Same(Family.Fiber<A,B,H,Raw.Code{Fn.Code{s},Fn.Code{t}},a>,I,Fiber.key(A,B,H,I,Raw.Code{Fn.Code{s},Fn.Code{t}},key,a),x,y):
  match first:
    case (b,bx):
      match second:
        case (c,cy):
          fibers_targets(A,B,H,I,s,t,key,a,x,y,set,unique,b,c,bx,cy)

def one_at(-A: Data, -B: Data, -H: Data, -I: Data, +q: Raw.Code<A,B,H>, +key: Fn.Code<H,I>, +a: A,
    first: Fn.Realizes(H,B,Raw.target(A,B,H,q)), second: Fn.Realizes(H,B,Raw.target(A,B,H,q)), set: Unary.SetValued(A,B,H,I,q,key), at: At<A,B,H,q,a>) ->
    Range.InRange(Family.Fiber<A,B,H,q,a>,I,Fiber.key(A,B,H,I,q,key,a),One.range()):
  match q:
    case Raw.Code{Fn.Code{s},Fn.Code{t}}:
      match at:
        case At{b,(h,(hs,ht)),unique}:
          One.of_inhabited_single(Family.Fiber<A,B,H,q,a>,I,Fiber.key(A,B,H,I,q,key,a),Family.Fiber{h,hs},
            x => y => fibers_results(A,B,H,I,s,t,key,a,x,y,set,unique,first(Family.index(A,B,H,q,a,x)),second(Family.index(A,B,H,q,a,y))))

# Set-valuedness is essential: unique values alone need not imply one link.
# Independent endpoint resources certify the same fixed target description.
# [proof->req~reusable-span-laws~1]
def to_one(-A: Data, -B: Data, -H: Data, -I: Data, +q: Raw.Code<A,B,H>, +key: Fn.Code<H,I>,
    first: Fn.Realizes(H,B,Raw.target(A,B,H,q)), second: Fn.Realizes(H,B,Raw.target(A,B,H,q)),
    set: Unary.SetValued(A,B,H,I,q,key), unique: Meaning(A,B,H,q)) -> Multiplicity.TargetMultiplicity(A,B,H,I,q,key,One.range()):
  a => one_at(A,B,H,I,q,key,a,first,second,set,unique(a))
