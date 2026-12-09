import Base
import ../semantic/Function.bend as Fn
import ../span/Span.bend as Raw
import ../admitted/Span.bend as Ends
import ../family/Family.bend as Family
import ../support/Core.bend as Key
import ../predicates/Unary.bend as Unary

# A selected value retains its actual support and both endpoint certificates.
type At<-A: Data, -B: Data, -H: Data, -q: Raw.Code<A,B,H>, -a: A> is Data:
  At{+link: H, +value: B, +source: Family.Member(A,B,H,q,a,link),
     +target: Ends.EqAt(H,B,B,Raw.target(A,B,H,q),Fn.identity(B),link,value)}

def value(-A: Data, -B: Data, -H: Data, -q: Raw.Code<A,B,H>, -a: A, selected: At<A,B,H,q,a>) -> B:
  match selected:
    case At{h,b,source,target}:
      b

def from_target(-A: Data, -B: Data, -H: Data, +q: Raw.Code<A,B,H>, -a: A, +h: H,
    +source: Family.Member(A,B,H,q,a,h), result: Fn.RealizationAt(H,B,Raw.target(A,B,H,q),h)) -> At<A,B,H,q,a>:
  match q:
    case Raw.Code{s,Fn.Code{t}}:
      match result:
        case (b,eq):
          At{h,b,source,Equal.sym(B,b,t(h),eq)}

def from_link(-A: Data, -B: Data, -H: Data, +q: Raw.Code<A,B,H>, -a: A, +h: H,
    +source: Family.Member(A,B,H,q,a,h), target: Fn.Realizes(H,B,Raw.target(A,B,H,q))) -> At<A,B,H,q,a>:
  from_target(A,B,H,q,a,h,source,target(h))

def from_support(-A: Data, -B: Data, -H: Data, +q: Raw.Code<A,B,H>, -a: A,
    target: Fn.Realizes(H,B,Raw.target(A,B,H,q)), selected: &h: H -> Family.Member(A,B,H,q,a,h)) -> At<A,B,H,q,a>:
  match selected:
    case (h,source):
      from_link(A,B,H,q,a,h,source,target)

# [proof->req~predicate-key-functional~1]
def choose(-A: Data, -B: Data, -H: Data, +q: Raw.Code<A,B,H>,
    total: Unary.Total(A,B,H,q), target: Fn.Realizes(H,B,Raw.target(A,B,H,q))) -> (@+a: A -> At<A,B,H,q,a>):
  a => from_support(A,B,H,q,a,target,total(a))

# Erased descriptions do not supply runtime values; live callbacks do.
def code(-A: Data, -B: Data, -H: Data, -q: Raw.Code<A,B,H>, -selected: @+a: A -> At<A,B,H,q,a>) -> Fn.Code<A,B>:
  Fn.Code{a => value(A,B,H,q,a,selected(a))}

def realize_at(-A: Data, -B: Data, -H: Data, -q: Raw.Code<A,B,H>, -a: A, +selected: At<A,B,H,q,a>) ->
    &b: B -> {b == value(A,B,H,q,a,selected) : B}:
  (value(A,B,H,q,a,selected),{==})

# [proof->req~predicate-key-functional~1]
def realize(-A: Data, -B: Data, -H: Data, -q: Raw.Code<A,B,H>, selected: @+a: A -> At<A,B,H,q,a>) -> Fn.Realizes(A,B,code(A,B,H,q,selected)):
  a => realize_at(A,B,H,q,a,selected(a))

# Both hypotheses justify uniqueness, including semantic duplicate supports.
# [proof->req~predicate-key-functional~1]
def unique(-A: Data, -B: Data, -H: Data, -I: Data, +q: Raw.Code<A,B,H>, +key: Fn.Code<H,I>, -a: A,
    single: Unary.SingleValued(A,B,H,I,q,key), respect: Key.Respect(A,B,H,I,q,key),
    +selected: At<A,B,H,q,a>, +x: H, source: Family.Member(A,B,H,q,a,x)) ->
    Ends.EqAt(H,B,B,Raw.target(A,B,H,q),Fn.identity(B),x,value(A,B,H,q,a,selected)):
  match q:
    case Raw.Code{Fn.Code{s},Fn.Code{t}}:
      match selected:
        case At{h,b,owned,target}:
          Equal.trans(B,t(x),t(h),b,
            Key.target_ends(A,B,H,q,x,h,respect(x,h,single(x,h,Equal.trans(A,s(x),a,s(h),source,Equal.sym(A,s(h),a,owned))))),target)

# [proof->req~predicate-key-functional~1]
def selection_same(-A: Data, -B: Data, -H: Data, -I: Data, +q: Raw.Code<A,B,H>, +key: Fn.Code<H,I>, -a: A,
    single: Unary.SingleValued(A,B,H,I,q,key), respect: Key.Respect(A,B,H,I,q,key),
    +left: At<A,B,H,q,a>, +right: At<A,B,H,q,a>) -> {value(A,B,H,q,a,left) == value(A,B,H,q,a,right) : B}:
  match q:
    case Raw.Code{s,Fn.Code{t}}:
      match left:
        case At{h,b,source,target}:
          Equal.trans(B,b,t(h),value(A,B,H,q,a,right),Equal.sym(B,t(h),b,target),unique(A,B,H,I,q,key,a,single,respect,right,h,source))
