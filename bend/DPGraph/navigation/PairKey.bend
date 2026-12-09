import Base
import ../semantic/Function.bend as Fn
import ../span/Span.bend as Raw
import ../admitted/Span.bend as Ends
import ../family/Family.bend as Family
import ../support/Core.bend as Key
import ../predicates/Unary.bend as Unary
import ../isomorphism/Iso.bend as Iso
import ../bagkeys/Fiber.bend as Fiber
import ../bagkeys/Lift.bend as Lift
import ../bagkeys/Bag.bend as Bag
import ../bagkeys/Members.bend as Members
import ../bagkeys/Meaning.bend as Meaning
import ../functionalkeys/Selection.bend as Selection
import ../functionalkeys/Function.bend as Function

# Both component bags are supplied together. Mathematical correspondence proves
# exactness with the two-index key law; no opaque affine callback is duplicated.
def BagAt(-A: Data, -B: Data, -H: Data, -I: Data, +q: Raw.Code<A,B,H>, +key: Fn.Code<H,I>, -a: A, -b: A) -> Type:
  Bag.BagEquiv(A,B,H,H,I,I,q,q,key,key,a,b)

# [impl->req~reusable-span-laws~1]
def Bags(-A: Data, -B: Data, -C: Data, -H: Data, -K: Data, -I: Data, -J: Data,
           +q: Raw.Code<A,B,H>, +r: Raw.Code<A,C,K>, +fi: Fn.Code<H,I>, +gi: Fn.Code<K,J>, -a: A, -b: A) -> Type:
  BagAt(A,B,H,I,q,fi,a,b) & BagAt(A,C,K,J,r,gi,a,b)

# [impl->req~reusable-span-laws~1]
def PairKey(-A: Data, -B: Data, -C: Data, -H: Data, -K: Data, -I: Data, -J: Data,
              +q: Raw.Code<A,B,H>, +r: Raw.Code<A,C,K>, +fi: Fn.Code<H,I>, +gi: Fn.Code<K,J>) -> Type:
  @+a: A -> @+b: A -> Bags(A,B,C,H,K,I,J,q,r,fi,gi,a,b) -> {a == b : A}

# [impl->req~reusable-span-laws~1]
def Criterion(-A: Data, -B: Data, -C: Data, -H: Data, -K: Data, +q: Raw.Code<A,B,H>, +r: Raw.Code<A,C,K>) -> Type:
  @+a: A -> @+a2: A -> @+b: B -> @+c: C ->
  Raw.Red(A,B,H,q,a,b) -> Raw.Red(A,C,K,r,a,c) -> Raw.Red(A,B,H,q,a2,b) -> Raw.Red(A,C,K,r,a2,c) -> {a == a2 : A}

def Owned(-A: Data, -B: Data, -H: Data, -q: Raw.Code<A,B,H>, -a: A) -> Data:
  Family.Fiber<A,B,H,q,a>

def Target(-A: Data, -B: Data, -H: Data, +q: Raw.Code<A,B,H>, -a: A, -x: Owned(A,B,H,q,a), -b: B) -> Data:
  Ends.EqAt(H,B,B,Raw.target(A,B,H,q),Fn.identity(B),Family.index(A,B,H,q,a,x),b)

type Point<-A: Data, -B: Data, -H: Data, -q: Raw.Code<A,B,H>, -a: A, -b: B> is Data:
  Point{+fiber: Owned(A,B,H,q,a),+target: Target(A,B,H,q,a,fiber,b)}

def point_of_red(-A: Data, -B: Data, -H: Data, +q: Raw.Code<A,B,H>, -a: A, -b: B, red: Raw.Red(A,B,H,q,a,b)) -> Point<A,B,H,q,a,b>:
  match q:
    case Raw.Code{Fn.Code{s},Fn.Code{t}}:
      match red:
        case (h,(owned,target)):
          Point{Family.Fiber{h,owned},target}

def point_red(-A: Data, -B: Data, -H: Data, +q: Raw.Code<A,B,H>, -a: A, -b: B, p: Point<A,B,H,q,a,b>) -> Raw.Red(A,B,H,q,a,b):
  match q:
    case Raw.Code{Fn.Code{s},Fn.Code{t}}:
      match p:
        case Point{Family.Fiber{h,owned},target}:
          (h,(owned,target))

def point_fiber(-A: Data, -B: Data, -H: Data, -q: Raw.Code<A,B,H>, -a: A, -b: B, p: Point<A,B,H,q,a,b>) -> Owned(A,B,H,q,a):
  match p:
    case Point{fiber,target}:
      fiber

def point_target(-A: Data, -B: Data, -H: Data, +q: Raw.Code<A,B,H>, -a: A, -b: B, +p: Point<A,B,H,q,a,b>) -> Target(A,B,H,q,a,point_fiber(A,B,H,q,a,b,p),b):
  match p:
    case Point{fiber,target}:
      target

def Rule(-A: Data, -B: Data, -H: Data, -I: Data, +q: Raw.Code<A,B,H>, +key: Fn.Code<H,I>) -> Type:
  Unary.SingleValued(A,B,H,I,q,key) & Key.Respect(A,B,H,I,q,key)

# Independent consumers certify the same fixed single-valued span.
# [impl->req~reusable-span-laws~1]
type Inputs<-A: Data, -B: Data, -H: Data, -I: Data, -q: Raw.Code<A,B,H>, -key: Fn.Code<H,I>> is Type:
  Inputs{forward_first: Rule(A,B,H,I,q,key),forward_second: Rule(A,B,H,I,q,key),
    back_first: Rule(A,B,H,I,q,key),back_second: Rule(A,B,H,I,q,key),
    out: Unary.SingleValued(A,B,H,I,q,key),into: Unary.SingleValued(A,B,H,I,q,key)}

def target_at(-A: Data, -B: Data, -H: Data, -I: Data, +q: Raw.Code<A,B,H>, +key: Fn.Code<H,I>, -a: A, +b: B,
                rule: Rule(A,B,H,I,q,key), +point: Point<A,B,H,q,a,b>, +x: Owned(A,B,H,q,a)) -> Target(A,B,H,q,a,x,b):
  match rule:
    case (single,respect):
      match point:
        case Point{Family.Fiber{h,owned},target}:
          Selection.unique(A,B,H,I,q,key,a,single,respect,Selection.At{h,b,owned,target},Family.index(A,B,H,q,a,x),Function.ownership(A,B,H,q,a,x))

def relation(-H: Data, -K: Data) -> Iso.Code<H,K>:
  Iso.Code{x => y => Unit}

def Related(-A: Data, -B: Data, -H: Data, +q: Raw.Code<A,B,H>, -a: A, -a2: A, -x: Owned(A,B,H,q,a), -y: Owned(A,B,H,q,a2)) -> Data:
  Iso.Rel<Unit,B,Owned(A,B,H,q,a),Owned(A,B,H,q,a2),Fiber.span(A,B,H,q,a),Fiber.span(A,B,H,q,a2),relation(Owned(A,B,H,q,a),Owned(A,B,H,q,a2)),x,y>

def related_at(-A: Data, -B: Data, -H: Data, +q: Raw.Code<A,B,H>, -a: A, -a2: A, -b: B,
                 +x: Owned(A,B,H,q,a), +y: Owned(A,B,H,q,a2), tx: Target(A,B,H,q,a,x,b), ty: Target(A,B,H,q,a2,y,b)) -> Related(A,B,H,q,a,a2,x,y):
  match q:
    case Raw.Code{s,Fn.Code{t}}:
      Iso.Rel{Iso.Witness{Unit{}},Ends.Ends{{==},Equal.trans(B,t(Family.index(A,B,H,q,a,x)),b,t(Family.index(A,B,H,q,a2,y)),tx,Equal.sym(B,t(Family.index(A,B,H,q,a2,y)),b,ty))}}

def related_forth(-A: Data, -B: Data, -H: Data, -I: Data, +q: Raw.Code<A,B,H>, +key: Fn.Code<H,I>, -a: A, -a2: A, +b: B,
                    rule: Rule(A,B,H,I,q,key), +left: Point<A,B,H,q,a,b>, +right: Point<A,B,H,q,a2,b>, +x: Owned(A,B,H,q,a)) ->
    Related(A,B,H,q,a,a2,x,point_fiber(A,B,H,q,a2,b,right)):
  related_at(A,B,H,q,a,a2,b,x,point_fiber(A,B,H,q,a2,b,right),target_at(A,B,H,I,q,key,a,b,rule,left,x),point_target(A,B,H,q,a2,b,right))

def related_back(-A: Data, -B: Data, -H: Data, -I: Data, +q: Raw.Code<A,B,H>, +key: Fn.Code<H,I>, -a: A, -a2: A, +b: B,
                   rule: Rule(A,B,H,I,q,key), +left: Point<A,B,H,q,a,b>, +right: Point<A,B,H,q,a2,b>, +y: Owned(A,B,H,q,a2)) ->
    Related(A,B,H,q,a,a2,point_fiber(A,B,H,q,a,b,left),y):
  related_at(A,B,H,q,a,a2,b,point_fiber(A,B,H,q,a,b,left),y,point_target(A,B,H,q,a,b,left),target_at(A,B,H,I,q,key,a2,b,rule,right,y))

def fiber_single(-A: Data, -B: Data, -H: Data, -I: Data, +q: Raw.Code<A,B,H>, +key: Fn.Code<H,I>, -a: A,
                   single: Unary.SingleValued(A,B,H,I,q,key), +x: Owned(A,B,H,q,a), +y: Owned(A,B,H,q,a)) ->
    Key.Same(Owned(A,B,H,q,a),I,Fiber.key(A,B,H,I,q,key,a),x,y):
  match q:
    case Raw.Code{Fn.Code{s},t}:
      Fiber.same_backward(A,B,H,I,q,key,a,x,y,single(Family.index(A,B,H,q,a,x),Family.index(A,B,H,q,a,y),
        Equal.trans(A,s(Family.index(A,B,H,q,a,x)),a,s(Family.index(A,B,H,q,a,y)),Function.ownership(A,B,H,q,a,x),Equal.sym(A,s(Family.index(A,B,H,q,a,y)),a,Function.ownership(A,B,H,q,a,y)))))

# Shared values yield equal original-link bags under single-valuedness.
# [proof->req~reusable-span-laws~1]
def bag_of_shared(-A: Data, -B: Data, -H: Data, -I: Data, +q: Raw.Code<A,B,H>, +key: Fn.Code<H,I>, -a: A, -a2: A, +b: B,
                    inputs: Inputs<A,B,H,I,q,key>, +left: Point<A,B,H,q,a,b>, +right: Point<A,B,H,q,a2,b>) -> BagAt(A,B,H,I,q,key,a,a2):
  match inputs:
    case Inputs{f1,f2,b1,b2,out,into}:
      Iso.Iso{relation(Owned(A,B,H,q,a),Owned(A,B,H,q,a2)),
        x => x2 => (point_fiber(A,B,H,q,a2,b,right),(point_fiber(A,B,H,q,a2,b,right),
          (related_forth(A,B,H,I,q,key,a,a2,b,f1,left,right,x),related_forth(A,B,H,I,q,key,a,a2,b,f2,left,right,x2)))),
        y => y2 => (point_fiber(A,B,H,q,a,b,left),(point_fiber(A,B,H,q,a,b,left),
          (related_back(A,B,H,I,q,key,a,a2,b,b1,left,right,y),related_back(A,B,H,I,q,key,a,a2,b,b2,left,right,y2)))),
        x => x2 => y => y2 => same => first => second => fiber_single(A,B,H,I,q,key,a2,out,y,y2),
        x => x2 => y => y2 => same => first => second => fiber_single(A,B,H,I,q,key,a,into,x,x2)}

# [proof->req~reusable-span-laws~1]
def to_criterion(-A: Data, -B: Data, -C: Data, -H: Data, -K: Data, -I: Data, -J: Data,
                   +q: Raw.Code<A,B,H>, +r: Raw.Code<A,C,K>, +fi: Fn.Code<H,I>, +gi: Fn.Code<K,J>,
                   qinputs: Inputs<A,B,H,I,q,fi>, rinputs: Inputs<A,C,K,J,r,gi>, key: PairKey(A,B,C,H,K,I,J,q,r,fi,gi)) -> Criterion(A,B,C,H,K,q,r):
  a => a2 => b => c => first => second => third => fourth =>
    key(a,a2,(bag_of_shared(A,B,H,I,q,fi,a,a2,b,qinputs,point_of_red(A,B,H,q,a,b,first),point_of_red(A,B,H,q,a2,b,third)),
      bag_of_shared(A,C,K,J,r,gi,a,a2,c,rinputs,point_of_red(A,C,K,r,a,c,second),point_of_red(A,C,K,r,a2,c,fourth))))

type Shared<-A: Data, -B: Data, -H: Data, -q: Raw.Code<A,B,H>, -a: A, -a2: A> is Data:
  Shared{+value: B,+left: Point<A,B,H,q,a,value>,+right: Point<A,B,H,q,a2,value>}

def shared_finish(-A: Data, -B: Data, -H: Data, +q: Raw.Code<A,B,H>, -a: A, -a2: A, +b: B, +left: Point<A,B,H,q,a,b>,
                    +y: Owned(A,B,H,q,a2), same: Ends.EqAt(H,H,B,Raw.target(A,B,H,q),Raw.target(A,B,H,q),Family.index(A,B,H,q,a,point_fiber(A,B,H,q,a,b,left)),Family.index(A,B,H,q,a2,y))) -> Shared<A,B,H,q,a,a2>:
  match q:
    case Raw.Code{s,Fn.Code{t}}:
      Shared{b,left,Point{y,
        Equal.trans(B,t(Family.index(A,B,H,q,a2,y)),t(Family.index(A,B,H,q,a,point_fiber(A,B,H,q,a,b,left))),b,
          Equal.sym(B,t(Family.index(A,B,H,q,a,point_fiber(A,B,H,q,a,b,left))),t(Family.index(A,B,H,q,a2,y)),same),point_target(A,B,H,q,a,b,left))}}

def shared_result(-A: Data, -B: Data, -H: Data, +q: Raw.Code<A,B,H>, -a: A, -a2: A, +b: B, +left: Point<A,B,H,q,a,b>,
                    -code: Iso.Code<Owned(A,B,H,q,a),Owned(A,B,H,q,a2)>,
                    result: Iso.ForwardAt(Unit,B,Owned(A,B,H,q,a),Owned(A,B,H,q,a2),Fiber.span(A,B,H,q,a),Fiber.span(A,B,H,q,a2),code,point_fiber(A,B,H,q,a,b,left))) -> Shared<A,B,H,q,a,a2>:
  match q:
    case Raw.Code{Fn.Code{s},Fn.Code{t}}:
      match result:
        case (y,rel):
          shared_finish(A,B,H,q,a,a2,b,left,y,Lift.target_ends(Unit,B,Owned(A,B,H,q,a),Owned(A,B,H,q,a2),Fiber.span(A,B,H,q,a),Fiber.span(A,B,H,q,a2),point_fiber(A,B,H,q,a,b,left),y,
            Iso.endpoints(Unit,B,Owned(A,B,H,q,a),Owned(A,B,H,q,a2),Fiber.span(A,B,H,q,a),Fiber.span(A,B,H,q,a2),code,point_fiber(A,B,H,q,a,b,left),y,rel)))

def shared_selected(-A: Data, -B: Data, -H: Data, -I: Data, +q: Raw.Code<A,B,H>, +key: Fn.Code<H,I>, -a: A, -a2: A,
                      selected: Selection.At<A,B,H,q,a>, bag: BagAt(A,B,H,I,q,key,a,a2)) -> Shared<A,B,H,q,a,a2>:
  match selected:
    case Selection.At{h,b,owned,target}:
      shared_result(A,B,H,q,a,a2,b,Point{Family.Fiber{h,owned},target},Iso.code(Unit,B,Owned(A,B,H,q,a),Owned(A,B,H,q,a2),I,I,Fiber.span(A,B,H,q,a),Fiber.span(A,B,H,q,a2),Fiber.key(A,B,H,I,q,key,a),Fiber.key(A,B,H,I,q,key,a2),bag),
        Iso.forward(Unit,B,Owned(A,B,H,q,a),Owned(A,B,H,q,a2),I,I,Fiber.span(A,B,H,q,a),Fiber.span(A,B,H,q,a2),Fiber.key(A,B,H,I,q,key,a),Fiber.key(A,B,H,I,q,key,a2),bag,Family.Fiber{h,owned}))

# A real link selected by Total is followed through the actual bag isomorphism.
# [proof->req~reusable-span-laws~1]
def shared(-A: Data, -B: Data, -H: Data, -I: Data, +q: Raw.Code<A,B,H>, +key: Fn.Code<H,I>, +a: A, -a2: A,
             total: Unary.Total(A,B,H,q), target: Fn.Realizes(H,B,Raw.target(A,B,H,q)), bag: BagAt(A,B,H,I,q,key,a,a2)) -> Shared<A,B,H,q,a,a2>:
  shared_selected(A,B,H,I,q,key,a,a2,Selection.from_support(A,B,H,q,a,target,total(a)),bag)

def criterion_at(-A: Data, -B: Data, -C: Data, -H: Data, -K: Data, +q: Raw.Code<A,B,H>, +r: Raw.Code<A,C,K>,
                   criterion: Criterion(A,B,C,H,K,q,r), +a: A, +a2: A, first: Shared<A,B,H,q,a,a2>, second: Shared<A,C,K,r,a,a2>) -> {a == a2 : A}:
  match first second:
    case Shared{b,left,right} Shared{c,left2,right2}:
      criterion(a,a2,b,c,point_red(A,B,H,q,a,b,left),point_red(A,C,K,r,a,c,left2),point_red(A,B,H,q,a2,b,right),point_red(A,C,K,r,a2,c,right2))

def of_bags(-A: Data, -B: Data, -C: Data, -H: Data, -K: Data, -I: Data, -J: Data,
              +q: Raw.Code<A,B,H>, +r: Raw.Code<A,C,K>, +fi: Fn.Code<H,I>, +gi: Fn.Code<K,J>,
              qt: Unary.Total(A,B,H,q), rt: Unary.Total(A,C,K,r), qtarget: Fn.Realizes(H,B,Raw.target(A,B,H,q)), rtarget: Fn.Realizes(K,C,Raw.target(A,C,K,r)),
              criterion: Criterion(A,B,C,H,K,q,r), +a: A, +a2: A, bags: Bags(A,B,C,H,K,I,J,q,r,fi,gi,a,a2)) -> {a == a2 : A}:
  match bags:
    case (first,second):
      criterion_at(A,B,C,H,K,q,r,criterion,a,a2,shared(A,B,H,I,q,fi,a,a2,qt,qtarget,first),shared(A,C,K,J,r,gi,a,a2,rt,rtarget,second))

# [proof->req~reusable-span-laws~1]
def of_criterion(-A: Data, -B: Data, -C: Data, -H: Data, -K: Data, -I: Data, -J: Data,
                   +q: Raw.Code<A,B,H>, +r: Raw.Code<A,C,K>, +fi: Fn.Code<H,I>, +gi: Fn.Code<K,J>,
                   qt: Unary.Total(A,B,H,q), rt: Unary.Total(A,C,K,r), qtarget: Fn.Realizes(H,B,Raw.target(A,B,H,q)), rtarget: Fn.Realizes(K,C,Raw.target(A,C,K,r)),
                   criterion: Criterion(A,B,C,H,K,q,r)) -> PairKey(A,B,C,H,K,I,J,q,r,fi,gi):
  a => a2 => bags => of_bags(A,B,C,H,K,I,J,q,r,fi,gi,qt,rt,qtarget,rtarget,criterion,a,a2,bags)

def Choice(L: Data, R: Data, i: Bool) -> Data:
  match i:
    case False{}:
      L
    case True{}:
      R

def select_source(-A: Data, -H: Data, -K: Data, f: H -> A, g: K -> A, i: Bool, x: Choice(H,K,i)) -> A:
  match i:
    case False{}:
      f(x)
    case True{}:
      g(x)

def select_value(-B: Data, -C: Data, -H: Data, -K: Data, f: H -> B, g: K -> C, i: Bool, x: Choice(H,K,i)) -> Choice(B,C,i):
  match i:
    case False{}:
      f(x)
    case True{}:
      g(x)

def members(-A: Data, -B: Data, -C: Data, -H: Data, -K: Data, -I: Data, -J: Data,
              q: Raw.Code<A,B,H>, r: Raw.Code<A,C,K>, fi: Fn.Code<H,I>, gi: Fn.Code<K,J>) ->
    Members.Code<Bool,A,Choice(B,C),Choice(H,K),Choice(I,J)>:
  match q r fi gi:
    case Raw.Code{Fn.Code{qs},Fn.Code{qt}} Raw.Code{Fn.Code{rs},Fn.Code{rt}} Fn.Code{qi} Fn.Code{ri}:
      Members.Code{i => select_source(A,H,K,qs,rs,i),i => select_value(B,C,H,K,qt,rt,i),i => select_value(I,J,H,K,qi,ri,i)}

def select_bag(-A: Data, -B: Data, -C: Data, -H: Data, -K: Data, -I: Data, -J: Data,
                 +q: Raw.Code<A,B,H>, +r: Raw.Code<A,C,K>, +fi: Fn.Code<H,I>, +gi: Fn.Code<K,J>, -a: A, -a2: A,
                 i: Bool, bags: Bags(A,B,C,H,K,I,J,q,r,fi,gi,a,a2)) ->
    BagAt(A,Choice(B,C,i),Choice(H,K,i),Choice(I,J,i),
      Members.member(Bool,A,Choice(B,C),Choice(H,K),Choice(I,J),members(A,B,C,H,K,I,J,q,r,fi,gi),i),
      Members.key(Bool,A,Choice(B,C),Choice(H,K),Choice(I,J),members(A,B,C,H,K,I,J,q,r,fi,gi),i),a,a2):
  match q r fi gi:
    case Raw.Code{Fn.Code{qs},Fn.Code{qt}} Raw.Code{Fn.Code{rs},Fn.Code{rt}} Fn.Code{qi} Fn.Code{ri}:
      match i:
        case False{}:
          match bags:
            case (first,second):
              first
        case True{}:
          match bags:
            case (first,second):
              second

# An indexed consumer can receive the packet without copying either bag proof.
# [proof->req~reusable-span-laws~1]
def indexed_bags(-A: Data, -B: Data, -C: Data, -H: Data, -K: Data, -I: Data, -J: Data,
                   +q: Raw.Code<A,B,H>, +r: Raw.Code<A,C,K>, +fi: Fn.Code<H,I>, +gi: Fn.Code<K,J>, -a: A, -a2: A,
                   bags: Bags(A,B,C,H,K,I,J,q,r,fi,gi,a,a2)) ->
    Meaning.AllBags(Bool,A,Choice(B,C),Choice(H,K),Choice(I,J),members(A,B,C,H,K,I,J,q,r,fi,gi),a,a2):
  i => select_bag(A,B,C,H,K,I,J,q,r,fi,gi,a,a2,i,bags)

# [proof->req~reusable-span-laws~1]
def from_family_key(-A: Data, -B: Data, -C: Data, -H: Data, -K: Data, -I: Data, -J: Data,
                      +q: Raw.Code<A,B,H>, +r: Raw.Code<A,C,K>, +fi: Fn.Code<H,I>, +gi: Fn.Code<K,J>,
                      key: Meaning.KeyLaw(Bool,A,Choice(B,C),Choice(H,K),Choice(I,J),members(A,B,C,H,K,I,J,q,r,fi,gi))) -> PairKey(A,B,C,H,K,I,J,q,r,fi,gi):
  a => a2 => bags => key(a,a2,indexed_bags(A,B,C,H,K,I,J,q,r,fi,gi,a,a2,bags))
