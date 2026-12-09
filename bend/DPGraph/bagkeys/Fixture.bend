import Base
import ../semantic/Function.bend as Fn
import ../semantic/Fixture.bend as Logic
import ../span/Span.bend as Raw
import ../admitted/Span.bend as Ends
import ../support/Core.bend as Key
import ../support/Fixture.bend as Support
import ../family/Family.bend as Family
import ../isomorphism/Iso.bend as Iso
import ../predicates/TwoSupport.bend as Two
import ./Fiber.bend as Fiber
import ./Lift.bend as Lift
import ./Bag.bend as Bag
import ./Members.bend as Members
import ./Meaning.bend as Meaning
import ./Transport.bend as Transport

# One false-source link, two true-source links to the same target.
type Link is Data:
  FirstCopy{}
  ExtraCopy{+copy: Bool}

def source(h: Link) -> Bool:
  match h:
    case FirstCopy{}:
      False{}
    case ExtraCopy{b}:
      True{}

def span() -> Raw.Code<Bool,Unit,Link>:
  Raw.Code{Fn.Code{source},Fn.Code{h => Unit{}}}

def value(+c0: Bool, +c1: Bool, h: Link) -> Link:
  match h:
    case FirstCopy{}:
      FirstCopy{}
    case ExtraCopy{b}:
      ExtraCopy{Two.pick(c0,c1,b)}

def keys(+c0: Bool, +c1: Bool) -> Fn.Code<Link,Link>:
  Fn.Code{value(c0,c1)}

def source_value(+c0: Bool, +c1: Bool, +h: Link) -> {source(value(c0,c1,h)) == source(h) : Bool}:
  match h:
    case FirstCopy{}:
      {==}
    case ExtraCopy{b}:
      {==}

def respects(+c0: Bool, +c1: Bool, +x: Link, +y: Link,
               same: Key.Same(Link,Link,keys(c0,c1),x,y)) -> Ends.Ends<Bool,Unit,Link,Link,span(),span(),x,y>:
  Ends.Ends{Equal.trans(Bool,source(x),source(value(c0,c1,x)),source(y),
    Equal.sym(Bool,source(value(c0,c1,x)),source(x),source_value(c0,c1,x)),
    Equal.trans(Bool,source(value(c0,c1,x)),source(value(c0,c1,y)),source(y),
      Equal.cong(Link,Bool,source,value(c0,c1,x),value(c0,c1,y),same),source_value(c0,c1,y))),{==}}

def valid(+c0: Bool, +c1: Bool) -> Key.Valid(Bool,Unit,Link,Link,span(),keys(c0,c1)):
  ((h => (source(h),{==}),h => (Unit{},{==})),
   (h => (value(c0,c1,h),{==}),respects(c0,c1)))

def Owned(-a: Bool) -> Data:
  Family.Fiber<Bool,Unit,Link,span(),a>

def first() -> Owned(False{}):
  Family.Fiber{FirstCopy{},{==}}

def extra(+copy: Bool) -> Owned(True{}):
  Family.Fiber{ExtraCopy{copy},{==}}

def index(-a: Bool, x: Owned(a)) -> Link:
  Family.index(Bool,Unit,Link,span(),a,x)

def ownership(-A: Data, -B: Data, -H: Data, -q: Raw.Code<A,B,H>, -a: A,
              x: Family.Fiber<A,B,H,q,a>) -> Family.Member(A,B,H,q,a,Family.index(A,B,H,q,a,x)):
  match x:
    case Family.Fiber{h,owned}:
      owned

def false_one_at(+c0: Bool, +c1: Bool, +h: Link, owned: {source(h) == False{} : Bool}) -> {value(c0,c1,h) == FirstCopy{} : Link}:
  match h:
    case FirstCopy{}:
      {==}
    case ExtraCopy{b}:
      Logic.absurd({ExtraCopy{Two.pick(c0,c1,b)} == FirstCopy{} : Link},
        Logic.false_true(Equal.sym(Bool,True{},False{},owned)))

def false_one(+c0: Bool, +c1: Bool, +x: Owned(False{})) -> {value(c0,c1,index(False{},x)) == FirstCopy{} : Link}:
  false_one_at(c0,c1,index(False{},x),ownership(Bool,Unit,Link,span(),False{},x))

def false_same(+c0: Bool, +c1: Bool, +x: Owned(False{}), +y: Owned(False{})) ->
    Key.Same(Owned(False{}),Link,Fiber.key(Bool,Unit,Link,Link,span(),keys(c0,c1),False{}),x,y):
  Equal.trans(Link,value(c0,c1,index(False{},x)),FirstCopy{},value(c0,c1,index(False{},y)),
    false_one(c0,c1,x),Equal.sym(Link,value(c0,c1,index(False{},y)),FirstCopy{},false_one(c0,c1,y)))

def copy_tag(h: Link) -> Bool:
  match h:
    case FirstCopy{}:
      False{}
    case ExtraCopy{b}:
      b

def different_finish(+c0: Bool, +c1: Bool, different: {c0 == c1 : Bool} -> Empty,
    +relation: Iso.Code<Owned(False{}),Owned(True{})>,
    out: Iso.Out(Unit,Unit,Owned(False{}),Owned(True{}),Link,Link,
      Fiber.span(Bool,Unit,Link,span(),False{}),Fiber.span(Bool,Unit,Link,span(),True{}),
      Fiber.key(Bool,Unit,Link,Link,span(),keys(c0,c1),False{}),Fiber.key(Bool,Unit,Link,Link,span(),keys(c0,c1),True{}),relation),
    +x: Owned(False{}), +y: Owned(False{}),
    left: Iso.Rel<Unit,Unit,Owned(False{}),Owned(True{}),Fiber.span(Bool,Unit,Link,span(),False{}),Fiber.span(Bool,Unit,Link,span(),True{}),relation,x,extra(False{})>,
    right: Iso.Rel<Unit,Unit,Owned(False{}),Owned(True{}),Fiber.span(Bool,Unit,Link,span(),False{}),Fiber.span(Bool,Unit,Link,span(),True{}),relation,y,extra(True{})>) -> Empty:
  different(Equal.cong(Link,Bool,copy_tag,ExtraCopy{c0},ExtraCopy{c1},
    out(x,y,extra(False{}),extra(True{}),false_same(c0,c1,x,y),left,right)))

def different_pair(+c0: Bool, +c1: Bool, different: {c0 == c1 : Bool} -> Empty,
    +relation: Iso.Code<Owned(False{}),Owned(True{})>,
    out: Iso.Out(Unit,Unit,Owned(False{}),Owned(True{}),Link,Link,
      Fiber.span(Bool,Unit,Link,span(),False{}),Fiber.span(Bool,Unit,Link,span(),True{}),
      Fiber.key(Bool,Unit,Link,Link,span(),keys(c0,c1),False{}),Fiber.key(Bool,Unit,Link,Link,span(),keys(c0,c1),True{}),relation),
    result: Iso.BackAt(Unit,Unit,Owned(False{}),Owned(True{}),Fiber.span(Bool,Unit,Link,span(),False{}),Fiber.span(Bool,Unit,Link,span(),True{}),relation,extra(False{}),extra(True{}))) -> Empty:
  match result:
    case (x,(y,(left,right))):
      different_finish(c0,c1,different,relation,out,x,y,left,right)

# [proof->req~predicate-key~1]
def bags_differ(+c0: Bool, +c1: Bool, different: {c0 == c1 : Bool} -> Empty,
    e: Bag.BagEquiv(Bool,Unit,Link,Link,Link,Link,span(),span(),keys(c0,c1),keys(c0,c1),False{},True{})) -> Empty:
  match e:
    case Iso.Iso{relation,forth,back,out,into}:
      different_pair(c0,c1,different,relation,out,back(extra(False{}),extra(True{})))

def Units(i: Unit) -> Data:
  Unit

def Links(i: Unit) -> Data:
  Link

def members(+c0: Bool, +c1: Bool) -> Members.Code<Unit,Bool,Units,Links,Links>:
  Members.Code{i => source,i => h => Unit{},i => value(c0,c1)}

def members_valid(+c0: Bool, +c1: Bool) -> Members.Valid(Unit,Bool,Units,Links,Links,members(c0,c1)):
  i => valid(c0,c1)

def key_at(+c0: Bool, +c1: Bool, different: {c0 == c1 : Bool} -> Empty,
    +a: Bool, +b: Bool, bags: Meaning.AllBags(Unit,Bool,Units,Links,Links,members(c0,c1),a,b)) -> {a == b : Bool}:
  match a b:
    case False{} False{}:
      {==}
    case False{} True{}:
      Logic.absurd({False{} == True{} : Bool},bags_differ(c0,c1,different,bags(Unit{})))
    case True{} False{}:
      Logic.absurd({True{} == False{} : Bool},bags_differ(c0,c1,different,
        Bag.symm(Bool,Unit,Link,Link,Link,Link,span(),span(),keys(c0,c1),keys(c0,c1),True{},False{},bags(Unit{}))))
    case True{} True{}:
      {==}

# [proof->req~predicate-key~1]
def key_for(+c0: Bool, +c1: Bool, different: {c0 == c1 : Bool} -> Empty) -> Meaning.KeyLaw(Unit,Bool,Units,Links,Links,members(c0,c1)):
  key_at(c0,c1,different)

def bag_key() -> Meaning.KeyLaw(Unit,Bool,Units,Links,Links,members(False{},True{})):
  key_for(False{},True{},Logic.false_true)

# Both bags have exactly the same reduced target support.
def false_red() -> Raw.Red(Bool,Unit,Link,span(),False{},Unit{}):
  (FirstCopy{},({==},{==}))

def true_red() -> Raw.Red(Bool,Unit,Link,span(),True{},Unit{}):
  (ExtraCopy{False{}},({==},{==}))

def not_set(injective: Key.Injective(Bool,Unit,Link,Link,span(),keys(False{},True{}))) -> Empty:
  Logic.false_true(Equal.cong(Link,Bool,copy_tag,ExtraCopy{False{}},ExtraCopy{True{}},
    injective(ExtraCopy{False{}},ExtraCopy{True{}},Ends.Ends{{==},{==}})))

# This actual identity map is mutated to collapse the two true-source keys.
def candidate_copy(b: Bool) -> Bool:
  b

def candidate_valid() -> Members.Valid(Unit,Bool,Units,Links,Links,members(candidate_copy(False{}),candidate_copy(True{}))):
  members_valid(candidate_copy(False{}),candidate_copy(True{}))

# Collapsing the two true-source identities really destroys the key property.
def true_one_at(+h: Link, owned: {source(h) == True{} : Bool}) -> {value(False{},False{},h) == ExtraCopy{False{}} : Link}:
  match h:
    case FirstCopy{}:
      Logic.absurd({FirstCopy{} == ExtraCopy{False{}} : Link},Logic.false_true(owned))
    case ExtraCopy{b}:
      match b:
        case False{}:
          {==}
        case True{}:
          {==}

def true_one(+x: Owned(True{})) -> {value(False{},False{},index(True{},x)) == ExtraCopy{False{}} : Link}:
  true_one_at(index(True{},x),ownership(Bool,Unit,Link,span(),True{},x))

def true_same(+x: Owned(True{}), +y: Owned(True{})) ->
    Key.Same(Owned(True{}),Link,Fiber.key(Bool,Unit,Link,Link,span(),keys(False{},False{}),True{}),x,y):
  Equal.trans(Link,value(False{},False{},index(True{},x)),ExtraCopy{False{}},value(False{},False{},index(True{},y)),
    true_one(x),Equal.sym(Link,value(False{},False{},index(True{},y)),ExtraCopy{False{}},true_one(y)))

def collapsed_relation() -> Iso.Code<Owned(False{}),Owned(True{})>:
  Iso.Code{x => y => Unit}

def collapsed_related(+x: Owned(False{}), +y: Owned(True{})) ->
    Iso.Rel<Unit,Unit,Owned(False{}),Owned(True{}),Fiber.span(Bool,Unit,Link,span(),False{}),Fiber.span(Bool,Unit,Link,span(),True{}),collapsed_relation(),x,y>:
  Iso.Rel{Iso.Witness{Unit{}},Ends.Ends{{==},{==}}}

def collapsed_bags() -> Bag.BagEquiv(Bool,Unit,Link,Link,Link,Link,span(),span(),keys(False{},False{}),keys(False{},False{}),False{},True{}):
  Iso.Iso{collapsed_relation(),
    x => y => (extra(False{}),(extra(False{}),(collapsed_related(x,extra(False{})),collapsed_related(y,extra(False{}))))),
    x => y => (first(),(first(),(collapsed_related(first(),x),collapsed_related(first(),y)))),
    x => x2 => y => y2 => same => left => right => true_same(y,y2),
    x => x2 => y => y2 => same => left => right => false_same(False{},False{},x,x2)}

# [proof->req~predicate-key~1]
def collapsed_not_key(key: Meaning.KeyLaw(Unit,Bool,Units,Links,Links,members(False{},False{}))) -> Empty:
  Logic.false_true(key(False{},True{},i => collapsed_bags()))

# Singleton bags at distinct source values have a target-preserving equivalence.
def constant(-A: Data) -> Raw.Code<A,Unit,A>:
  Raw.Code{Fn.identity(A),Fn.Code{h => Unit{}}}

def ConstantFiber(-A: Data, -a: A) -> Data:
  Family.Fiber<A,Unit,A,constant(A),a>

def constant_index(-A: Data, -a: A, x: ConstantFiber(A,a)) -> A:
  Family.index(A,Unit,A,constant(A),a,x)

def constant_same(-A: Data, -a: A, +x: ConstantFiber(A,a), +y: ConstantFiber(A,a)) -> {constant_index(A,a,x) == constant_index(A,a,y) : A}:
  Equal.trans(A,constant_index(A,a,x),a,constant_index(A,a,y),ownership(A,Unit,A,constant(A),a,x),
    Equal.sym(A,constant_index(A,a,y),a,ownership(A,Unit,A,constant(A),a,y)))

def constant_relation(-A: Data, -a: A, -b: A) -> Iso.Code<ConstantFiber(A,a),ConstantFiber(A,b)>:
  Iso.Code{x => y => Unit}

def constant_related(-A: Data, -a: A, -b: A, +x: ConstantFiber(A,a), +y: ConstantFiber(A,b)) ->
    Iso.Rel<Unit,Unit,ConstantFiber(A,a),ConstantFiber(A,b),Fiber.span(A,Unit,A,constant(A),a),Fiber.span(A,Unit,A,constant(A),b),constant_relation(A,a,b),x,y>:
  Iso.Rel{Iso.Witness{Unit{}},Ends.Ends{{==},{==}}}

# [proof->req~predicate-key~1]
def constant_bags(-A: Data, +a: A, +b: A) -> Bag.BagEquiv(A,Unit,A,A,A,A,constant(A),constant(A),Fn.identity(A),Fn.identity(A),a,b):
  Iso.Iso{constant_relation(A,a,b),
    x => y => (Family.Fiber{b,{==}},(Family.Fiber{b,{==}},
      (constant_related(A,a,b,x,Family.Fiber{b,{==}}),constant_related(A,a,b,y,Family.Fiber{b,{==}})))),
    x => y => (Family.Fiber{a,{==}},(Family.Fiber{a,{==}},
      (constant_related(A,a,b,Family.Fiber{a,{==}},x),constant_related(A,a,b,Family.Fiber{a,{==}},y)))),
    x => x2 => y => y2 => same => first => second => constant_same(A,b,y,y2),
    x => x2 => y => y2 => same => first => second => constant_same(A,a,x,x2)}

def BoolUnits(i: Bool) -> Data:
  Unit

def BoolBools(i: Bool) -> Data:
  Bool

def constant_members() -> Members.Code<Bool,Bool,BoolUnits,BoolBools,BoolBools>:
  Members.Code{i => h => h,i => h => Unit{},i => h => h}

def constant_valid() -> Members.Valid(Bool,Bool,BoolUnits,BoolBools,BoolBools,constant_members()):
  i => ((Fn.realize_identity(Bool),h => (Unit{},{==})),
    (Fn.realize_identity(Bool),x => y => same => Ends.Ends{same,{==}}))

def equal_tuple() -> Meaning.AllBags(Bool,Bool,BoolUnits,BoolBools,BoolBools,constant_members(),False{},True{}):
  i => constant_bags(Bool,False{},True{})

# [proof->req~predicate-key~1]
def equal_tuple_rejected(key: Meaning.KeyLaw(Bool,Bool,BoolUnits,BoolBools,BoolBools,constant_members())) -> Empty:
  Logic.false_true(key(False{},True{},equal_tuple()))

def NoUnits(i: Empty) -> Data:
  Unit

def NoLinks(i: Empty) -> Data:
  Empty

def void(-A: Data, h: Empty) -> A:
  match h:

def zero_members(-A: Data) -> Members.Code<Empty,A,NoUnits,NoLinks,NoLinks>:
  Members.Code{i => h => void(A,h),i => h => Unit{},i => h => h}

def zero_unit() -> Meaning.KeyLaw(Empty,Unit,NoUnits,NoLinks,NoLinks,zero_members(Unit)):
  Meaning.zero_of_subsingleton(Unit,NoUnits,NoLinks,NoLinks,zero_members(Unit),Support.unit_equal)

def zero_empty() -> Meaning.KeyLaw(Empty,Empty,NoUnits,NoLinks,NoLinks,zero_members(Empty)):
  Meaning.zero_of_subsingleton(Empty,NoUnits,NoLinks,NoLinks,zero_members(Empty),a => b => void({a == b : Empty},a))

def zero_bool_rejected(key: Meaning.KeyLaw(Empty,Bool,NoUnits,NoLinks,NoLinks,zero_members(Bool))) -> Empty:
  Logic.false_true(Meaning.zero_to_subsingleton(Bool,NoUnits,NoLinks,NoLinks,zero_members(Bool),key)(False{},True{}))

# An infinite source with a distinct target for each source is a key.
def Nats(i: Unit) -> Data:
  Nat

def natural() -> Raw.Code<Nat,Nat,Nat>:
  Raw.Code{Fn.identity(Nat),Fn.identity(Nat)}

def natural_members() -> Members.Code<Unit,Nat,Nats,Nats,Nats>:
  Members.Code{i => h => h,i => h => h,i => h => h}

def natural_respects(+x: Nat, +y: Nat, +same: {x == y : Nat}) -> Ends.Ends<Nat,Nat,Nat,Nat,natural(),natural(),x,y>:
  Ends.Ends{same,same}

def natural_valid() -> Members.Valid(Unit,Nat,Nats,Nats,Nats,natural_members()):
  i => ((Fn.realize_identity(Nat),Fn.realize_identity(Nat)),
    (Fn.realize_identity(Nat),x => y => same => natural_respects(x,y,same)))

def NaturalFiber(-n: Nat) -> Data:
  Family.Fiber<Nat,Nat,Nat,natural(),n>

def natural_finish(+a: Nat, +b: Nat, +relation: Iso.Code<NaturalFiber(a),NaturalFiber(b)>,
    +y: NaturalFiber(b), relation_at: Iso.Rel<Unit,Nat,NaturalFiber(a),NaturalFiber(b),Fiber.span(Nat,Nat,Nat,natural(),a),Fiber.span(Nat,Nat,Nat,natural(),b),relation,Family.Fiber{a,{==}},y>) -> {a == b : Nat}:
  Equal.trans(Nat,a,Family.index(Nat,Nat,Nat,natural(),b,y),b,
    Lift.target_ends(Unit,Nat,NaturalFiber(a),NaturalFiber(b),Fiber.span(Nat,Nat,Nat,natural(),a),Fiber.span(Nat,Nat,Nat,natural(),b),Family.Fiber{a,{==}},y,
      Iso.endpoints(Unit,Nat,NaturalFiber(a),NaturalFiber(b),Fiber.span(Nat,Nat,Nat,natural(),a),Fiber.span(Nat,Nat,Nat,natural(),b),relation,Family.Fiber{a,{==}},y,relation_at)),
    ownership(Nat,Nat,Nat,natural(),b,y))

def natural_result(+a: Nat, +b: Nat, +relation: Iso.Code<NaturalFiber(a),NaturalFiber(b)>,
    result: Iso.ForwardAt(Unit,Nat,NaturalFiber(a),NaturalFiber(b),Fiber.span(Nat,Nat,Nat,natural(),a),Fiber.span(Nat,Nat,Nat,natural(),b),relation,Family.Fiber{a,{==}})) -> {a == b : Nat}:
  match result:
    case (y,related):
      natural_finish(a,b,relation,y,related)

def natural_key_at(+a: Nat, +b: Nat,
    e: Bag.BagEquiv(Nat,Nat,Nat,Nat,Nat,Nat,natural(),natural(),Fn.identity(Nat),Fn.identity(Nat),a,b)) -> {a == b : Nat}:
  match e:
    case Iso.Iso{relation,forth,back,out,into}:
      natural_result(a,b,relation,Iso.lift_forward(Unit,Nat,NaturalFiber(a),NaturalFiber(b),
        Fiber.span(Nat,Nat,Nat,natural(),a),Fiber.span(Nat,Nat,Nat,natural(),b),relation,forth,Family.Fiber{a,{==}}))

# [proof->req~predicate-key~1]
def natural_key() -> Meaning.KeyLaw(Unit,Nat,Nats,Nats,Nats,natural_members()):
  a => b => bags => natural_key_at(a,b,bags(Unit{}))

def transported_natural_key() -> Meaning.KeyLaw(Unit,Nat,Nats,Nats,Nats,natural_members()):
  Transport.key_forward(Unit,Nat,Nats,Nats,Nats,Nats,Nats,natural_members(),natural_members(),
    Transport.refl(Unit,Nat,Nats,Nats,Nats,natural_members()),natural_key())

# A key on a singleton source needs no outgoing links or totality assumption.
def EmptyLinks(i: Unit) -> Data:
  Empty

def empty_span() -> Raw.Code<Unit,Unit,Empty>:
  Raw.Code{Fn.Code{h => Unit{}},Fn.Code{h => Unit{}}}

def empty_members() -> Members.Code<Unit,Unit,Units,EmptyLinks,EmptyLinks>:
  Members.Code{i => h => Unit{},i => h => Unit{},i => h => h}

def empty_key() -> Meaning.KeyLaw(Unit,Unit,Units,EmptyLinks,EmptyLinks,empty_members()):
  Meaning.of_subsingleton(Unit,Unit,Units,EmptyLinks,EmptyLinks,empty_members(),Support.unit_equal)

def empty_bags() -> Bag.BagEquiv(Unit,Unit,Empty,Empty,Empty,Empty,empty_span(),empty_span(),Fn.identity(Empty),Fn.identity(Empty),Unit{},Unit{}):
  Bag.refl(Unit,Unit,Empty,Empty,empty_span(),Fn.identity(Empty),Unit{})

def empty_missing(red: Raw.Red(Unit,Unit,Empty,empty_span(),Unit{},Unit{})) -> Empty:
  match red:
    case (h,ends):
      h

# Observations run actual lifted fiber actions and then observe semantic keys.
def read_bag(-A: Data, -B: Data, -H: Data, -K: Data, -q: Raw.Code<A,B,H>, -r: Raw.Code<A,B,K>, -a: A, -b: A,
    -relation: Iso.Code<Family.Fiber<A,B,H,q,a>,Family.Fiber<A,B,K,r,b>>, -x: Family.Fiber<A,B,H,q,a>,
    result: Iso.ForwardAt(Unit,B,Family.Fiber<A,B,H,q,a>,Family.Fiber<A,B,K,r,b>,Fiber.span(A,B,H,q,a),Fiber.span(A,B,K,r,b),relation,x)) -> Family.Fiber<A,B,K,r,b>:
  match result:
    case (y,related):
      y

def observe_bag(-A: Data, -B: Data, -H: Data, -K: Data, -I: Data, -J: Data,
    +q: Raw.Code<A,B,H>, +r: Raw.Code<A,B,K>, +fi: Fn.Code<H,I>, +gi: Fn.Code<K,J>, -a: A, -b: A,
    e: Bag.BagEquiv(A,B,H,K,I,J,q,r,fi,gi,a,b), +x: Family.Fiber<A,B,H,q,a>) -> Family.Fiber<A,B,K,r,b>:
  read_bag(A,B,H,K,q,r,a,b,
    Iso.code(Unit,B,Family.Fiber<A,B,H,q,a>,Family.Fiber<A,B,K,r,b>,I,J,Fiber.span(A,B,H,q,a),Fiber.span(A,B,K,r,b),Fiber.key(A,B,H,I,q,fi,a),Fiber.key(A,B,K,J,r,gi,b),e),x,
    Iso.forward(Unit,B,Family.Fiber<A,B,H,q,a>,Family.Fiber<A,B,K,r,b>,I,J,Fiber.span(A,B,H,q,a),Fiber.span(A,B,K,r,b),Fiber.key(A,B,H,I,q,fi,a),Fiber.key(A,B,K,J,r,gi,b),e,x))

def lifted_copy(+a: Bool) -> Bag.BagEquiv(Bool,Unit,Link,Link,Link,Link,span(),span(),keys(candidate_copy(False{}),candidate_copy(True{})),keys(candidate_copy(False{}),candidate_copy(True{})),a,a):
  Lift.lift(Bool,Unit,Link,Link,Link,Link,span(),span(),keys(candidate_copy(False{}),candidate_copy(True{})),keys(candidate_copy(False{}),candidate_copy(True{})),a,
    Iso.refl(Bool,Unit,Link,Link,span(),keys(candidate_copy(False{}),candidate_copy(True{}))))

def observe_key(+a: Bool, +x: Owned(a)) -> Link:
  Fn.observe(Owned(a),Link,Fiber.key(Bool,Unit,Link,Link,span(),keys(candidate_copy(False{}),candidate_copy(True{})),a),x,
    h => (value(candidate_copy(False{}),candidate_copy(True{}),index(a,h)),{==}))

def candidate_image(+copy: Bool) -> Link:
  observe_key(True{},observe_bag(Bool,Unit,Link,Link,Link,Link,span(),span(),keys(candidate_copy(False{}),candidate_copy(True{})),keys(candidate_copy(False{}),candidate_copy(True{})),True{},True{},lifted_copy(True{}),extra(copy)))

def first_image() -> Link:
  observe_key(False{},observe_bag(Bool,Unit,Link,Link,Link,Link,span(),span(),keys(candidate_copy(False{}),candidate_copy(True{})),keys(candidate_copy(False{}),candidate_copy(True{})),False{},False{},lifted_copy(False{}),first()))

def constant_image() -> Bool:
  constant_index(Bool,True{},observe_bag(Bool,Unit,Bool,Bool,Bool,Bool,constant(Bool),constant(Bool),Fn.identity(Bool),Fn.identity(Bool),False{},True{},constant_bags(Bool,False{},True{}),Family.Fiber{False{},{==}}))

def natural_image(+n: Nat) -> Nat:
  Family.index(Nat,Nat,Nat,natural(),n,
    observe_bag(Nat,Nat,Nat,Nat,Nat,Nat,natural(),natural(),Fn.identity(Nat),Fn.identity(Nat),n,n,
      Lift.lift(Nat,Nat,Nat,Nat,Nat,Nat,natural(),natural(),Fn.identity(Nat),Fn.identity(Nat),n,
        Iso.refl(Nat,Nat,Nat,Nat,natural(),Fn.identity(Nat))),Family.Fiber{n,{==}}))

def link_tag(h: Link) -> Nat:
  match h:
    case FirstCopy{}:
      0n
    case ExtraCopy{b}:
      match b:
        case False{}:
          1n
        case True{}:
          2n

def main() -> List<&2,Nat>:
  [link_tag(candidate_image(False{})),link_tag(candidate_image(True{})),link_tag(first_image()),
   Logic.bool_tag(constant_image()),natural_image(5n)]
