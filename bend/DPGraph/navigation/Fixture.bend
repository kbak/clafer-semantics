import Base
import ../semantic/Fixture.bend as Logic
import ../semantic/Function.bend as Fn
import ../span/Span.bend as Raw
import ../support/Core.bend as Key
import ../predicates/Unary.bend as Unary
import ../family/Family.bend as Family
import ../inclusion/Ambient.bend as Ambient
import ../functionalkeys/Function.bend as Function
import ../multiplicity/Meaning.bend as Meaning
import ./One.bend as One
import ./OneSpan.bend as OneSpan
import ./Image.bend as Image
import ./Join.bend as Join
import ./Unique.bend as Unique
import ./Singleton.bend as Singleton
import ./Candidate.bend as Candidate
import ./FiniteFixture.bend as FiniteFixture
import ./CompositeFixture.bend as CompositeFixture
import ../signature/Index.bend as Index

# Two distinct original links reach the same ambient target.
def parallel() -> Raw.Code<Unit,Bool,Bool>:
  Raw.Code{Fn.Code{x => Unit{}},Fn.Code{x => True{}}}

def source() -> Fn.Code<Unit,Bool>:
  Fn.Code{x => False{}}

def image(-y: Bool) -> Type:
  Image.NavigationImage<Bool,Unit,Bool,Bool,parallel(),source(),Fn.identity(Bool),Image.Singleton(Bool,False{}),y>

# [proof->req~reusable-span-laws~1]
def repeated(+link: Bool) -> image(True{}):
  Image.NavigationImage{False{},Image.Traversal{link,Unit{},True{},{==},{==},{==},{==}},{==}}

# [proof->req~reusable-span-laws~1]
def image_target(-y: Bool, value: image(y)) -> {True{} == y : Bool}:
  match value:
    case Image.NavigationImage{x,Image.Traversal{h,a,b,hs,ht,from,to},member}:
      Equal.trans(Bool,True{},b,y,ht,to)

# Unique reduced values do not erase the two original semantic identities.
# [proof->req~reusable-span-laws~1]
def parallel_not_single(single: Unary.SingleValued(Unit,Bool,Bool,Bool,parallel(),Fn.identity(Bool))) -> Empty:
  Logic.false_true(single(False{},True{},{==}))

# [proof->req~reusable-span-laws~1]
def parallel_not_one(one: Meaning.TargetMultiplicity(Unit,Bool,Bool,Bool,parallel(),Fn.identity(Bool),One.range())) -> Empty:
  parallel_not_single(OneSpan.to_single(Unit,Bool,Bool,Bool,parallel(),Fn.identity(Bool),h => (Unit{},{==}),one))

def same_targets(-a: Unit, -b: Bool, -c: Bool, first: Raw.Red(Unit,Bool,Bool,parallel(),a,b), second: Raw.Red(Unit,Bool,Bool,parallel(),a,c)) -> {b == c : Bool}:
  match first:
    case (h,(hs,ht)):
      match second:
        case (k,(ks,kt)):
          Equal.trans(Bool,b,True{},c,Equal.sym(Bool,True{},b,ht),kt)

# [proof->req~reusable-span-laws~1]
def unique_at(+a: Unit) -> Unique.At<Unit,Bool,Bool,parallel(),a>:
  match a:
    case Unit{}:
      Unique.At{True{},(False{},({==},{==})),b => c => first => second => same_targets(a,b,c,first,second)}

def unique_values() -> Unique.Meaning(Unit,Bool,Bool,parallel()):
  unique_at

# Without source-single-valuedness, a singleton source can navigate to two values.
def branching() -> Raw.Code<Unit,Bool,Bool>:
  Raw.Code{Fn.Code{x => Unit{}},Fn.identity(Bool)}

# [proof->req~reusable-span-laws~1]
def branching_image(+b: Bool) -> Image.NavigationImage<Bool,Unit,Bool,Bool,branching(),source(),Fn.identity(Bool),Image.Singleton(Bool,False{}),b>:
  Image.NavigationImage{False{},Image.Traversal{b,Unit{},b,{==},{==},{==},{==}},{==}}

# [proof->req~reusable-span-laws~1]
def branching_not_singleton(claim: @+y: Bool -> Image.NavigationImage<Bool,Unit,Bool,Bool,branching(),source(),Fn.identity(Bool),Image.Singleton(Bool,False{}),y> -> {y == False{} : Bool}) -> Empty:
  Logic.false_true(Equal.sym(Bool,True{},False{},claim(True{},branching_image(True{}))))

def empty_span() -> Raw.Code<Unit,Bool,Empty>:
  Raw.Code{Fn.Code{x => Logic.absurd(Unit,x)},Fn.Code{x => Logic.absurd(Bool,x)}}

def empty_path(-q: Raw.Code<Unit,Bool,Empty>, -fa: Fn.Code<Unit,Bool>, -fb: Fn.Code<Bool,Bool>, -x: Bool, -y: Bool,
    path: Image.Traversal<Bool,Unit,Bool,Empty,q,fa,fb,x,y>) -> Empty:
  match path:
    case Image.Traversal{h,a,b,hs,ht,from,to}:
      h

# [proof->req~reusable-span-laws~1]
def empty_not_singleton(value: Singleton.SingletonImage<Bool,Unit,Bool,Empty,empty_span(),source(),Fn.identity(Bool),False{}>) -> Empty:
  match value:
    case Singleton.SingletonImage{target,path,forward,backward}:
      empty_path(empty_span(),source(),Fn.identity(Bool),False{},target,path)

def plus_five(n: Nat) -> Nat:
  5n+n

def nat_function() -> Singleton.SingletonImage<Nat,Nat,Nat,Nat,Function.span(Nat,Nat,Fn.Code{plus_five}),Fn.identity(Nat),Fn.identity(Nat),7n>:
  Singleton.function(Nat,Nat,Nat,Fn.Code{plus_five},Fn.identity(Nat),Fn.identity(Nat),7n,7n,{==},a => (plus_five(a),{==}),Fn.realize_identity(Nat),a => b => eq => eq)

# [proof->req~reusable-span-laws~1]
def nat_one() -> Singleton.SingletonImage<Nat,Nat,Nat,Nat,Function.span(Nat,Nat,Fn.Code{plus_five}),Fn.identity(Nat),Fn.identity(Nat),7n>:
  Singleton.one(Nat,Nat,Nat,Nat,Nat,Function.span(Nat,Nat,Fn.Code{plus_five}),Fn.identity(Nat),Fn.identity(Nat),Fn.identity(Nat),7n,7n,{==},Fn.realize_identity(Nat),a => (plus_five(a),{==}),Fn.realize_identity(Nat),
    OneSpan.function_one(Nat,Nat,Fn.Code{plus_five}),OneSpan.function_one(Nat,Nat,Fn.Code{plus_five}),i => j => eq => Function.respect(Nat,Nat,Fn.Code{plus_five},i,j,eq),i => j => eq => eq)

def target_observation(value: Singleton.SingletonImage<Nat,Nat,Nat,Nat,Function.span(Nat,Nat,Fn.Code{plus_five}),Fn.identity(Nat),Fn.identity(Nat),7n>) -> Nat:
  match value:
    case Singleton.SingletonImage{target,path,forward,backward}:
      target

def bool_value(value: Bool) -> Nat:
  match value:
    case False{}:
      0n
    case True{}:
      1n

def main() -> List<&2,Nat>:
  [bool_value(Candidate.check(True{})),bool_value(Candidate.check(False{})),target_observation(nat_function()),CompositeFixture.observation(),CompositeFixture.path_observation(CompositeFixture.joined_support(Index.next(1n,Index.zero(0n)),True{})),FiniteFixture.finite_image(FiniteFixture.finite()),FiniteFixture.infinite_observation(FiniteFixture.infinite_supports())]
