import Base
import ../semantic/Function.bend as Fn
import ../span/Span.bend as Raw
import ../admitted/Span.bend as Ends
import ../admitted/Pair.bend as Pair
import ../support/Core.bend as Key
import ../family/Family.bend as Family
import ../bagkeys/Fiber.bend as Fiber
import ../predicates/Unary.bend as Unary
import ../signature/Index.bend as Index
import ../signature/Vocabulary.bend as Vocabulary
import ../isomorphism/Iso.bend as Iso
import ../multiplicity/Finite.bend as Finite
import ../multiplicity/Batch.bend as Batch
import ../multiplicity/BatchedIso.bend as BatchedIso
import ../multiplicity/Embedding.bend as Embedding
import ../multiplicity/Meaning.bend as Meaning
import ../multiplicity/Fixture.bend as BoundsFixture
import ./CompositeFiber.bend as Composite
import ./Image.bend as Image
import ./Join.bend as Join

# Two original incoming links, followed by one actual dereference link.
def q() -> Raw.Code<Unit,Unit,Index.At(2n)>:
  Raw.Code{Fn.Code{x => Unit{}},Fn.Code{x => Unit{}}}

def r() -> Raw.Code<Unit,Unit,Unit>:
  Raw.Code{Fn.identity(Unit),Fn.identity(Unit)}

def Head() -> Data:
  Key.Pullback<Unit,Unit,Unit,Index.At(2n),Unit,q(),r()>

def composed() -> Raw.Code<Unit,Unit,Head()>:
  Key.composition(Unit,Unit,Unit,Index.At(2n),Unit,q(),r())

def Left() -> Data:
  Family.Fiber<Unit,Unit,Head(),composed(),Unit{}>

def Right() -> Data:
  Family.Fiber<Unit,Unit,Index.At(2n),q(),Unit{}>

def relation() -> Iso.Code<Left(),Right()>:
  Composite.relation(Unit,Unit,Unit,Index.At(2n),Unit,q(),r(),Unit{})

def extend(y: Right()) -> Left():
  match y:
    case Family.Fiber{h,owned}:
      Family.Fiber{Key.Pullback{h,Unit{},{==}},{==}}

def extend_related(+y: Right()) -> Iso.Rel<Unit,Unit,Left(),Right(),Embedding.point(Left()),Embedding.point(Right()),relation(),extend(y),y>:
  match y:
    case Family.Fiber{h,owned}:
      Iso.Rel{Iso.Witness{{==}},Ends.Ends{{==},{==}}}

def extensions(n: Nat, ys: Finite.Vec(Right(),n)) -> Finite.Vec(Left(),n):
  match n:
    case 0n:
      Unit{}
    case 1n+p:
      match ys:
        case Finite.Cell{y,yt}:
          Finite.Cell{extend(y),extensions(p,yt)}

def related(+n: Nat, +ys: Finite.Vec(Right(),n)) -> Batch.Related(Unit,Unit,Left(),Right(),Embedding.point(Left()),Embedding.point(Right()),relation(),n,extensions(n,ys),ys):
  match n:
    case 0n:
      Unit{}
    case 1n+p:
      match ys:
        case Finite.Cell{y,yt}:
          Finite.Cell{extend_related(y),related(p,yt)}

def extensions_at(+a: Unit) -> Batch.Back(Unit,Unit,Family.Fiber<Unit,Unit,Head(),composed(),a>,Family.Fiber<Unit,Unit,Index.At(2n),q(),a>,Embedding.point(Family.Fiber<Unit,Unit,Head(),composed(),a>),Embedding.point(Family.Fiber<Unit,Unit,Index.At(2n),q(),a>),Composite.relation(Unit,Unit,Unit,Index.At(2n),Unit,q(),r(),a)):
  match a:
    case Unit{}:
      n => ys => (extensions(n,ys),related(n,ys))

# [proof->req~reusable-span-laws~1]
def functional() -> Composite.Functional<Unit,Unit,Unit,Index.At(2n),Unit,Unit,q(),r(),Fn.identity(Unit)>:
  Composite.Functional{a => (a,{==}),x => y => same => same,extensions_at}

def respect() -> Key.Respect(Unit,Unit,Index.At(2n),Index.At(2n),q(),Fn.identity(Index.At(2n))):
  x => y => same => Ends.Ends{{==},{==}}

# [proof->req~reusable-span-laws~1]
def exact_two() -> Meaning.TargetMultiplicity(Unit,Unit,Head(),Pair.LinkPair<Index.At(2n),Unit>,composed(),Key.pullback_key(Unit,Unit,Unit,Index.At(2n),Unit,Index.At(2n),Unit,q(),r(),Fn.identity(Index.At(2n)),Fn.identity(Unit)),Vocabulary.Range{2n,Vocabulary.Finite{2n}}):
  Composite.multiplicity_backward(Unit,Unit,Unit,Index.At(2n),Unit,Index.At(2n),Unit,q(),r(),Fn.identity(Index.At(2n)),Fn.identity(Unit),Vocabulary.Range{2n,Vocabulary.Finite{2n}},respect(),respect(),functional(),functional(),BoundsFixture.exact_finite(2n))

# [proof->req~reusable-span-laws~1]
def first_action(+h: Index.At(2n)) -> {Family.index(Unit,Unit,Index.At(2n),q(),Unit{},Composite.project(Unit,Unit,Unit,Index.At(2n),Unit,q(),r(),Unit{},Family.Fiber{Key.Pullback{h,Unit{},{==}},{==}})) == h : Index.At(2n)}:
  {==}

def left_key() -> Fn.Code<Left(),Pair.LinkPair<Index.At(2n),Unit>>:
  Fiber.key(Unit,Unit,Head(),Pair.LinkPair<Index.At(2n),Unit>,composed(),Key.pullback_key(Unit,Unit,Unit,Index.At(2n),Unit,Index.At(2n),Unit,q(),r(),Fn.identity(Index.At(2n)),Fn.identity(Unit)),Unit{})

def right_key() -> Fn.Code<Right(),Index.At(2n)>:
  Fiber.key(Unit,Unit,Index.At(2n),Index.At(2n),q(),Fn.identity(Index.At(2n)),Unit{})

def sample() -> Left():
  Family.Fiber{Key.Pullback{Index.next(1n,Index.zero(0n)),Unit{},{==}},{==}}

def read_batch(-code: Iso.Code<Left(),Right()>, result: Batch.ForwardAt(Unit,Unit,Left(),Right(),Embedding.point(Left()),Embedding.point(Right()),code,1n,Finite.Cell{sample(),Unit{}})) -> Nat:
  match result:
    case (Finite.Cell{y,rest},rels):
      Index.value(2n,Family.index(Unit,Unit,Index.At(2n),q(),Unit{},y))

def observe_iso(e: BatchedIso.Iso<Unit,Unit,Left(),Right(),Pair.LinkPair<Index.At(2n),Unit>,Index.At(2n),Embedding.point(Left()),Embedding.point(Right()),left_key(),right_key()>) -> Nat:
  match e:
    case BatchedIso.Iso{code,forth,back,out,into}:
      read_batch(code,forth(1n,Finite.Cell{sample(),Unit{}}))

def observation() -> Nat:
  observe_iso(Composite.lift(Unit,Unit,Unit,Index.At(2n),Unit,Index.At(2n),Unit,q(),r(),Fn.identity(Index.At(2n)),Fn.identity(Unit),Unit{},respect(),functional()))

# Two-by-two paths remain four different pairs before existential reduction.
def branching_right() -> Raw.Code<Unit,Bool,Bool>:
  Raw.Code{Fn.Code{x => Unit{}},Fn.Code{x => True{}}}

def embed() -> Fn.Code<Unit,Bool>:
  Fn.Code{x => False{}}

def unit_equal(x: Unit, y: Unit) -> {x == y : Unit}:
  match x y:
    case Unit{} Unit{}:
      {==}

# [proof->req~reusable-span-laws~1]
def joined(+h: Index.At(2n), +k: Bool) -> Image.Relation(Bool,Unit,Bool,Key.Pullback<Unit,Unit,Bool,Index.At(2n),Bool,q(),branching_right()>,Key.composition(Unit,Unit,Bool,Index.At(2n),Bool,q(),branching_right()),embed(),Fn.identity(Bool),False{},True{}):
  Join.forward(Bool,Unit,Unit,Bool,Index.At(2n),Bool,q(),branching_right(),embed(),embed(),Fn.identity(Bool),x => y => eq => unit_equal(x,y),False{},True{},
    (False{},(Image.Traversal{h,Unit{},Unit{},{==},{==},{==},{==}},Image.Traversal{k,Unit{},True{},{==},{==},{==},{==}})))

def traversed(-U: Data, -A: Data, -B: Data, -H: Data, -q: Raw.Code<A,B,H>, -fa: Fn.Code<A,U>, -fb: Fn.Code<B,U>, -x: U, -y: U,
    path: Image.Traversal<U,A,B,H,q,fa,fb,x,y>) -> H:
  match path:
    case Image.Traversal{h,a,b,hs,ht,from,to}:
      h

def joined_support(+h: Index.At(2n), +k: Bool) -> Key.Pullback<Unit,Unit,Bool,Index.At(2n),Bool,q(),branching_right()>:
  traversed(Bool,Unit,Bool,Key.Pullback<Unit,Unit,Bool,Index.At(2n),Bool,q(),branching_right()>,Key.composition(Unit,Unit,Bool,Index.At(2n),Bool,q(),branching_right()),embed(),Fn.identity(Bool),False{},True{},joined(h,k))

# [proof->req~reusable-span-laws~1]
def joined_first(+h: Index.At(2n), +k: Bool) -> {Key.first(Unit,Unit,Bool,Index.At(2n),Bool,q(),branching_right(),joined_support(h,k)) == h : Index.At(2n)}:
  {==}

# [proof->req~reusable-span-laws~1]
def joined_second(+h: Index.At(2n), +k: Bool) -> {Key.second(Unit,Unit,Bool,Index.At(2n),Bool,q(),branching_right(),joined_support(h,k)) == k : Bool}:
  {==}

def bool_value(b: Bool) -> Nat:
  match b:
    case False{}:
      0n
    case True{}:
      1n

def path_observation(path: Key.Pullback<Unit,Unit,Bool,Index.At(2n),Bool,q(),branching_right()>) -> Nat:
  match path:
    case Key.Pullback{h,k,matching}:
      Nat.add(Nat.add(Index.value(2n,h),Index.value(2n,h)),bool_value(k))
