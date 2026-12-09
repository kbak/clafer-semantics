import Base
import ../semantic/Function.bend as Fn
import ../signature/Index.bend as Index
import ../signature/Vocabulary.bend as Vocabulary
import ../span/Span.bend as Raw
import ../family/Family.bend as Family
import ../bagkeys/Fiber.bend as Fiber
import ../admitted/Span.bend as Ends
import ../isomorphism/Iso.bend as Iso
import ../multiplicity/Finite.bend as Finite
import ../multiplicity/Batch.bend as Batch
import ../multiplicity/Embedding.bend as Embedding
import ../multiplicity/BatchedIso.bend as Batched
import ../multiplicity/Range.bend as Range
import ./FiniteOrder.bend as Order
import ./FiniteEmbedding.bend as FiniteEmbedding
import ./FiniteCount.bend as Count

def constant(-H: Data) -> Fn.Code<H,Unit>:
  Fn.Code{x => Unit{}}

def relation(-H: Data) -> Iso.Code<H,Index.At(1n)>:
  Iso.Code{x => y => Unit}

def ones(+n: Nat) -> Finite.Vec(Index.At(1n),n):
  match n:
    case 0n:
      Unit{}
    case 1n+p:
      Finite.Cell{Index.zero(0n),ones(p)}

def repeats(-H: Data, +chosen: H, +n: Nat) -> Finite.Vec(H,n):
  match n:
    case 0n:
      Unit{}
    case 1n+p:
      Finite.Cell{chosen,repeats(H,chosen,p)}

def related(-H: Data, +n: Nat, +xs: Finite.Vec(H,n), +ys: Finite.Vec(Index.At(1n),n)) ->
    Batch.Related(Unit,Unit,H,Index.At(1n),Embedding.point(H),Embedding.point(Index.At(1n)),relation(H),n,xs,ys):
  match n:
    case 0n:
      Unit{}
    case 1n+p:
      match xs ys:
        case Finite.Cell{x,xt} Finite.Cell{y,yt}:
          Finite.Cell{Iso.Rel{Iso.Witness{Unit{}},Ends.Ends{{==},{==}}},related(H,p,xt,yt)}

def one_equal(+x: Index.At(1n), +y: Index.At(1n)) -> {x == y : Index.At(1n)}:
  match x:
    case Index.ZeroIndex{}:
      match y:
        case Index.ZeroIndex{}:
          {==}
        case Index.NextIndex{i}:
          Index.absurd({x == y : Index.At(1n)},i)
    case Index.NextIndex{i}:
      Index.absurd({x == y : Index.At(1n)},i)

# Arbitrarily many supports of one semantic key still have cardinality one.
# [proof->req~reusable-span-laws~1]
def singleton(-H: Data, +chosen: H) -> Count.Presentation(H,Unit,constant(H),1n):
  Batched.Iso{relation(H),
    n => xs => (ones(n),related(H,n,xs,ones(n))),
    n => ys => (repeats(H,chosen,n),related(H,n,repeats(H,chosen,n),ys)),
    x => x2 => y => y2 => same => first => second => one_equal(y,y2),
    x => x2 => y => y2 => same => first => second => {==}}

# Infinite ambient objects and repeated supports inside the counted source fiber.
def raw() -> Raw.Code<Nat,Nat,Bool>:
  Raw.Code{Fn.Code{x => 0n},Fn.Code{x => 5n}}

def key() -> Fn.Code<Bool,Unit>:
  constant(Bool)

def chosen() -> Family.Fiber<Nat,Nat,Bool,raw(),0n>:
  Family.Fiber{False{},{==}}

# [proof->req~reusable-span-laws~1]
def fiber_presentation() -> Count.Presentation(Family.Fiber<Nat,Nat,Bool,raw(),0n>,Unit,Fiber.key(Nat,Nat,Bool,Unit,raw(),key(),0n),1n):
  singleton(Family.Fiber<Nat,Nat,Bool,raw(),0n>,chosen())

# [proof->req~reusable-span-laws~1]
def fiber_exact() -> Range.InRange(Family.Fiber<Nat,Nat,Bool,raw(),0n>,Unit,Fiber.key(Nat,Nat,Bool,Unit,raw(),key(),0n),Vocabulary.Range{1n,Vocabulary.Finite{1n}}):
  Count.backward(Family.Fiber<Nat,Nat,Bool,raw(),0n>,Unit,Fiber.key(Nat,Nat,Bool,Unit,raw(),key(),0n),1n,Vocabulary.Range{1n,Vocabulary.Finite{1n}},fiber_presentation(),fiber_presentation(),Count.exact(1n))

# [proof->req~reusable-span-laws~1]
def fiber_count() -> Count.CountInRange(Vocabulary.Range{1n,Vocabulary.Finite{1n}},1n):
  Count.forward(Family.Fiber<Nat,Nat,Bool,raw(),0n>,Unit,Fiber.key(Nat,Nat,Bool,Unit,raw(),key(),0n),1n,Vocabulary.Range{1n,Vocabulary.Finite{1n}},fiber_presentation(),fiber_presentation(),fiber_exact())

# A local finite key image does not require finitely many raw supports.
# [proof->req~reusable-span-laws~1]
def infinite_supports() -> Range.InRange(Nat,Unit,constant(Nat),Vocabulary.Range{1n,Vocabulary.Finite{1n}}):
  Count.backward(Nat,Unit,constant(Nat),1n,Vocabulary.Range{1n,Vocabulary.Finite{1n}},singleton(Nat,0n),singleton(Nat,0n),Count.exact(1n))

# [proof->req~reusable-span-laws~1]
def empty() -> Range.InRange(Index.At(0n),Index.At(0n),Fn.identity(Index.At(0n)),Vocabulary.Range{0n,Vocabulary.Finite{0n}}):
  Count.index_backward(0n,Vocabulary.Range{0n,Vocabulary.Finite{0n}},Count.exact(0n))

# [proof->req~reusable-span-laws~1]
def finite() -> Range.InRange(Index.At(4n),Index.At(4n),Fn.identity(Index.At(4n)),Vocabulary.Range{2n,Vocabulary.Finite{9n}}):
  Count.index_backward(4n,Vocabulary.Range{2n,Vocabulary.Finite{9n}},(Unit{},Unit{}))

# [proof->req~reusable-span-laws~1]
def unbounded() -> Range.InRange(Index.At(4n),Index.At(4n),Fn.identity(Index.At(4n)),Vocabulary.Range{4n,Vocabulary.Unbounded{}}):
  Count.index_backward(4n,Vocabulary.Range{4n,Vocabulary.Unbounded{}},(Unit{},Unit{}))

# [proof->req~reusable-span-laws~1]
def lower_rejected(bounds: Range.InRange(Index.At(4n),Index.At(4n),Fn.identity(Index.At(4n)),Vocabulary.Range{5n,Vocabulary.Unbounded{}})) -> Empty:
  match bounds:
    case (lo,hi):
      FiniteEmbedding.to_le(5n,4n,lo)

# This rejects a non-successor size gap as well.
# [proof->req~reusable-span-laws~1]
def upper_rejected(bounds: Range.InRange(Index.At(5n),Index.At(5n),Fn.identity(Index.At(5n)),Vocabulary.Range{0n,Vocabulary.Finite{2n}})) -> Empty:
  match bounds:
    case (lo,hi):
      FiniteEmbedding.to_le(5n,2n,hi)

def read_index(-H: Data, +n: Nat, -code: Iso.Code<H,Index.At(n)>, -x: H,
                 result: Iso.ForwardAt(Unit,Unit,H,Index.At(n),Embedding.point(H),Embedding.point(Index.At(n)),code,x)) -> Nat:
  match result:
    case (y,rel):
      Index.value(n,y)

def upper_image(e: Embedding.Embedding<Index.At(4n),Index.At(9n),Index.At(4n),Index.At(9n),Fn.identity(Index.At(4n)),Fn.identity(Index.At(9n))>) -> Nat:
  read_index(Index.At(4n),9n,Embedding.code(Index.At(4n),Index.At(9n),Index.At(4n),Index.At(9n),Fn.identity(Index.At(4n)),Fn.identity(Index.At(9n)),e),Index.next(3n,Index.next(2n,Index.next(1n,Index.zero(0n)))),
    Embedding.forward(Index.At(4n),Index.At(9n),Index.At(4n),Index.At(9n),Fn.identity(Index.At(4n)),Fn.identity(Index.At(9n)),e,Index.next(3n,Index.next(2n,Index.next(1n,Index.zero(0n))))))

def finite_image(bounds: Range.InRange(Index.At(4n),Index.At(4n),Fn.identity(Index.At(4n)),Vocabulary.Range{2n,Vocabulary.Finite{9n}})) -> Nat:
  match bounds:
    case (lo,hi):
      upper_image(hi)

def infinite_image(e: Embedding.Embedding<Nat,Index.At(1n),Unit,Index.At(1n),constant(Nat),Fn.identity(Index.At(1n))>) -> Nat:
  read_index(Nat,1n,Embedding.code(Nat,Index.At(1n),Unit,Index.At(1n),constant(Nat),Fn.identity(Index.At(1n)),e),87n,
    Embedding.forward(Nat,Index.At(1n),Unit,Index.At(1n),constant(Nat),Fn.identity(Index.At(1n)),e,87n))

def infinite_observation(bounds: Range.InRange(Nat,Unit,constant(Nat),Vocabulary.Range{1n,Vocabulary.Finite{1n}})) -> Nat:
  match bounds:
    case (lo,hi):
      infinite_image(hi)

def main() -> List<Nat>:
  [finite_image(finite()),infinite_observation(infinite_supports())]
