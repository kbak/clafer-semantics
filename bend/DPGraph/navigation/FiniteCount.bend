import Base
import ../semantic/Function.bend as Fn
import ../span/Span.bend as Raw
import ../family/Family.bend as Family
import ../bagkeys/Fiber.bend as Fiber
import ../signature/Index.bend as Index
import ../signature/Vocabulary.bend as Vocabulary
import ../multiplicity/Embedding.bend as Embedding
import ../multiplicity/BatchedIso.bend as Iso
import ../multiplicity/Range.bend as Range
import ./FiniteOrder.bend as Order
import ./FiniteEmbedding.bend as FiniteEmbedding

# Counts refer to semantic keys; repeated supports of one key are not recounted.
# SoSyM Table 3/Appendix 1; finite specialization is local to this carrier.
# [impl->req~reusable-span-laws~1]
def CountUpper(n: Nat, upper: Vocabulary.Upper) -> Data:
  match upper:
    case Vocabulary.Finite{hi}:
      Order.LE(n,hi)
    case Vocabulary.Unbounded{}:
      Unit

# [impl->req~reusable-span-laws~1]
def CountInRange(range: Vocabulary.Range, n: Nat) -> Type:
  match range:
    case Vocabulary.Range{lo,hi}:
      Order.LE(lo,n) & CountUpper(n,hi)

# A local enumeration certifies an isomorphism of represented keys, not raw supports.
# Endpoints are forgotten only for cardinal counting. Arbitrary original endpoints,
# ambient carriers and all other fibers remain unrestricted.
# [impl->req~reusable-span-laws~1]
def Presentation(-H: Data, -I: Data, +key: Fn.Code<H,I>, +n: Nat) -> Type:
  Iso.Iso<Unit,Unit,H,Index.At(n),I,Index.At(n),Embedding.point(H),Embedding.point(Index.At(n)),key,Fn.identity(Index.At(n))>

def upper_forward(+n: Nat, +upper: Vocabulary.Upper,
                    bound: Range.Upper(Index.At(n),Index.At(n),Fn.identity(Index.At(n)),upper)) -> CountUpper(n,upper):
  match upper:
    case Vocabulary.Finite{hi}:
      FiniteEmbedding.to_le(n,hi,bound)
    case Vocabulary.Unbounded{}:
      Unit{}

def upper_backward(+n: Nat, +upper: Vocabulary.Upper, +bound: CountUpper(n,upper)) ->
    Range.Upper(Index.At(n),Index.At(n),Fn.identity(Index.At(n)),upper):
  match upper:
    case Vocabulary.Finite{hi}:
      FiniteEmbedding.of_le(n,hi,bound)
    case Vocabulary.Unbounded{}:
      Unit{}

# [proof->req~reusable-span-laws~1]
def index_forward(+n: Nat, +range: Vocabulary.Range,
                    bounds: Range.InRange(Index.At(n),Index.At(n),Fn.identity(Index.At(n)),range)) -> CountInRange(range,n):
  match range:
    case Vocabulary.Range{lo,hi}:
      match bounds:
        case (lower,upper):
          (FiniteEmbedding.to_le(lo,n,lower),upper_forward(n,hi,upper))

# [proof->req~reusable-span-laws~1]
def index_backward(+n: Nat, +range: Vocabulary.Range, bounds: CountInRange(range,n)) ->
    Range.InRange(Index.At(n),Index.At(n),Fn.identity(Index.At(n)),range):
  match range:
    case Vocabulary.Range{lo,hi}:
      match bounds:
        case (+lower,+upper):
          (FiniteEmbedding.of_le(lo,n,lower),upper_backward(n,hi,upper))

# The two copies discharge independent lower and upper transport operations.
# Their mathematical existence is exactly one local finite key presentation.
# [proof->req~reusable-span-laws~1]
def forward(-H: Data, -I: Data, +key: Fn.Code<H,I>, +n: Nat, +range: Vocabulary.Range,
              first: Presentation(H,I,key,n), second: Presentation(H,I,key,n),
              bounds: Range.InRange(H,I,key,range)) -> CountInRange(range,n):
  index_forward(n,range,Range.iso_forward(Unit,Unit,H,Index.At(n),I,Index.At(n),Embedding.point(H),Embedding.point(Index.At(n)),key,Fn.identity(Index.At(n)),range,first,second,bounds))

# [proof->req~reusable-span-laws~1]
def backward(-H: Data, -I: Data, +key: Fn.Code<H,I>, +n: Nat, +range: Vocabulary.Range,
               first: Presentation(H,I,key,n), second: Presentation(H,I,key,n),
               bounds: CountInRange(range,n)) -> Range.InRange(H,I,key,range):
  Range.iso_backward(Unit,Unit,H,Index.At(n),I,Index.At(n),Embedding.point(H),Embedding.point(Index.At(n)),key,Fn.identity(Index.At(n)),range,first,second,index_backward(n,range,bounds))

# Includes the empty fiber and an explicitly unbounded upper limit.
# [proof->req~reusable-span-laws~1]
def zero_unbounded(+n: Nat) -> CountInRange(Vocabulary.Range{0n,Vocabulary.Unbounded{}},n):
  (Unit{},Unit{})

# [proof->req~reusable-span-laws~1]
def exact(+n: Nat) -> CountInRange(Vocabulary.Range{n,Vocabulary.Finite{n}},n):
  (Order.refl(n),Order.refl(n))

# Specialize only the selected outgoing fiber; preserve its original link keys.
# [proof->req~reusable-span-laws~1]
def fiber_forward(-A: Data, -B: Data, -H: Data, -I: Data, +q: Raw.Code<A,B,H>, +key: Fn.Code<H,I>, -a: A, +n: Nat, +range: Vocabulary.Range,
                    first: Presentation(Family.Fiber<A,B,H,q,a>,I,Fiber.key(A,B,H,I,q,key,a),n),
                    second: Presentation(Family.Fiber<A,B,H,q,a>,I,Fiber.key(A,B,H,I,q,key,a),n),
                    bounds: Range.InRange(Family.Fiber<A,B,H,q,a>,I,Fiber.key(A,B,H,I,q,key,a),range)) -> CountInRange(range,n):
  forward(Family.Fiber<A,B,H,q,a>,I,Fiber.key(A,B,H,I,q,key,a),n,range,first,second,bounds)

# [proof->req~reusable-span-laws~1]
def fiber_backward(-A: Data, -B: Data, -H: Data, -I: Data, +q: Raw.Code<A,B,H>, +key: Fn.Code<H,I>, -a: A, +n: Nat, +range: Vocabulary.Range,
                     first: Presentation(Family.Fiber<A,B,H,q,a>,I,Fiber.key(A,B,H,I,q,key,a),n),
                     second: Presentation(Family.Fiber<A,B,H,q,a>,I,Fiber.key(A,B,H,I,q,key,a),n), bounds: CountInRange(range,n)) ->
    Range.InRange(Family.Fiber<A,B,H,q,a>,I,Fiber.key(A,B,H,I,q,key,a),range):
  backward(Family.Fiber<A,B,H,q,a>,I,Fiber.key(A,B,H,I,q,key,a),n,range,first,second,bounds)
