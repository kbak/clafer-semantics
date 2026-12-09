import Base
import ../../DPGraph/signature/Index.bend as Index

# An affine indexed conjunction: one selected component is returned live.
# [impl->req~predicate-key~1]
def Branch(P: Type, Q: Type, i: Index.At(2n)) -> Type:
  match i:
    case Index.ZeroIndex{}: P
    case Index.NextIndex{j}: Q

# [impl->req~predicate-key~1]
def Select(-P: Type, -Q: Type) -> Type:
  @+i: Index.At(2n) -> Branch(P,Q,i)

def choose(-P: Type, -Q: Type, +i: Index.At(2n), first: P, second: Q) -> Branch(P,Q,i):
  match i:
    case Index.ZeroIndex{}: first
    case Index.NextIndex{j}: second

# [proof->req~predicate-key~1]
def of_pair(-P: Type, -Q: Type, first: P, second: Q) -> Select(P,Q):
  i => choose(P,Q,i,first,second)

def map_at(-P: Type, -Q: Type, -P2: Type, -Q2: Type, +i: Index.At(2n),
    first: P -> P2, second: Q -> Q2, value: Branch(P,Q,i)) -> Branch(P2,Q2,i):
  match i:
    case Index.ZeroIndex{}: first(value)
    case Index.NextIndex{j}: second(value)

# [proof->req~predicate-key~1]
def map(-P: Type, -Q: Type, -P2: Type, -Q2: Type,
    first: P -> P2, second: Q -> Q2, values: Select(P,Q)) -> Select(P2,Q2):
  i => map_at(P,Q,P2,Q2,i,first,second,values(i))
