import Base
import ../../DPGraph/signature/Index.bend as Index

# Ordinary finite occurrence membership is independent of the ordinal lookup.
def Member(-A: Data,-x: A,xs: List<&2,A>) -> Type:
  match xs:
    case []: Empty
    case y <> rest: Either<{x == y : A},Member(A,x,rest)>

def All(-A: Data,-P: A -> Type,xs: List<&2,A>) -> Type:
  match xs:
    case []: Unit
    case x <> rest: P(x) & All(A,P,rest)

def Nodup(-A: Data,xs: List<&2,A>) -> Type:
  match xs:
    case []: Unit
    case x <> rest: (Member(A,x,rest) -> Empty) & Nodup(A,rest)

def At(-A: Data,xs: List<&2,A>) -> Data:
  Index.At(List.length(&2,A,xs))

# A finite index is total; no fallback can hide a missing occurrence.
# [impl->req~clafer-finite-traversal~1]
def get(-A: Data,+xs: List<&2,A>,i: At(A,xs)) -> A:
  match xs:
    case []: Index.absurd(A,i)
    case x <> rest:
      match i:
        case Index.ZeroIndex{}: x
        case Index.NextIndex{j}: get(A,rest,j)

def tail_member(-A: Data,+y: A,+rest: List<&2,A>,+x: A,
    found: &i: At(A,rest) -> {get(A,rest,i) == x : A}) ->
    &i: At(A,y <> rest) -> {get(A,y <> rest,i) == x : A}:
  match found:
    case (i,same): (Index.NextIndex{i},same)

# [proof->req~clafer-finite-traversal~1]
def every_member(-A: Data,+xs: List<&2,A>,+x: A,member: Member(A,x,xs)) ->
    &i: At(A,xs) -> {get(A,xs,i) == x : A}:
  match xs:
    case []: Index.absurd((&i: At(A,[]) -> {get(A,[],i) == x : A}),member)
    case y <> rest:
      match member:
        case Inl{same}: (Index.ZeroIndex{},Equal.sym(A,x,y,same))
        case Inr{later}: tail_member(A,y,rest,x,every_member(A,rest,x,later))

# [proof->req~clafer-finite-traversal~1]
def indexed_member(-A: Data,+xs: List<&2,A>,+i: At(A,xs)) -> Member(A,get(A,xs,i),xs):
  match xs:
    case []: Index.absurd(Member(A,get(A,[],i),[]),i)
    case x <> rest:
      match i:
        case Index.ZeroIndex{}: Inl{{==}}
        case Index.NextIndex{j}: Inr{indexed_member(A,rest,j)}

# Complete agreement with the ordinary list's ordinal observation.
# [proof->req~clafer-finite-traversal~1]
def get_exact(-A: Data,+xs: List<&2,A>,+i: At(A,xs)) ->
    {List.get(&2,A,xs,Index.value(List.length(&2,A,xs),i)) == Some{get(A,xs,i)} : Maybe<&2,A>}:
  match xs:
    case []: Index.absurd({List.get(&2,A,[],Index.value(0n,i)) == Some{get(A,[],i)} : Maybe<&2,A>},i)
    case x <> rest:
      match i:
        case Index.ZeroIndex{}: {==}
        case Index.NextIndex{j}: get_exact(A,rest,j)

def length_append(-A: Data,+xs: List<&2,A>,+ys: List<&2,A>) ->
    {List.length(&2,A,List.append(&2,A,xs,ys)) == Nat.add(List.length(&2,A,xs),List.length(&2,A,ys)) : Nat}:
  match xs:
    case []: {==}
    case x <> rest:
      Equal.cong(Nat,Nat,n => 1n+n,List.length(&2,A,List.append(&2,A,rest,ys)),Nat.add(List.length(&2,A,rest),List.length(&2,A,ys)),length_append(A,rest,ys))

# A resolution certificate supplies each indexed occurrence separately.
def all_at(-A: Data,+xs: List<&2,A>,-P: A -> Type,+i: At(A,xs),all: All(A,P,xs)) -> P(get(A,xs,i)):
  match xs:
    case []: Index.absurd(P(get(A,[],i)),i)
    case x <> rest:
      match i:
        case Index.ZeroIndex{}:
          match all:
            case (head,tail): head
        case Index.NextIndex{j}:
          match all:
            case (head,tail): all_at(A,rest,P,j,tail)
