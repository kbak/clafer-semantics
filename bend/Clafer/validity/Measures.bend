import Base
import ../syntax/Context.bend as Context
import ../syntax/Data.bend as Syntax
import ../syntax/Lists.bend as Lists
import ../syntax/Traversal.bend as Traversal
import ./Occurrence.bend as Occurrence
import ./Rank.bend as Rank
import ../../DPGraph/multiplicity/Finite.bend as Finite
import ../../DPGraph/signature/Index.bend as Index

# Actual values of the original depth/rank measures at all occurrences.
def depths(entries: List<&2,Traversal.Located>) -> Finite.Vec(Nat,List.length(&2,Traversal.Located,entries)):
  match entries:
    case []: Unit{}
    case e <> rest: Finite.Cell{Traversal.depth(e),depths(rest)}

def ranks(+table: List<&2,Rank.Entry>,entries: List<&2,Traversal.Located>) -> Finite.Vec(Nat,List.length(&2,Traversal.Located,entries)):
  match entries:
    case []: Unit{}
    case e <> rest: Finite.Cell{Rank.value(table,Syntax.id(Traversal.declaration(e))),ranks(table,rest)}

# [proof->req~clafer-finite-traversal~1]
def depth_at(+entries: List<&2,Traversal.Located>,+i: Lists.At(Traversal.Located,entries)) ->
    {Finite.get(Nat,List.length(&2,Traversal.Located,entries),depths(entries),i) == Traversal.depth(Lists.get(Traversal.Located,entries,i)) : Nat}:
  match entries:
    case []: Index.absurd({Finite.get(Nat,0n,depths([]),i) == Traversal.depth(Lists.get(Traversal.Located,[],i)) : Nat},i)
    case e <> rest:
      match i:
        case Index.ZeroIndex{}: {==}
        case Index.NextIndex{j}: depth_at(rest,j)

# [proof->req~clafer-finite-traversal~1]
def rank_at(+table: List<&2,Rank.Entry>,+entries: List<&2,Traversal.Located>,+i: Lists.At(Traversal.Located,entries)) ->
    {Finite.get(Nat,List.length(&2,Traversal.Located,entries),ranks(table,entries),i) == Rank.value(table,Syntax.id(Traversal.declaration(Lists.get(Traversal.Located,entries,i)))) : Nat}:
  match entries:
    case []: Index.absurd({Finite.get(Nat,0n,ranks(table,[]),i) == Rank.value(table,Syntax.id(Traversal.declaration(Lists.get(Traversal.Located,[],i)))) : Nat},i)
    case e <> rest:
      match i:
        case Index.ZeroIndex{}: {==}
        case Index.NextIndex{j}: rank_at(table,rest,j)
