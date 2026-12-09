import Base
import ../syntax/Context.bend as Context
import ./SourceFixture.bend as Source
import ./Positions.bend as Positions
import ./Positive.bend as Positive
import ./Occurrence.bend as Occurrence
import ./Induction.bend as Induction
import ./Facts.bend as Facts
import ./Rank.bend as Rank

# The recursive callback is invoked at the actual resolved predecessor.
# A leaf callback returns that predecessor's own ID, rather than a stored
# answer for the original descendant.
def parent_supplies() -> Induction.ParentSupplies(Source.original(),i => List<&2,Nat>,1n,Positions.i7()):
  (next => 8n <> next(Positions.i6(),{==}),
   y => edge => next => Context.decl_value(Occurrence.id(Source.original(),y)) <> [])

def parent_path() -> List<&2,Nat>:
  Induction.parent(Source.original(),i => List<&2,Nat>,Positive.sample_valid(),Positions.i7(),parent_supplies())

def super_supplies() -> Induction.SuperSupplies(Source.original(),i => List<&2,Nat>,
    Rank.value(Facts.ranks(Source.original(),Positive.ranked()),Occurrence.id(Source.original(),Positions.i5())),Positions.i5()):
  (next => 7n <> next(Positions.i8(),{==}),
   y => edge => next => Context.decl_value(Occurrence.id(Source.original(),y)) <> [])

def super_path() -> List<&2,Nat>:
  Induction.super(Source.original(),i => List<&2,Nat>,Positive.ranked(),Positions.i5(),super_supplies())

# [proof->req~clafer-finite-traversal~1]
def parent_actual_path() -> {parent_path() == [8n,5n] : List<&2,Nat>}:
  {==}

# [proof->req~clafer-finite-traversal~1]
def super_actual_path() -> {super_path() == [7n,6n] : List<&2,Nat>}:
  {==}
