import Base
import ./Enumeration.bend as Enumeration
import ./Arity.bend as Arity
import ../metamodel/Declarations.bend as Declarations
import ../../DPGraph/signature/Index.bend as Index

# These observations read the complete indexed declaration and occurrence lists.
# Counts alone do not establish their inverse laws or prevent duplicated arrows.
# [impl->req~formalcd-metamodel-self-instance~1]
def formulas() -> Nat:
  List.length(&2,Declarations.Declaration,Enumeration.declarations())

def arguments() -> Nat:
  List.length(&2,Enumeration.Occurrence,Enumeration.arguments())

def name_arguments() -> Nat:
  List.length(&2,Enumeration.Occurrence,Enumeration.arrows(Declarations.Nd{}))

def arity_arguments() -> Nat:
  List.length(&2,Enumeration.Occurrence,Enumeration.arrows(Declarations.Ad{}))

# Read the original arrow stored in an enumerated occurrence, then apply the
# independent inverse index. Duplicating the first arrow into the second slot
# changes this observation while preserving every list length.
def occurrence_index(occurrence: Enumeration.Occurrence) -> Nat:
  match occurrence:
    case Enumeration.Occurrence{formula,arrow}:
      Index.value(Arity.count(formula),Arity.index(formula,arrow))

def selected(result: Maybe<&2,Enumeration.Occurrence>) -> Nat:
  match result:
    case None{}: 99n
    case Some{occurrence}: occurrence_index(occurrence)

def second_name_index() -> Nat:
  selected(List.get(&2,Enumeration.Occurrence,Enumeration.arrows(Declarations.Nd{}),1n))
