import Base
import ./PositiveFixture.bend as Positive
import ../mcs_gluing/LabelFixture.bend as Labels
import ../../FormalCD/structure/Raw.bend as Raw
import ./BankFixture.bend as Bank
import ../mcs_gluing/SourceFixture.bend as Source
import ../mcs_formulas/Code.bend as Code
import ../../DPGraph/signature/Vocabulary.bend as Symbol
import ../../DPGraph/signature/Arity.bend as Arity

# Changing this value replaces only the actual right-parent SetValued formula
# with Total on the same complete binding. No graph or map mode changes.
# [impl->req~clafer-gluing-examples~1]
def complete() -> Bool:
  True{}

def bank() -> Code.Code<Source.Owner,Source.Owner,Source.Maps(),Source.Maps(),Symbol.Symbol,Arity.vertices,Arity.edges>:
  Bank.code(complete())

# This actual inspectable result remains welltyped with missing defaults.
def raw() -> Raw.Raw<Symbol.Symbol,Arity.vertices,Arity.edges,Bool,Labels.MapRef,Unit>:
  Positive.raw(complete())
