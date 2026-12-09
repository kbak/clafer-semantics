import Base
import ./Representation.bend as Representation
import ../canonical_restrictions/Fixture.bend as Syntax
import ../structure/Metadata.bend as Metadata
import ../../DPGraph/semantic/Function.bend as Fn

# Explicit retained mode data is part of the representation. It is not inferred
# from inclusion membership or declarations.
# [impl->req~formalcd-metamodel-realization~1]
def retained() -> Metadata.Mode:
  Metadata.Bag{}

def modes() -> Representation.Modes<Syntax.Edge>:
  Representation.Modes{Fn.Code{e => retained()}}

def live() -> Fn.Realizes(Syntax.Edge,Metadata.Mode,Representation.modes(Syntax.Edge,modes())):
  e => (retained(),{==})
