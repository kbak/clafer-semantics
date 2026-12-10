import Base
import ./SourceFixture.bend as Source
import ../syntax/Traversal.bend as Traversal

# One resolved identity changes; containment shape, all remaining declarations,
# and the number of original occurrences remain fixed.
# [impl->req~clafer-input-wellformedness~1]
def basic_id() -> Nat:
  2n

def ast() -> Traversal.AST:
  Source.sample(basic_id())
