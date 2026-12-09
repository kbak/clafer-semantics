import Base
import ../semantic/Function.bend as Fn
import ../span/Span.bend as Raw

# Two supports share one endpoint pair. The parameter selects whether their
# original identity keys denote one represented link or two parallel links.
# [impl->req~predicate-multiplicity~1]
def span() -> Raw.Code<Unit,Unit,Bool>:
  Raw.Code{Fn.Code{x => Unit{}},Fn.Code{x => Unit{}}}

def key_value(two: Bool, x: Bool) -> Bool:
  match two:
    case False{}:
      False{}
    case True{}:
      x

def key(+two: Bool) -> Fn.Code<Bool,Bool>:
  Fn.Code{x => key_value(two,x)}

# Check the upper bound of one semantic link in the unique source fiber.
def candidate(two: Bool) -> Bool:
  Bool.not(two)
