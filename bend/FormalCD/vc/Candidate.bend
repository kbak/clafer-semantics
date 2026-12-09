import Base
import ./FixtureDeclarations.bend as Declarations
import ../integer/Integer.bend as Z
import ../integer/Order.bend as Order

# The comparison acts on the actual values derived from inclusion and 1..1.
# [impl->req~formalcd-vc-semantics~1]
def compare(ecu: Z.Integer, display: Z.Integer) -> Bool:
  Order.compare(ecu,display)

def check(served: Bool, +display: Z.Integer, +ecu: Z.Integer) -> Bool:
  match served:
    case False{}: True{}
    case True{}: compare(Declarations.observed(True{},display,ecu),Declarations.observed(False{},display,ecu))

def bit(value: Bool) -> Nat:
  match value:
    case False{}: 0n
    case True{}: 1n

def main() -> List<&2,Nat>:
  [bit(check(True{},Z.Nonnegative{9n},Z.Nonnegative{7n})),
   bit(check(True{},Z.Nonnegative{7n},Z.Nonnegative{7n})),
   bit(check(True{},Z.Nonnegative{7n},Z.Nonnegative{9n})),
   bit(check(True{},Z.Negative{1n},Z.Negative{4n})),
   bit(check(True{},Z.Negative{4n},Z.Negative{1n})),
   bit(check(True{},Z.Nonnegative{0n},Z.Negative{0n})),
   bit(check(True{},Z.Negative{0n},Z.Nonnegative{0n})),
   bit(check(False{},Z.Nonnegative{7n},Z.Nonnegative{9n}))]
