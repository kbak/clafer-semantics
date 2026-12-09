import Base
import ./Integer.bend as Z
import ./Order.bend as Order

def bit(value: Bool) -> Nat:
  match value:
    case False{}: 0n
    case True{}: 1n

# [proof->req~formalcd-vc-semantics~1]
def greater() -> Order.Leq(Z.Nonnegative{7n},Z.Nonnegative{9n}):
  Order.sound(Z.Nonnegative{7n},Z.Nonnegative{9n},{==})

# [proof->req~formalcd-vc-semantics~1]
def equal() -> Order.Leq(Z.Nonnegative{7n},Z.Nonnegative{7n}):
  Order.refl(Z.Nonnegative{7n})

# [proof->req~formalcd-vc-semantics~1]
def negative() -> Order.Leq(Z.Negative{4n},Z.Negative{1n}):
  Order.sound(Z.Negative{4n},Z.Negative{1n},{==})

# [proof->req~formalcd-vc-semantics~1]
def crossing(+a: Nat, +b: Nat) -> Order.Leq(Z.Negative{a},Z.Nonnegative{b}):
  Unit{}

# [proof->req~formalcd-vc-semantics~1]
def lower_rejected(less: Order.Leq(Z.Nonnegative{9n},Z.Nonnegative{7n})) -> Empty:
  Order.reject(Z.Nonnegative{9n},Z.Nonnegative{7n},{==},less)

# [proof->req~formalcd-vc-semantics~1]
def negative_lower_rejected(less: Order.Leq(Z.Negative{1n},Z.Negative{4n})) -> Empty:
  Order.reject(Z.Negative{1n},Z.Negative{4n},{==},less)

# [proof->req~formalcd-vc-semantics~1]
def crossing_rejected(+a: Nat, +b: Nat, less: Order.Leq(Z.Nonnegative{a},Z.Negative{b})) -> Empty:
  less

def main() -> List<&2,Nat>:
  [bit(Order.compare(Z.Nonnegative{7n},Z.Nonnegative{9n})),
   bit(Order.compare(Z.Nonnegative{7n},Z.Nonnegative{7n})),
   bit(Order.compare(Z.Nonnegative{9n},Z.Nonnegative{7n})),
   bit(Order.compare(Z.Negative{4n},Z.Negative{1n})),
   bit(Order.compare(Z.Negative{1n},Z.Negative{4n})),
   bit(Order.compare(Z.Negative{0n},Z.Nonnegative{0n})),
   bit(Order.compare(Z.Nonnegative{0n},Z.Negative{0n}))]
