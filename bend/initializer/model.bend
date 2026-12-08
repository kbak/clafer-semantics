import Base

# Nonnegative scalar fragment of the adopted D3 partial arithmetic.
type Expr is Data:
  EmptyExpr{}
  Literal{value: Nat}
  Divide{left: Expr, right: Expr}

type Observation is Data:
  Undefined{}
  EmptyValue{}
  Scalar{value: Nat}

# Equality with a defined singleton target; no Boolean checker appears here.
def Matches(target: Nat, rhs: Observation) -> Type:
  match rhs:
    case Undefined{}:
      Empty
    case EmptyValue{}:
      Empty
    case Scalar{value}:
      {value == target : Nat}

# Declaration presence guard from the adopted #169/#170 extension.
# Behavioral section 6.1 supplies context, not this definedness decision.
# [impl->req~behavioral-structural-compatibility~1]
def Guarded(present: Bool, target: Nat, rhs: Observation) -> Type:
  match present:
    case False{}:
      Unit
    case True{}:
      Matches(target, rhs)
