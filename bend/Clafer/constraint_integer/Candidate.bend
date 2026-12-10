import Base
import ./Fragment.bend as Fragment
import ../constraint_typing/Scope.bend as Scope
import ../constraint_typing/Expr.bend as Expr
import ../constraint_typing/Constraint.bend as Constraint
import ../../FormalCD/integer/Integer.bend as Z
import ../../FormalCD/integer/Order.bend as Order

# Single-site Q7 mutation candidate for #383:
# When True{}, comparison_at and compare_bool_at use the accepted Q7 direction
# `display.version >= server.version` (not (display.version < server.version),
# semantically e <= d). When False{}, the operands are reversed to
# `server.version >= display.version` (d <= e). Both values keep the typed
# Constraint.Input witness and equal-version agreement (2, 2) satisfied,
# isolating the Q7 comparison direction.
def preserve_q7_direction() -> Bool:
  True{}

# [impl->req~clafer-version-navigation~1]
def comparison_at(+keep: Bool) -> Expr.Expr<Fragment.support(),Nil{},Scope.BooleanTy{}>:
  match keep:
    case True{}:
      Fragment.comparison()
    case False{}:
      Expr.ge_expr(Fragment.support(),Nil{},Fragment.server_version(),Fragment.display_version())

def constraint_at(+keep: Bool) -> Constraint.Constraint:
  Constraint.Constraint{Fragment.support(),Nil{},comparison_at(keep)}

# [proof->req~clafer-version-navigation~1]
def constraint_input_at(+keep: Bool) ->
    Constraint.Input<Fragment.fragment(),constraint_at(keep),Fragment.boundary()>:
  Constraint.Input{
    Fragment.fragment_well_formed(),
    Fragment.support_resolved(),
    Fragment.boundary_resolved(),
    Fragment.boundary_valid(),
    {==},
    Constraint.domains_nil(Fragment.support())}

def compare_bool_at(+keep: Bool, +d: Z.Integer, +e: Z.Integer) -> Bool:
  match keep:
    case True{}: Order.compare(e,d)
    case False{}: Order.compare(d,e)

def selected_comparison() -> Expr.Expr<Fragment.support(),Nil{},Scope.BooleanTy{}>:
  comparison_at(preserve_q7_direction())

def selected_constraint() -> Constraint.Constraint:
  constraint_at(preserve_q7_direction())

def selected_constraint_input() ->
    Constraint.Input<Fragment.fragment(),selected_constraint(),Fragment.boundary()>:
  constraint_input_at(preserve_q7_direction())

def selected_compare(+d: Z.Integer, +e: Z.Integer) -> Bool:
  compare_bool_at(preserve_q7_direction(),d,e)

def equal_agrees_at(+keep: Bool) ->
    {compare_bool_at(keep,Z.Nonnegative{2n},Z.Nonnegative{2n}) == True{} : Bool}:
  match keep:
    case True{}: {==}
    case False{}: {==}

# [proof->req~clafer-version-navigation~1]
def selected_equal_agrees() ->
    {selected_compare(Z.Nonnegative{2n},Z.Nonnegative{2n}) == True{} : Bool}:
  equal_agrees_at(preserve_q7_direction())

def bool_to_nat(b: Bool) -> Nat:
  match b:
    case True{}: 1n
    case False{}: 0n

def selected_direction_verdict() -> Nat:
  bool_to_nat(selected_compare(Z.Nonnegative{3n},Z.Nonnegative{2n}))
