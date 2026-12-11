import Base
import ./model.bend as Model
import ./eval.bend as Eval
import ./checker.bend as Checker

# [utest->req~behavioral-integer-arithmetic~1]
def zero_divisor() ->
    {Eval.eval(Model.Divide{Model.Literal{6n}, Model.Literal{0n}}) == Model.Undefined{} : Model.Observation}:
  {==}

def zero_over_zero() ->
    {Eval.eval(Model.Divide{Model.Literal{0n}, Model.Literal{0n}}) == Model.Undefined{} : Model.Observation}:
  {==}

# [utest->req~behavioral-structural-compatibility~1]
def absent_undefined() ->
    {Checker.check(Model.Divide{Model.Literal{6n}, Model.Literal{0n}}, False{}, 3n) == True{} : Bool}:
  {==}

def present_undefined() ->
    {Checker.check(Model.Divide{Model.Literal{6n}, Model.Literal{0n}}, True{}, 3n) == False{} : Bool}:
  {==}

def defined_empty() -> {Eval.eval(Model.EmptyExpr{}) == Model.EmptyValue{} : Model.Observation}:
  {==}

def empty_is_not_scalar() -> {Checker.check(Model.EmptyExpr{}, True{}, 0n) == False{} : Bool}:
  {==}

# [utest->req~behavioral-integer-coercion~1]
def empty_numerator() ->
    {Eval.eval(Model.Divide{Model.EmptyExpr{}, Model.Literal{2n}}) == Model.Scalar{0n} : Model.Observation}:
  {==}

def truncated_division() ->
    {Checker.check(Model.Divide{Model.Literal{7n}, Model.Literal{2n}}, True{}, 3n) == True{} : Bool}:
  {==}

def mismatched_target() ->
    {Checker.check(Model.Divide{Model.Literal{7n}, Model.Literal{2n}}, True{}, 4n) == False{} : Bool}:
  {==}

def nested_missing_left() ->
    {Eval.eval(Model.Divide{Model.Divide{Model.Literal{6n}, Model.Literal{0n}}, Model.Literal{2n}}) == Model.Undefined{} : Model.Observation}:
  {==}

def nested_missing_right() ->
    {Eval.eval(Model.Divide{Model.Literal{2n}, Model.Divide{Model.Literal{6n}, Model.Literal{0n}}}) == Model.Undefined{} : Model.Observation}:
  {==}
