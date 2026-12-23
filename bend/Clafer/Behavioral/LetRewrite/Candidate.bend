import Base
import ../../../Common/Logic.bend as Logic
import ../../../Common/Fin.bend as FinLib
import ../FormulasIntegers/Integers.bend as Integers
import ./Rewrite.bend as Rewrite
import ./Examples.bend as Examples

# Pure executable candidate module (zero proofs) for the #434 let-rewrite gate.
# Single-site mutation toggle: when True{}, implication inside the universal
# quantifier uses strict D3 semantics (`Rewrite.res_imp`), requiring `body(v)`
# to be defined even at non-matching values `v` (rejecting `body(v) = (10 / v > 0)`
# at `x = {5}` because `v = 0` divides by zero). When mutated to False{}, the
# quantifier implication short-circuits on `DefFalse{}` and skips the strict
# definedness check on non-matching values, flipping the verdict from False{}
# to True{}.
# [impl->req~behavioral-reference-atoms~1]
def strict_quant_implication() -> Bool:
  True{}

def imp_non_strict(+a: Rewrite.EvalRes, +b: Rewrite.EvalRes) -> Rewrite.EvalRes:
  match a:
    case Rewrite.Undefined{}: Rewrite.Undefined{}
    case Rewrite.DefFalse{}: Rewrite.DefTrue{}
    case Rewrite.DefTrue{}: b

def quant_imp(+strict: Bool, +a: Rewrite.EvalRes, +b: Rewrite.EvalRes) -> Rewrite.EvalRes:
  match strict:
    case True{}: Rewrite.res_imp(a, b)
    case False{}: imp_non_strict(a, b)

def eval_quant_member(+strict: Bool, +mode: Rewrite.EqMode, +nu: Nat,
    +tags: FinLib.Vec(Integers.IntTag, nu), +lhs: FinLib.Vec(Bool, nu),
    +body: Rewrite.BodyForm<nu>, +u: FinLib.At(nu)) -> Rewrite.EvalRes:
  +vm: FinLib.Vec(Bool, nu) = Integers.singleton_mask(nu, u)
  quant_imp(strict,
    Rewrite.maybe_bool_to_res(Rewrite.eval_eq_guard(mode, nu, tags, lhs, vm)),
    Rewrite.eval_body(nu, tags, body, vm))

# Candidate universal quantifier evaluator over domain list `objs`.
# [impl->req~behavioral-environments~1]
# [impl->req~behavioral-reference-atoms~1]
def eval_quant_list(+strict: Bool, +mode: Rewrite.EqMode, +nu: Nat,
    +tags: FinLib.Vec(Integers.IntTag, nu), +lhs: FinLib.Vec(Bool, nu),
    +body: Rewrite.BodyForm<nu>, +objs: List<&2, FinLib.At(nu)>) -> Rewrite.EvalRes:
  match objs:
    case Nil{}: Rewrite.DefTrue{}
    case u <> rest:
      Rewrite.res_and(
        eval_quant_member(strict, mode, nu, tags, lhs, body, u),
        eval_quant_list(strict, mode, nu, tags, lhs, body, rest))

# Evaluates `all v : integer | (x = v => 10 / v > 0)` at `x = {5}` through the
# candidate quantifier evaluator: returns False{} under strict D3 implication,
# and flips to True{} when the mutant short-circuits definedness on non-matching
# values.
# [impl->req~behavioral-reference-atoms~1]
def check_div_zero_quant() -> Bool:
  Rewrite.res_satisfies(True{},
    eval_quant_list(strict_quant_implication(), Rewrite.EqRel{}, 7n,
      Examples.int_tags(), Examples.mask_5(), Examples.body_div_ten(),
      Examples.int_domain()))
