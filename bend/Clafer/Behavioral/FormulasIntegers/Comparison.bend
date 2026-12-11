import Base
import ../../../Common/Logic.bend as Logic
import ../../../Common/Int.bend as IntLib
import ../../../Common/Fin.bend as FinLib
import ../TracesLifetime/Lifetime.bend as Lifetime
import ../TracesLifetime/Examples.bend as TracesExamples
import ./Environment.bend as Environment
import ./Formula.bend as Formula
import ./NormLower.bend as NormLower
import ./Integers.bend as Integers
import ./Examples.bend as Examples
import ./Candidate.bend as Candidate

# Executable 20-element observation vector matching
# tests/bend_behavioral_formulas_comparison.lean.
# Expected: [1, 0, 1, 0, 0, 1, 1, 1, 1, 1, 1, 0, 1, 0, 1, 0, 1, 1, 0, 1]
# Mutated:  [0, 0, 1, 0, 0, 1, 1, 1, 1, 1, 1, 0, 1, 0, 1, 0, 1, 1, 0, 1]

# ---------------------------------------------------------------------------
# Local Data-first option / mask comparison helpers
# ---------------------------------------------------------------------------

def maybe_is_some(-A: Data, m: Maybe<&2, A>) -> Bool:
  match m:
    case None{}: False{}
    case Some{_}: True{}

def maybe_vec_bool_eq(+nu: Nat,
    +a: Maybe<&2, FinLib.Vec(Bool, nu)>,
    +b: Maybe<&2, FinLib.Vec(Bool, nu)>) -> Bool:
  match a b:
    case None{} None{}: True{}
    case None{} Some{_}: False{}
    case Some{_} None{}: False{}
    case Some{x} Some{y}: Formula.vec_bool_eq(nu, x, y)

# ---------------------------------------------------------------------------
# 20 observations (0-indexed)
# ---------------------------------------------------------------------------

# 0. Mutation witness (`1 -> 0`): both `F error` and `¬(F error)` hold when
# parent 1 is absent at `t = 2`. Uses `Candidate.eval_source_not_eventually()`.
def obs_00() -> Nat:
  +positive_eventually: Bool =
    Formula.eval_at(4n, 8n, 3n, Examples.cycling_ctx(), True{},
      Examples.source_env(), Examples.f_eventually_error(), 0n)
  Logic.bool_to_nat(
    Bool.and(positive_eventually, Candidate.eval_source_not_eventually()))

# 1. Late negation after lifetime lowering fails for `¬(F error)` under parent absence
def obs_01() -> Nat:
  Logic.bool_to_nat(
    Formula.core_eval_at(4n, 8n, 3n, Examples.cycling_ctx(), Examples.source_env(),
      Formula.CNot{NormLower.lower(Examples.f_eventually_error())}, 0n))

# 2. Nested triple negation preserves signed polarity
def obs_02() -> Nat:
  Logic.bool_to_nat(
    Formula.eval_at(4n, 8n, 3n, Examples.cycling_ctx(), True{}, Examples.source_env(),
      Formula.FNot{Formula.FNot{Formula.FNot{Examples.f_eventually_error()}}}, 0n))

# 3. Under a persistent parent (`machine`), `F error` and `¬(F error)` cannot both hold
def obs_03() -> Nat:
  +ctx: Formula.ObsCtx<4n, 8n, 3n> = Examples.cycling_ctx()
  +m: Environment.ListEnv<8n> = Examples.machine_env()
  Logic.bool_to_nat(
    Bool.and(
      Formula.eval_at(4n, 8n, 3n, ctx, True{}, m, Examples.f_eventually_error(), 0n),
      Formula.eval_at(4n, 8n, 3n, ctx, True{}, m,
        Formula.FNot{Examples.f_eventually_error()}, 0n)))

# 4. Root context has persistent obligations so `F error` is rejected
def obs_04() -> Nat:
  Logic.bool_to_nat(
    Formula.eval_at(4n, 8n, 3n, Examples.cycling_ctx(), True{},
      Examples.root_env(), Examples.f_eventually_error(), 0n))

# 5. Attachment context matters, source death does not cancel `X`, and `G` does not resume across gaps
def obs_05() -> Nat:
  +ctx: Formula.ObsCtx<4n, 8n, 3n> = Examples.cycling_ctx()
  +src: Environment.ListEnv<8n> = Examples.source_env()
  +m: Environment.ListEnv<8n> = Examples.machine_env()
  +g_before: Formula.SourceFormula = Formula.FAlways{Examples.f_before_gap()}
  Logic.bool_to_nat(
    Bool.and(
      Bool.and(
        Formula.eval_at(4n, 8n, 3n, ctx, True{}, src, Examples.f_eventually_error(), 0n),
        Bool.not(Formula.eval_at(4n, 8n, 3n, ctx, True{}, m, Examples.f_eventually_error(), 0n))),
      Bool.and(
        Bool.not(Formula.eval_at(4n, 8n, 3n, ctx, True{}, src,
          Formula.FNext{Examples.f_error()}, 0n)),
        Bool.and(
          Formula.eval_at(4n, 8n, 3n, ctx, True{}, src, g_before, 0n),
          Bool.not(Formula.eval_at(4n, 8n, 3n, ctx, True{}, src, g_before, 3n))))))

# 6. Quantified sign distribution (`all`/`some`/`no`) and empty-domain quantifier boundaries
def obs_06() -> Nat:
  +ctx: Formula.ObsCtx<4n, 8n, 3n> = Examples.cycling_ctx()
  +src: Environment.ListEnv<8n> = Examples.source_env()
  +fe: Formula.SourceFormula = Examples.f_eventually_error()
  +d1: Formula.DomRef = Examples.dom_one_choice()
  +de: Formula.DomRef = Formula.DEmpty{}
  Logic.bool_to_nat(
    Bool.and(
      Bool.and(
        Formula.eval_at(4n, 8n, 3n, ctx, True{}, src,
          Formula.FQuant{Formula.QAll{}, d1, Formula.FNot{fe}}, 0n),
        Bool.and(
          Formula.eval_at(4n, 8n, 3n, ctx, True{}, src,
            Formula.FNot{Formula.FQuant{Formula.QSome{}, d1, fe}}, 0n),
          Formula.eval_at(4n, 8n, 3n, ctx, True{}, src,
            Formula.FQuant{Formula.QNo{}, d1, fe}, 0n))),
      Bool.and(
        Formula.eval_at(4n, 8n, 3n, ctx, True{}, src,
          Formula.FQuant{Formula.QAll{}, de, fe}, 0n),
        Bool.and(
          Bool.not(Formula.eval_at(4n, 8n, 3n, ctx, True{}, src,
            Formula.FQuant{Formula.QSome{}, de, fe}, 0n)),
          Bool.and(
            Formula.eval_at(4n, 8n, 3n, ctx, True{}, src,
              Formula.FQuant{Formula.QNo{}, de, fe}, 0n),
            Bool.and(
              Bool.not(Formula.eval_at(4n, 8n, 3n, ctx, True{}, src,
                Formula.FQuant{Formula.QOne{}, de, fe}, 0n)),
              Formula.eval_at(4n, 8n, 3n, ctx, True{}, src,
                Formula.FQuant{Formula.QLone{}, de, fe}, 0n)))))))

# 7. Exact cardinality quantifiers `one` and `lone` act as sign-distribution barriers
def obs_07() -> Nat:
  +ctx: Formula.ObsCtx<4n, 8n, 3n> = Examples.cycling_ctx()
  +src: Environment.ListEnv<8n> = Examples.source_env()
  +fe: Formula.SourceFormula = Examples.f_eventually_error()
  +d1: Formula.DomRef = Examples.dom_one_choice()
  +d2: Formula.DomRef = Examples.dom_two_choices()
  Logic.bool_to_nat(
    Bool.and(
      Bool.and(
        Formula.eval_at(4n, 8n, 3n, ctx, True{}, src,
          Formula.FQuant{Formula.QOne{}, d1, fe}, 0n),
        Bool.and(
          Bool.not(Formula.eval_at(4n, 8n, 3n, ctx, True{}, src,
            Formula.FNot{Formula.FQuant{Formula.QOne{}, d1, fe}}, 0n)),
          Bool.not(Formula.eval_at(4n, 8n, 3n, ctx, True{}, src,
            Formula.FQuant{Formula.QOne{}, d1, Formula.FNot{fe}}, 0n)))),
      Formula.eval_at(4n, 8n, 3n, ctx, True{}, src,
        Formula.FNot{Formula.FQuant{Formula.QLone{}, d2, fe}}, 0n)))

# 8. Signed Boolean expansions, `U`/`W` boundaries, and `initially`/`finally` anchor boundaries
def obs_08() -> Nat:
  +ctx: Formula.ObsCtx<4n, 8n, 3n> = Examples.cycling_ctx()
  +src: Environment.ListEnv<8n> = Examples.source_env()
  +m: Environment.ListEnv<8n> = Examples.machine_env()
  +rt: Environment.ListEnv<8n> = Examples.root_env()
  +err: Formula.SourceFormula = Examples.f_error()
  +fe: Formula.SourceFormula = Examples.f_eventually_error()
  +bool_exp: Bool =
    Bool.and(
      Formula.eval_at(4n, 8n, 3n, ctx, True{}, src,
        Formula.FImplies{fe, Formula.FNot{Formula.FTruth{}}}, 0n),
      Bool.and(
        Formula.eval_at(4n, 8n, 3n, ctx, True{}, src,
          Formula.FIff{fe, Formula.FNot{fe}}, 0n),
        Bool.and(
          Formula.eval_at(4n, 8n, 3n, ctx, True{}, src,
            Formula.FXor{fe, fe}, 0n),
          Formula.eval_at(4n, 8n, 3n, ctx, True{}, src,
            Formula.FIte{fe, Formula.FNot{Formula.FTruth{}}, Formula.FTruth{}}, 0n))))
  +uw_bounds: Bool =
    Bool.and(
      Formula.eval_at(4n, 8n, 3n, ctx, True{}, src,
        Formula.FUntil{Formula.FTruth{}, err}, 0n),
      Bool.and(
        Bool.not(Formula.eval_at(4n, 8n, 3n, ctx, True{}, src,
          Formula.FUntil{err, err}, 0n)),
        Formula.eval_at(4n, 8n, 3n, ctx, True{}, m,
          Formula.FWeakUntil{Formula.FTruth{}, err}, 0n)))
  +anchor_bounds: Bool =
    Bool.and(
      Bool.not(Formula.eval_at(4n, 8n, 3n, ctx, True{}, src,
        Formula.FInitially{err}, 0n)),
      Bool.and(
        Bool.not(Formula.eval_at(4n, 8n, 3n, ctx, True{}, src,
          Formula.FInitially{err}, 3n)),
        Bool.and(
          Formula.eval_at(4n, 8n, 3n, ctx, True{}, src,
            Formula.FNot{Formula.FInitially{err}}, 3n),
          Bool.and(
            Bool.not(Formula.eval_at(4n, 8n, 3n, ctx, True{}, src,
              Formula.FFinally{err}, 0n)),
            Formula.eval_at(4n, 8n, 3n, ctx, True{}, rt,
              Formula.FFinally{err}, 0n)))))
  Logic.bool_to_nat(Bool.and(bool_exp, Bool.and(uw_bounds, anchor_bounds)))

# 9. Time-spanning environments: capture survives absence, bag heads stay distinct,
# and nested bindings push cleanly
def obs_09() -> Nat:
  +ctx: Formula.ObsCtx<4n, 8n, 3n> = Examples.cycling_ctx()
  +src: Environment.ListEnv<8n> = Examples.source_env()
  +capture: Bool =
    Bool.and(
      Formula.eval_at(4n, 8n, 3n, ctx, True{}, src,
        Formula.FLetSet{Formula.DThisLive{},
          Formula.FNext{Formula.FAtom{Formula.AInhabited{Formula.DLocal{0n}}}}}, 0n),
      Bool.not(Formula.eval_at(4n, 8n, 3n, ctx, True{}, src,
        Formula.FLetSet{Formula.DThisLive{},
          Formula.FNext{Formula.FAtom{Formula.ADomEq{Formula.DLocal{0n}, Formula.DThisLive{}}}}}, 0n)))
  +env_bag: Environment.ListEnv<8n> = Environment.push_list_env(8n, src, Examples.mask_obj_34())
  +bag_at_1: FinLib.Vec(Bool, 8n) =
    FinLib.get(FinLib.Vec(Bool, 8n), 4n,
      Formula.eval_dom_sig(4n, 8n, 3n, ctx, env_bag, Formula.DLocal{0n}),
      TracesExamples.f4_1())
  +bag_heads: Bool =
    Bool.and(
      Formula.vec_bool_eq(8n, bag_at_1, Examples.mask_obj_34()),
      Bool.not(FinLib.fin_eq(8n, TracesExamples.f8_3(), TracesExamples.f8_4())))
  +env2: Environment.Env<8n, 2n> = Examples.nested_depth2_env()
  +nested: Bool =
    Bool.and(
      Formula.vec_bool_eq(8n,
        Environment.lookup_env(8n, 2n, env2, FinLib.ZeroIndex{}),
        Environment.singleton_mask(8n, TracesExamples.f8_5())),
      Bool.and(
        Formula.vec_bool_eq(8n,
          Environment.lookup_env(8n, 2n, env2, FinLib.NextIndex{FinLib.ZeroIndex{}}),
          Environment.singleton_mask(8n, TracesExamples.f8_3())),
        FinLib.fin_eq(8n, Environment.env_this(8n, 2n, env2), TracesExamples.f8_3())))
  Logic.bool_to_nat(Bool.and(capture, Bool.and(bag_heads, nested)))

# 10. Absent integer set coerces to `0` while remaining distinct from `{0}`
def obs_10() -> Nat:
  +tags: FinLib.Vec(Integers.IntTag, 6n) = Examples.int_tags()
  +c_empty: Maybe<&2, IntLib.Integer> = Integers.coerce_int_set(6n, tags, Examples.mask_empty())
  +c_zero: Maybe<&2, IntLib.Integer> = Integers.coerce_int_set(6n, tags, Examples.mask_zero())
  Logic.bool_to_nat(
    Bool.and(
      IntLib.maybe_int_eq(c_empty, Some{Examples.z_0()}),
      Bool.and(
        Bool.not(Formula.vec_bool_eq(6n, Examples.mask_empty(), Examples.mask_zero())),
        IntLib.maybe_int_eq(c_empty, c_zero))))

# 11. Strict scalar extraction rejects the empty set (`extract ∅ = none`)
def obs_11() -> Nat:
  Logic.bool_to_nat(
    maybe_is_some(IntLib.Integer,
      Integers.extract_int_strict(6n, Examples.int_tags(), Examples.mask_empty())))

# 12. Finite integer-set coercion sums distinct targets once
def obs_12() -> Nat:
  +tags: FinLib.Vec(Integers.IntTag, 6n) = Examples.int_tags()
  Logic.bool_to_nat(
    Bool.and(
      IntLib.maybe_int_eq(
        Integers.coerce_int_set(6n, tags, Examples.mask_23()),
        Some{Examples.z_5()}),
      Bool.and(
        IntLib.maybe_int_eq(
          Integers.coerce_int_set(6n, tags,
            Lifetime.vec_or(6n, Examples.mask_2(), Examples.mask_2())),
          Some{Examples.z_2()}),
        IntLib.maybe_int_eq(
          Integers.coerce_int_set(6n, tags, Examples.mask_dup_2()),
          Some{Examples.z_2()}))))

# 13. Off-domain (non-integer) element is rejected by coercion (`coerce tagged {none} = none`)
def obs_13() -> Nat:
  Logic.bool_to_nat(
    maybe_is_some(IntLib.Integer,
      Integers.coerce_int_set(2n, Examples.tagged_tags(), Examples.mask_tagged_none())))

# 14. Signed truncating-toward-zero division and matching remainder
def obs_14() -> Nat:
  +divs: Bool =
    Bool.and(
      IntLib.maybe_int_eq(
        Integers.apply_bin(Integers.BDiv{}, Examples.z_neg5(), Examples.z_2()),
        Some{Examples.z_neg2()}),
      Bool.and(
        IntLib.maybe_int_eq(
          Integers.apply_bin(Integers.BDiv{}, Examples.z_5(), Examples.z_neg2()),
          Some{Examples.z_neg2()}),
        IntLib.maybe_int_eq(
          Integers.apply_bin(Integers.BDiv{}, Examples.z_neg5(), Examples.z_neg2()),
          Some{Examples.z_2()})))
  +rems: Bool =
    Bool.and(
      IntLib.maybe_int_eq(
        Integers.apply_bin(Integers.BRem{}, Examples.z_neg5(), Examples.z_2()),
        Some{Examples.z_neg1()}),
      Bool.and(
        IntLib.maybe_int_eq(
          Integers.apply_bin(Integers.BRem{}, Examples.z_5(), Examples.z_neg2()),
          Some{Examples.z_1()}),
        IntLib.maybe_int_eq(
          Integers.apply_bin(Integers.BRem{}, Examples.z_neg5(), Examples.z_neg2()),
          Some{Examples.z_neg1()})))
  Logic.bool_to_nat(Bool.and(divs, rems))

# 15. Absent denominator (coercing to `0`) and all zero divisors are rejected (`none`)
def obs_15() -> Nat:
  +absent_den: Maybe<&2, IntLib.Integer> =
    Integers.coerce_int_set(6n, Examples.int_tags(), Examples.mask_empty())
  Logic.bool_to_nat(
    Bool.or(
      maybe_is_some(IntLib.Integer,
        Integers.eval_bin(Integers.BDiv{}, Some{Examples.z_5()}, absent_den)),
      Bool.or(
        maybe_is_some(IntLib.Integer,
          Integers.apply_bin(Integers.BDiv{}, Examples.z_5(), Examples.z_0())),
        Bool.or(
          maybe_is_some(IntLib.Integer,
            Integers.apply_bin(Integers.BDiv{}, Examples.z_0(), Examples.z_0())),
          Bool.or(
            maybe_is_some(IntLib.Integer,
              Integers.apply_bin(Integers.BRem{}, Examples.z_5(), Examples.z_0())),
            maybe_is_some(IntLib.Integer,
              Integers.apply_bin(Integers.BRem{}, Examples.z_0(), Examples.z_0())))))))

# 16. Absent numerator/addend coerce to `0` and arithmetic is exact/unbounded
# (universal unboundedness for all integers is proved in Laws.{add,mul}_unbounded_defined)
def obs_16() -> Nat:
  +absent_val: Maybe<&2, IntLib.Integer> =
    Integers.coerce_int_set(6n, Examples.int_tags(), Examples.mask_empty())
  Logic.bool_to_nat(
    Bool.and(
      IntLib.maybe_int_eq(
        Integers.eval_bin(Integers.BDiv{}, absent_val, Some{Examples.z_2()}),
        Some{Examples.z_0()}),
      Bool.and(
        IntLib.maybe_int_eq(
          Integers.eval_bin(Integers.BAdd{}, absent_val, Some{Examples.z_1()}),
          Some{Examples.z_1()}),
        Bool.and(
          IntLib.maybe_int_eq(
            Integers.apply_bin(Integers.BMul{}, Examples.z_neg7(), Examples.z_2()),
            Some{Examples.z_neg14()}),
          IntLib.maybe_int_eq(
            Integers.apply_bin(Integers.BAdd{}, Examples.z_neg7(), Examples.z_3()),
            Some{Examples.z_neg4()})))))

# 17. Occurrence-indexed folds preserve repeated heads, distinct-target coercion counts once,
# and empty folds yield additive/multiplicative identities
def obs_17() -> Nat:
  +repeated: List<&2, Maybe<&2, IntLib.Integer>> =
    [Some{Examples.z_3()}, Some{Examples.z_3()}]
  Logic.bool_to_nat(
    Bool.and(
      Bool.and(
        IntLib.maybe_int_eq(
          Integers.eval_fold(Integers.FSum{}, repeated), Some{Examples.z_6()}),
        IntLib.maybe_int_eq(
          Integers.eval_fold(Integers.FProd{}, repeated), Some{Examples.z_9()})),
      Bool.and(
        IntLib.maybe_int_eq(
          Integers.coerce_int_set(6n, Examples.int_tags(), Examples.mask_3()),
          Some{Examples.z_3()}),
        Bool.and(
          IntLib.maybe_int_eq(
            Integers.eval_fold(Integers.FSum{}, []), Some{Examples.z_0()}),
          IntLib.maybe_int_eq(
            Integers.eval_fold(Integers.FProd{}, []), Some{Examples.z_1()})))))

# 18. Empty extrema selects `Some{vec_false}` (distinct from `Some{singleton(0)}` and coercing to
# `Some{0}`), while a missing fold occurrence and non-integer extrema are rejected (`None{}`)
def obs_18() -> Nat:
  +tags: FinLib.Vec(Integers.IntTag, 6n) = Examples.int_tags()
  +empty_min: Maybe<&2, FinLib.Vec(Bool, 6n)> =
    Integers.select_extreme_mask(Integers.EMin{}, 6n, tags, Examples.mask_empty())
  Logic.bool_to_nat(
    Bool.or(
      maybe_vec_bool_eq(6n, empty_min, Some{Examples.mask_zero()}),
      Bool.or(
        maybe_is_some(IntLib.Integer,
          Integers.eval_fold(Integers.FSum{}, [Some{Examples.z_3()}, None{}])),
        Bool.or(
          maybe_is_some(FinLib.Vec(Bool, 2n),
            Integers.select_extreme_mask(Integers.EMin{}, 2n,
              Examples.tagged_tags(), Examples.mask_tagged_none())),
          Bool.or(
            maybe_is_some(IntLib.Integer,
              Integers.eval_extreme(Integers.EMin{}, 2n,
                Examples.tagged_tags(), Examples.mask_tagged_none())),
            Bool.not(
              Bool.and(
                maybe_vec_bool_eq(6n, empty_min, Some{Examples.mask_empty()}),
                IntLib.maybe_int_eq(
                  Integers.coerce_operand(6n, tags, empty_min),
                  Some{Examples.z_0()}))))))))

# 19. Finite extrema select exact singleton minimum and maximum integer objects
def obs_19() -> Nat:
  +tags: FinLib.Vec(Integers.IntTag, 6n) = Examples.int_tags()
  Logic.bool_to_nat(
    Bool.and(
      Bool.and(
        maybe_vec_bool_eq(6n,
          Integers.select_extreme_mask(Integers.EMin{}, 6n, tags, Examples.mask_neg2_5()),
          Some{Examples.mask_neg2()}),
        IntLib.maybe_int_eq(
          Integers.eval_extreme(Integers.EMin{}, 6n, tags, Examples.mask_neg2_5()),
          Some{Examples.z_neg2()})),
      Bool.and(
        maybe_vec_bool_eq(6n,
          Integers.select_extreme_mask(Integers.EMax{}, 6n, tags, Examples.mask_neg2_5()),
          Some{Examples.mask_5()}),
        IntLib.maybe_int_eq(
          Integers.eval_extreme(Integers.EMax{}, 6n, tags, Examples.mask_neg2_5()),
          Some{Examples.z_5()}))))

# [itest->req~behavioral-integer-coercion~1]
# [itest->req~behavioral-integer-arithmetic~1]
# [itest->req~clafer-finite-checker~1]
# [itest->req~clafer-checker-witnesses~1]
# [utest->req~behavioral-environments~1]
# [utest->req~behavioral-formula-denotation~1]
# [utest->req~behavioral-signed-normalization~1]
# [utest->req~behavioral-integer-aggregates~1]
def main() -> List<&2, Nat>:
  [obs_00(), obs_01(), obs_02(), obs_03(), obs_04(),
   obs_05(), obs_06(), obs_07(), obs_08(), obs_09(),
   obs_10(), obs_11(), obs_12(), obs_13(), obs_14(),
   obs_15(), obs_16(), obs_17(), obs_18(), obs_19()]
