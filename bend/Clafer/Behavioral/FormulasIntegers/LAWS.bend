import Base
import ../../../Common/Int.bend as IntLib
import ../../../Common/Fin.bend as FinLib
import ../TracesLifetime/Trace.bend as Trace
import ../TracesLifetime/Lifetime.bend as Lifetime
import ./Environment.bend as Environment
import ./Formula.bend as Formula
import ./NormLower.bend as NormLower
import ./Integers.bend as Integers
import ./Candidate.bend as Candidate
import ./Comparison.bend as Comparison

# V2-07 Clafer/Behavioral/FormulasIntegers semantic laws
# (20 laws matching bend/check.py::BEHAVIORAL_FORMULAS_SPEC.laws).

# [proof->req~behavioral-environments~1]
law lookup_push_zero:
  for +nu: Nat
  for +depth: Nat
  for +env: Environment.Env<nu, depth>
  for +s: FinLib.Vec(Bool, nu)
  {Environment.lookup_env(nu, 1n+depth,
     Environment.push_env(nu, depth, env, s), FinLib.ZeroIndex{}) ==
   s : FinLib.Vec(Bool, nu)}

# [proof->req~behavioral-environments~1]
law lookup_push_succ:
  for +nu: Nat
  for +depth: Nat
  for +env: Environment.Env<nu, depth>
  for +s: FinLib.Vec(Bool, nu)
  for +i: FinLib.At(depth)
  {Environment.lookup_env(nu, 1n+depth,
     Environment.push_env(nu, depth, env, s), FinLib.NextIndex{i}) ==
   Environment.lookup_env(nu, depth, env, i) : FinLib.Vec(Bool, nu)}

# [proof->req~behavioral-signed-normalization~1]
law double_negation:
  for +n: Nat
  for +nu: Nat
  for +last: Nat
  for +ctx: Formula.ObsCtx<n, nu, last>
  for +sign: Bool
  for +env: Environment.ListEnv<nu>
  for +f: Formula.SourceFormula
  {Formula.eval_sig(n, nu, last, ctx, sign, env, Formula.FNot{Formula.FNot{f}}) ==
   Formula.eval_sig(n, nu, last, ctx, sign, env, f) : Lifetime.Sig(last)}

# [proof->req~behavioral-signed-normalization~1]
# [proof->req~behavioral-formula-denotation~1]
law persistent_eventually_consistent:
  for +n: Nat
  for +nu: Nat
  for +last: Nat
  for +ctx: Formula.ObsCtx<n, nu, last>
  for +env: Environment.ListEnv<nu>
  for +a: Formula.AtomRef
  for +t: Nat
  for hp: {Environment.parent_present_sig(n, nu, last, Formula.obs_trace(n, nu, last, ctx),
             Environment.list_env_this(nu, env)) ==
           Lifetime.sig_const(last, True{}) : Lifetime.Sig(last)}
  {Bool.and(
     Lifetime.sig_at(last, Trace.trace_loop(n, nu, last, Formula.obs_trace(n, nu, last, ctx)),
       Formula.eval_sig(n, nu, last, ctx, True{}, env, Formula.FEventually{Formula.FAtom{a}}), t),
     Lifetime.sig_at(last, Trace.trace_loop(n, nu, last, Formula.obs_trace(n, nu, last, ctx)),
       Formula.eval_sig(n, nu, last, ctx, True{}, env,
         Formula.FNot{Formula.FEventually{Formula.FAtom{a}}}), t)) ==
   False{} : Bool}

# [proof->req~behavioral-signed-normalization~1]
# [proof->req~behavioral-past-formulas~1]
law normalize_agrees:
  for +n: Nat
  for +nu: Nat
  for +last: Nat
  for +ctx: Formula.ObsCtx<n, nu, last>
  for +sign: Bool
  for +env: Environment.ListEnv<nu>
  for +f: Formula.SourceFormula
  {NormLower.norm_eval_sig(n, nu, last, ctx, env, NormLower.normalize(sign, f)) ==
   Formula.eval_sig(n, nu, last, ctx, sign, env, f) : Lifetime.Sig(last)}

# [proof->req~behavioral-signed-normalization~1]
# [proof->req~behavioral-past-formulas~1]
law lower_agrees:
  for +n: Nat
  for +nu: Nat
  for +last: Nat
  for +ctx: Formula.ObsCtx<n, nu, last>
  for +env: Environment.ListEnv<nu>
  for +f: Formula.SourceFormula
  {Formula.core_eval_sig(n, nu, last, ctx, env, NormLower.lower(f)) ==
   Formula.eval_sig(n, nu, last, ctx, True{}, env, f) : Lifetime.Sig(last)}

# [proof->req~behavioral-signed-normalization~1]
# [proof->req~behavioral-past-formulas~1]
law lower_not_agrees:
  for +n: Nat
  for +nu: Nat
  for +last: Nat
  for +ctx: Formula.ObsCtx<n, nu, last>
  for +env: Environment.ListEnv<nu>
  for +f: Formula.SourceFormula
  {Formula.core_eval_sig(n, nu, last, ctx, env, NormLower.lower(Formula.FNot{f})) ==
   Formula.eval_sig(n, nu, last, ctx, False{}, env, f) : Lifetime.Sig(last)}

# [proof->req~behavioral-integer-coercion~1]
law coerce_empty_zero:
  for +nu: Nat
  for +tags: FinLib.Vec(Integers.IntTag, nu)
  {Integers.coerce_int_set(nu, tags, Integers.vec_false(nu)) ==
   Some{Integers.int_zero()} : Maybe<&2, IntLib.Integer>}

# [proof->req~behavioral-integer-coercion~1]
law coerce_singleton:
  for +nu: Nat
  for +tags: FinLib.Vec(Integers.IntTag, nu)
  for +u: FinLib.At(nu)
  for +z: IntLib.Integer
  for ht: {FinLib.get(Integers.IntTag, nu, tags, u) == Integers.TInt{z} : Integers.IntTag}
  {Integers.coerce_int_set(nu, tags, Integers.singleton_mask(nu, u)) ==
   Some{z} : Maybe<&2, IntLib.Integer>}

# [proof->req~behavioral-integer-coercion~1]
law extract_empty_none:
  for +nu: Nat
  for +tags: FinLib.Vec(Integers.IntTag, nu)
  {Integers.extract_int_strict(nu, tags, Integers.vec_false(nu)) ==
   None{} : Maybe<&2, IntLib.Integer>}

# [proof->req~behavioral-integer-arithmetic~1]
law divide_zero_none:
  for +a: IntLib.Integer
  {Integers.apply_bin(Integers.BDiv{}, a, Integers.int_zero()) ==
   None{} : Maybe<&2, IntLib.Integer>}

# [proof->req~behavioral-integer-arithmetic~1]
law rem_zero_none:
  for +a: IntLib.Integer
  {Integers.apply_bin(Integers.BRem{}, a, Integers.int_zero()) ==
   None{} : Maybe<&2, IntLib.Integer>}

# [proof->req~behavioral-integer-arithmetic~1]
law add_unbounded_defined:
  for +a: IntLib.Integer
  for +b: IntLib.Integer
  {Integers.apply_bin(Integers.BAdd{}, a, b) ==
   Some{IntLib.int_add(a, b)} : Maybe<&2, IntLib.Integer>}

# [proof->req~behavioral-integer-arithmetic~1]
law mul_unbounded_defined:
  for +a: IntLib.Integer
  for +b: IntLib.Integer
  {Integers.apply_bin(Integers.BMul{}, a, b) ==
   Some{IntLib.int_mul(a, b)} : Maybe<&2, IntLib.Integer>}

# [proof->req~behavioral-integer-aggregates~1]
law fold_empty_sum_zero:
  {Integers.eval_fold(Integers.FSum{}, []) ==
   Some{Integers.int_zero()} : Maybe<&2, IntLib.Integer>}

# [proof->req~behavioral-integer-aggregates~1]
law fold_empty_prod_one:
  {Integers.eval_fold(Integers.FProd{}, []) ==
   Some{Integers.int_one()} : Maybe<&2, IntLib.Integer>}

# [proof->req~behavioral-integer-aggregates~1]
law extreme_empty_none:
  for +op: Integers.ExtremeOp
  for +nu: Nat
  for +tags: FinLib.Vec(Integers.IntTag, nu)
  {Integers.eval_extreme(op, nu, tags, Integers.vec_false(nu)) ==
   None{} : Maybe<&2, IntLib.Integer>}

# [proof->req~behavioral-integer-arithmetic~1]
law signed_tdiv_tmod_identity:
  for +a: IntLib.Integer
  for +b: IntLib.Integer
  for hnz: {Integers.int_is_zero(b) == False{} : Bool}
  {Integers.eval_bin(Integers.BAdd{},
     Integers.eval_bin(Integers.BMul{}, Integers.apply_bin(Integers.BDiv{}, a, b), Some{b}),
     Integers.apply_bin(Integers.BRem{}, a, b)) ==
   Some{a} : Maybe<&2, IntLib.Integer>}

# [proof->req~behavioral-signed-normalization~1]
# [utest->req~behavioral-signed-normalization~1]
law source_eval_normalizes_first:
  {Candidate.eval_source_not_eventually() == True{} : Bool}

# [itest->req~behavioral-integer-coercion~1]
# [itest->req~behavioral-integer-arithmetic~1]
# [itest->req~clafer-finite-checker~1]
# [itest->req~clafer-checker-witnesses~1]
# [utest->req~behavioral-environments~1]
# [utest->req~behavioral-formula-denotation~1]
# [utest->req~behavioral-signed-normalization~1]
# [utest->req~behavioral-integer-aggregates~1]
law observations:
  {Comparison.main() ==
   [1n, 0n, 1n, 0n, 0n, 1n, 1n, 1n, 1n, 1n, 1n, 0n, 1n, 0n, 1n, 0n, 1n, 1n, 0n, 1n] :
   List<&2, Nat>}
