import Base
import ../../../Common/Int.bend as IntLib
import ../../../Common/Fin.bend as FinLib
import ../FormulasIntegers/Integers.bend as Integers
import ./Rewrite.bend as Rewrite
import ./Candidate.bend as Candidate
import ./Comparison.bend as Comparison

# Clafer/Behavioral/LetRewrite semantic laws (#434).

# [proof->req~behavioral-reference-atoms~1]
law undefined_satisfies_neither:
  for +sign: Bool
  {Rewrite.res_satisfies(sign, Rewrite.Undefined{}) == False{} : Bool}

# [proof->req~behavioral-reference-atoms~1]
law res_and_defined_iff:
  for +a: Rewrite.EvalRes
  for +b: Rewrite.EvalRes
  {Rewrite.res_defined(Rewrite.res_and(a, b)) ==
   Bool.and(Rewrite.res_defined(a), Rewrite.res_defined(b)) : Bool}

# [proof->req~behavioral-reference-atoms~1]
law res_imp_defined_iff:
  for +a: Rewrite.EvalRes
  for +b: Rewrite.EvalRes
  {Rewrite.res_defined(Rewrite.res_imp(a, b)) ==
   Bool.and(Rewrite.res_defined(a), Rewrite.res_defined(b)) : Bool}

# [proof->req~behavioral-environments~1]
law mask_eq_refl_and_sound:
  for +nu: Nat
  for +a: FinLib.Vec(Bool, nu)
  for +b: FinLib.Vec(Bool, nu)
  for +h: {Rewrite.mask_eq(nu, a, b) == True{} : Bool}
  {a == b : FinLib.Vec(Bool, nu)}

# [proof->req~behavioral-reference-atoms~1]
law parent_cancel_next_defined:
  for +nu: Nat
  for +tags: FinLib.Vec(Integers.IntTag, nu)
  for +next_lhs: FinLib.Vec(Bool, nu)
  for +v_mask: FinLib.Vec(Bool, nu)
  {Rewrite.eval_body(nu, tags, Rewrite.BNextInc{False{}, next_lhs}, v_mask) ==
   Rewrite.DefTrue{} : Rewrite.EvalRes}

# [proof->req~behavioral-reference-atoms~1]
law extract_empty_eq_none:
  for +nu: Nat
  for +tags: FinLib.Vec(Integers.IntTag, nu)
  for +v_mask: FinLib.Vec(Bool, nu)
  {Rewrite.eval_eq_guard(Rewrite.EqExtract{}, nu, tags,
     Integers.vec_false(nu), v_mask) == None{} : Maybe<&2, Bool>}

# [proof->req~behavioral-integer-coercion~1]
law coerce_empty_eq_zero:
  for +nu: Nat
  for +tags: FinLib.Vec(Integers.IntTag, nu)
  for +u: FinLib.At(nu)
  for ht: {FinLib.get(Integers.IntTag, nu, tags, u) ==
           Integers.TInt{IntLib.zero()} : Integers.IntTag}
  {Rewrite.eval_eq_guard(Rewrite.EqCoerce{}, nu, tags,
     Integers.vec_false(nu), Integers.singleton_mask(nu, u)) ==
   Some{True{}} : Maybe<&2, Bool>}

# [proof->req~behavioral-reference-atoms~1]
law quant_defined_implies_head_body_defined:
  for +mode: Rewrite.EqMode
  for +nu: Nat
  for +tags: FinLib.Vec(Integers.IntTag, nu)
  for +lhs: FinLib.Vec(Bool, nu)
  for +body: Rewrite.BodyForm<nu>
  for +u: FinLib.At(nu)
  for +rest: List<&2, FinLib.At(nu)>
  for hqdef: {Rewrite.res_defined(
                Rewrite.eval_quant_list(mode, nu, tags, lhs, body, u <> rest)) ==
              True{} : Bool}
  {Rewrite.res_defined(
     Rewrite.eval_body(nu, tags, body, Integers.singleton_mask(nu, u))) == True{} : Bool}

# [proof->req~behavioral-environments~1]
law quant_head_match_tail_vacuous:
  for +mode: Rewrite.EqMode
  for +nu: Nat
  for +tags: FinLib.Vec(Integers.IntTag, nu)
  for +lhs: FinLib.Vec(Bool, nu)
  for +body: Rewrite.BodyForm<nu>
  for +u: FinLib.At(nu)
  for +rest: List<&2, FinLib.At(nu)>
  for heq: {Rewrite.eval_eq_guard(mode, nu, tags, lhs, Integers.singleton_mask(nu, u)) ==
            Some{True{}} : Maybe<&2, Bool>}
  for htail: {Rewrite.eval_quant_list(mode, nu, tags, lhs, body, rest) ==
              Rewrite.DefTrue{} : Rewrite.EvalRes}
  {Rewrite.eval_quant_list(mode, nu, tags, lhs, body, u <> rest) ==
   Rewrite.eval_body(nu, tags, body, Integers.singleton_mask(nu, u)) : Rewrite.EvalRes}

# [proof->req~behavioral-environments~1]
law can_rewrite_rejects_nonint:
  for +nu: Nat
  for +tags: FinLib.Vec(Integers.IntTag, nu)
  for +objs: List<&2, FinLib.At(nu)>
  for +u: FinLib.At(nu)
  for +body: Rewrite.BodyForm<nu>
  for ht: {FinLib.get(Integers.IntTag, nu, tags, u) == Integers.TNone{} : Integers.IntTag}
  {Rewrite.can_rewrite_rel_to_let(nu, tags, objs, Integers.singleton_mask(nu, u), body) ==
   False{} : Bool}

# Mutation-sensitive strict-definedness law: short-circuit quantifier implication mutant fails here.
# [proof->req~behavioral-reference-atoms~1]
law div_zero_quant_rejected:
  {Candidate.check_div_zero_quant() == False{} : Bool}

# [utest->req~behavioral-environments~1]
# [utest->req~behavioral-reference-atoms~1]
law observations:
  {Comparison.main() ==
   [1n, 1n, 1n, 1n, 1n, 1n, 1n, 1n, 1n, 0n, 1n, 1n] : List<&2, Nat>}
