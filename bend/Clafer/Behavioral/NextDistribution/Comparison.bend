import Base
import ../../../Common/Logic.bend as Logic
import ../../../Common/Nat.bend as NatLib
import ../../../Common/Int.bend as IntLib
import ./NextDistribution.bend as ND
import ./Examples.bend as Examples
import ./Candidate.bend as Candidate

# Direct Bend observation vector compared 1-to-1 against canonical Lean 4 oracle
# `tests/bend_behavioral_next_distribution_comparison.lean` (15 observations).

def is_none_form(+m: Maybe<&2, ND.Form>) -> Bool:
  match m:
    case None{}: True{}
    case Some{_}: False{}

def is_some_form(+m: Maybe<&2, ND.Form>) -> Bool:
  match m:
    case None{}: False{}
    case Some{_}: True{}

# 0. Mutable `let` domain (6 -> 5): `letSet (X eq6)` holds, `X (letSet eq6)` fails,
#    and `Candidate.extract_common_next` refuses `FLetDom` (`None{}`).
#    MUTATION-SENSITIVE: pulling `X` across `FLetDom` flips this from 1n to 0n!
def obs_00() -> Nat:
  +tr: ND.Trace = Examples.mutable_let_trace()
  +lhs: Bool = ND.eval_sat(Examples.form_let_next_eq6(), tr, Nil{}, 0n, True{})
  +rhs: Bool = ND.eval_sat(Examples.form_next_let_eq6(), tr, Nil{}, 0n, True{})
  +rej: Bool = is_none_form(Candidate.extract_common_next(Examples.form_let_next_eq6()))
  Logic.bool_to_nat(Bool.and(lhs, Bool.and(Bool.not(rhs), rej)))

# 1. Strict D3 `let` definedness boundary under parent death (t = 1 -> 2):
#    `letSet missing (X true)` fails Defined & both signs, while `X (letSet missing true)` satisfies both signs.
def obs_01() -> Nat:
  +tr: ND.Trace = Examples.parent_death_trace()
  +f_lhs: ND.Form = ND.FLetDom{ND.FNext{ND.FTruth{}}}
  +f_rhs: ND.Form = ND.FNext{ND.FLetDom{ND.FTruth{}}}
  +ldef: Bool = ND.eval_def(f_lhs, tr, Nil{}, 1n)
  +rt: Bool = ND.eval_sat(f_rhs, tr, Nil{}, 1n, True{})
  +rf: Bool = ND.eval_sat(f_rhs, tr, Nil{}, 1n, False{})
  Logic.bool_to_nat(Bool.and(Bool.not(ldef), Bool.and(rt, rf)))

# 2. Mutable quantifier domain (`all` and `some` over {3, 4} -> empty):
#    `all (X !true)` fails vs `X (all !true)` holds; `some (X true)` holds vs `X (some true)` fails;
#    `Candidate.extract_common_next` rejects both.
def obs_02() -> Nat:
  +tr: ND.Trace = Examples.parent_death_trace()
  +all_l: Bool = ND.eval_sat(Examples.form_all_next_false(), tr, Nil{}, 0n, True{})
  +all_r: Bool = ND.eval_sat(Examples.form_next_all_false(), tr, Nil{}, 0n, True{})
  +some_l: Bool = ND.eval_sat(Examples.form_some_next_true(), tr, Nil{}, 0n, True{})
  +some_r: Bool = ND.eval_sat(Examples.form_next_some_true(), tr, Nil{}, 0n, True{})
  +rej1: Bool = is_none_form(Candidate.extract_common_next(Examples.form_all_next_false()))
  +rej2: Bool = is_none_form(Candidate.extract_common_next(Examples.form_some_next_true()))
  Logic.bool_to_nat(
    Bool.and(Bool.not(all_l),
      Bool.and(all_r,
        Bool.and(some_l,
          Bool.and(Bool.not(some_r), Bool.and(rej1, rej2))))))

# 3. Non-X future mixed with X (`F p || X q` vs `X (F p || q)`):
#    LHS holds at t = 0, RHS fails, `extract_common_next` returns None{}.
def obs_03() -> Nat:
  +tr: ND.Trace = Examples.at_zero_and_never_trace()
  +lhs: Bool = ND.eval_sat(Examples.form_ev_or_next(), tr, Nil{}, 0n, True{})
  +rhs: Bool = ND.eval_sat(Examples.form_next_ev_or(), tr, Nil{}, 0n, True{})
  +rej: Bool = is_none_form(Candidate.extract_common_next(Examples.form_ev_or_next()))
  Logic.bool_to_nat(Bool.and(lhs, Bool.and(Bool.not(rhs), rej)))

# 4. Nested temporal `X (G p) => X (G q)` vs `X (G p => G q)` on surviving parent:
#    `extract_common_next` succeeds, both fail positive, both satisfy negative.
def obs_04() -> Nat:
  +tr: ND.Trace = Examples.always_p_q_before2_trace()
  +ext: Bool = is_some_form(Candidate.extract_common_next(Examples.form_next_always_imp()))
  +lt: Bool = ND.eval_sat(Examples.form_next_always_imp(), tr, Nil{}, 0n, True{})
  +rt: Bool = ND.eval_sat(Examples.form_next_of_always_imp(), tr, Nil{}, 0n, True{})
  +lf: Bool = ND.eval_sat(Examples.form_next_always_imp(), tr, Nil{}, 0n, False{})
  +rf: Bool = ND.eval_sat(Examples.form_next_of_always_imp(), tr, Nil{}, 0n, False{})
  Logic.bool_to_nat(Bool.and(ext, Bool.and(Bool.not(lt), Bool.and(Bool.not(rt), Bool.and(lf, rf)))))

# 5. Nested temporal `X (G p) => X (G q)` vs `X (G p => G q)` under parent death at t + 1
#    (with missing q atom at t = 2): both are Defined and satisfy BOTH signs.
def obs_05() -> Nat:
  +tr: ND.Trace = Examples.parent_death_trace()
  +lt: Bool = ND.eval_sat(Examples.form_next_always_imp(), tr, Nil{}, 1n, True{})
  +rt: Bool = ND.eval_sat(Examples.form_next_of_always_imp(), tr, Nil{}, 1n, True{})
  +lf: Bool = ND.eval_sat(Examples.form_next_always_imp(), tr, Nil{}, 1n, False{})
  +rf: Bool = ND.eval_sat(Examples.form_next_of_always_imp(), tr, Nil{}, 1n, False{})
  Logic.bool_to_nat(Bool.and(lt, Bool.and(rt, Bool.and(lf, rf))))

# 6. Partial undefinedness on surviving parent (`q` missing at t = 2):
#    `X (G p) => X (G q)` fails positive satisfaction (0n, mirroring Lean reject).
def obs_06() -> Nat:
  +tr: ND.Trace = Examples.partial_q_missing2_trace()
  Logic.bool_to_nat(ND.eval_sat(Examples.form_next_always_imp(), tr, Nil{}, 0n, True{}))

# 7. Partial undefinedness on surviving parent: BOTH `X (G p) => X (G q)` and `X (G p => G q)`
#    fail Defined and fail negative satisfaction as well (confirmed 1n).
def obs_07() -> Nat:
  +tr: ND.Trace = Examples.partial_q_missing2_trace()
  +ld: Bool = ND.eval_def(Examples.form_next_always_imp(), tr, Nil{}, 0n)
  +rd: Bool = ND.eval_def(Examples.form_next_of_always_imp(), tr, Nil{}, 0n)
  +lf: Bool = ND.eval_sat(Examples.form_next_always_imp(), tr, Nil{}, 0n, False{})
  +rf: Bool = ND.eval_sat(Examples.form_next_of_always_imp(), tr, Nil{}, 0n, False{})
  Logic.bool_to_nat(Bool.and(Bool.not(ld), Bool.and(Bool.not(rd), Bool.and(Bool.not(lf), Bool.not(rf)))))

# 8. Iterated depth-2 extraction (`X (X (G p)) => X (X (F q))`):
#    `extract_next_depth` yields depth 2 and cancels cleanly at intermediate gap t = 2 in both signs.
def obs_08() -> Nat:
  +tr: ND.Trace = Examples.parent_death_trace()
  +res: Candidate.DepthResult = Candidate.extract_next_depth(Examples.form_double_next_imp())
  +d_ok: Bool = NatLib.nat_eq(Candidate.depth_of(res), 2n)
  +rebuilt: ND.Form = ND.iter_next(Candidate.depth_of(res), Candidate.core_of(res))
  +lt: Bool = ND.eval_sat(Examples.form_double_next_imp(), tr, Nil{}, 0n, True{})
  +rt: Bool = ND.eval_sat(rebuilt, tr, Nil{}, 0n, True{})
  +lf: Bool = ND.eval_sat(Examples.form_double_next_imp(), tr, Nil{}, 0n, False{})
  +rf: Bool = ND.eval_sat(rebuilt, tr, Nil{}, 0n, False{})
  Logic.bool_to_nat(Bool.and(d_ok, Bool.and(lt, Bool.and(rt, Bool.and(lf, rf)))))

# 9. `iff`, `xor`, `ite` of `X` subformulas under parent death in BOTH signs:
#    all three extract cleanly and satisfy both signs.
def obs_09() -> Nat:
  +tr: ND.Trace = Examples.parent_death_trace()
  +e1: Bool = is_some_form(Candidate.extract_common_next(Examples.form_iff_next()))
  +e2: Bool = is_some_form(Candidate.extract_common_next(Examples.form_xor_next()))
  +e3: Bool = is_some_form(Candidate.extract_common_next(Examples.form_ite_next()))
  +s1: Bool = Bool.and(ND.eval_sat(Examples.form_iff_next(), tr, Nil{}, 1n, True{}),
                ND.eval_sat(Examples.form_iff_next(), tr, Nil{}, 1n, False{}))
  +s2: Bool = Bool.and(ND.eval_sat(Examples.form_xor_next(), tr, Nil{}, 1n, True{}),
                ND.eval_sat(Examples.form_xor_next(), tr, Nil{}, 1n, False{}))
  +s3: Bool = Bool.and(ND.eval_sat(Examples.form_ite_next(), tr, Nil{}, 1n, True{}),
                ND.eval_sat(Examples.form_ite_next(), tr, Nil{}, 1n, False{}))
  Logic.bool_to_nat(Bool.and(e1, Bool.and(e2, Bool.and(e3, Bool.and(s1, Bool.and(s2, s3))))))

# 10. Constant `.truth` negative-polarity boundary under parent death:
#     `truth` fails negative sign, `X truth` satisfies negative sign, `extract_common_next(truth) = None{}`.
def obs_10() -> Nat:
  +tr: ND.Trace = Examples.parent_death_trace()
  +tf: Bool = ND.eval_denote(ND.FTruth{}, tr, Nil{}, 1n, False{})
  +ntf: Bool = ND.eval_denote(ND.FNext{ND.FTruth{}}, tr, Nil{}, 1n, False{})
  +rej: Bool = is_none_form(Candidate.extract_common_next(ND.FTruth{}))
  Logic.bool_to_nat(Bool.and(Bool.not(tf), Bool.and(ntf, rej)))

# 11. `initially` `+`/`-` overlap at ¬Starts (t = 1) vs `previous` disjointness and `p || X a == !p => X a`.
def obs_11() -> Nat:
  +tr: ND.Trace = Examples.at_zero_and_never_trace()
  +init_f: ND.Form = ND.FInitially{ND.FAtomQ{}}
  +prev_f: ND.Form = ND.FPrev{ND.FAtomP{}}
  +it: Bool = ND.eval_denote(init_f, tr, Nil{}, 1n, True{})
  +if_: Bool = ND.eval_denote(init_f, tr, Nil{}, 1n, False{})
  +ite_ok: Bool = ND.eval_denote(ND.FIte{init_f, ND.FNot{ND.FTruth{}}, ND.FNot{ND.FTruth{}}},
    tr, Nil{}, 1n, True{})
  +pt: Bool = ND.eval_denote(prev_f, tr, Nil{}, 1n, True{})
  +pf: Bool = ND.eval_denote(prev_f, tr, Nil{}, 1n, False{})
  +or_eq: Bool = Logic.bool_eq(
    ND.eval_sat(ND.f_or(prev_f, ND.FNext{ND.FAtomQ{}}), tr, Nil{}, 1n, True{}),
    ND.eval_sat(ND.f_imp(ND.FNot{prev_f}, ND.FNext{ND.FAtomQ{}}), tr, Nil{}, 1n, True{}))
  Logic.bool_to_nat(
    Bool.and(it,
      Bool.and(if_,
        Bool.and(ite_ok,
          Bool.and(Bool.not(Bool.and(pt, pf)), or_eq)))))

# 12. Frame-constant always-defined `letSet` lifting over `X` and `G` (surviving
#     and dying parent, both source signs).
def obs_12() -> Nat:
  +tr_surv: ND.Trace = Examples.always_p_q_before2_trace()
  +tr_dead: ND.Trace = Examples.const_let_parent_death_trace()
  +fx_l: ND.Form = ND.FLetDom{ND.FNext{ND.FAtomP{}}}
  +fx_r: ND.Form = ND.FNext{ND.FLetDom{ND.FAtomP{}}}
  +fq_l: ND.Form = ND.FLetDom{ND.FNext{ND.FAtomQ{}}}
  +fq_r: ND.Form = ND.FNext{ND.FLetDom{ND.FAtomQ{}}}
  +fg_l: ND.Form = ND.FLetDom{ND.FAlways{ND.FAtomP{}}}
  +fg_r: ND.Form = ND.FAlways{ND.FLetDom{ND.FAtomP{}}}
  +sx_t: Bool = Logic.bool_eq(ND.eval_sat(fx_l, tr_surv, Nil{}, 0n, True{}),
                  ND.eval_sat(fx_r, tr_surv, Nil{}, 0n, True{}))
  +sx_f: Bool = Logic.bool_eq(ND.eval_sat(fx_l, tr_surv, Nil{}, 0n, False{}),
                  ND.eval_sat(fx_r, tr_surv, Nil{}, 0n, False{}))
  +dx_t: Bool = Bool.and(ND.eval_sat(fq_l, tr_dead, Nil{}, 1n, True{}),
                  ND.eval_sat(fq_r, tr_dead, Nil{}, 1n, True{}))
  +dx_f: Bool = Bool.and(ND.eval_sat(fq_l, tr_dead, Nil{}, 1n, False{}),
                  ND.eval_sat(fq_r, tr_dead, Nil{}, 1n, False{}))
  +sg_t: Bool = Bool.and(ND.eval_sat(fg_l, tr_surv, Nil{}, 0n, True{}),
                  ND.eval_sat(fg_r, tr_surv, Nil{}, 0n, True{}))
  +sg_f: Bool = Logic.bool_eq(ND.eval_sat(fg_l, tr_surv, Nil{}, 0n, False{}),
                  ND.eval_sat(fg_r, tr_surv, Nil{}, 0n, False{}))
  Logic.bool_to_nat(
    Bool.and(sx_t, Bool.and(sx_f, Bool.and(dx_t, Bool.and(dx_f, Bool.and(sg_t, sg_f))))))

# 13. Occurrence-bag preservation (`let s = 1 ++ 1`, `sum = 2`) vs dropped
#     `occurrencesOf` (`1`), and `product [2, 2]` (`4` vs `2`).
def obs_13() -> Nat:
  +e_good1: ND.OccEnv = ND.oenv_bind(ND.oenv_empty(), 0n, Examples.occ_bind_one_plus_one())
  +e_drop1: ND.OccEnv = ND.oenv_bind_drop_occ(ND.oenv_empty(), 0n, Examples.occ_bind_one_plus_one())
  +e_good2: ND.OccEnv = ND.oenv_bind(ND.oenv_empty(), 0n, Examples.occ_bind_two_plus_two())
  +e_drop2: ND.OccEnv = ND.oenv_bind_drop_occ(ND.oenv_empty(), 0n, Examples.occ_bind_two_plus_two())
  +s_ok: Bool = IntLib.maybe_int_eq(ND.oenv_query_sum(e_good1, 0n), Some{IntLib.of_nat(2n)})
  +s_bad: Bool = IntLib.maybe_int_eq(ND.oenv_query_sum(e_drop1, 0n), Some{IntLib.of_nat(1n)})
  +p_ok: Bool = IntLib.maybe_int_eq(ND.oenv_query_product(e_good2, 0n), Some{IntLib.of_nat(4n)})
  +p_bad: Bool = IntLib.maybe_int_eq(ND.oenv_query_product(e_drop2, 0n), Some{IntLib.of_nat(2n)})
  Logic.bool_to_nat(Bool.and(s_ok, Bool.and(s_bad, Bool.and(p_ok, p_bad))))

# 14. Shadowing hygiene (`let s = 1 ++ 1` shadowed by inner `let s = 5` / `all s : {5}`):
#     hygienic binding clears outer `occurrencesOf` -> `sum = 5`;
#     leaked shadowing leaves outer `occurrencesOf` -> `sum = 2 != 5`.
def obs_14() -> Nat:
  +e_outer: ND.OccEnv = ND.oenv_bind(ND.oenv_empty(), 0n, Examples.occ_bind_one_plus_one())
  +e_good: ND.OccEnv = ND.oenv_bind(e_outer, 0n, Examples.occ_bind_five())
  +e_leak: ND.OccEnv = ND.oenv_bind_leak_occ(e_outer, 0n, [IntLib.of_nat(5n)])
  +g_ok: Bool = IntLib.maybe_int_eq(ND.oenv_query_sum(e_good, 0n), Some{IntLib.of_nat(5n)})
  +l_bad: Bool = IntLib.maybe_int_eq(ND.oenv_query_sum(e_leak, 0n), Some{IntLib.of_nat(2n)})
  +diff: Bool = Bool.not(IntLib.maybe_int_eq(ND.oenv_query_sum(e_good, 0n), ND.oenv_query_sum(e_leak, 0n)))
  Logic.bool_to_nat(Bool.and(g_ok, Bool.and(l_bad, diff)))

# [utest->req~behavioral-formula-denotation~1]
# [utest->req~behavioral-signed-normalization~1]
# [utest->req~behavioral-reference-atoms~1]
# [utest->req~behavioral-past-formulas~1]
# [utest->req~behavioral-environments~1]
# [utest->req~behavioral-integer-aggregates~1]
def main() -> List<&2, Nat>:
  [obs_00(), obs_01(), obs_02(), obs_03(), obs_04(), obs_05(),
   obs_06(), obs_07(), obs_08(), obs_09(), obs_10(), obs_11(),
   obs_12(), obs_13(), obs_14()]
