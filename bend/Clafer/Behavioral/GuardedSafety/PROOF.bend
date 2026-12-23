import Base
import ../../../Common/Logic.bend as Logic
import ../../../Common/Int.bend as IntLib
import ./GuardedSafety.bend as GS
import ./Candidate.bend as Candidate
import ./Comparison.bend as Comparison
import ./LAWS.bend as Laws

# All proofs about `Candidate.eval_os_*` live in PROOF.bend so mutating
# `Candidate.next_denote_step` keeps the non-proof bundle well-typed and fails
# directly at `Laws.next_t2_cancelled_denote`.

# [proof->req~behavioral-k-induction~1]
def Laws.next_t2_cancelled_def(a, env, s, s_next, hdead):
  %Equal.sym(Bool, GS.st_parent(s_next), False{}, hdead) :
    {Logic.imp_bool(_, Candidate.eval_sl_def(a, env, s_next)) == True{} : Bool}
  {==}

# [proof->req~behavioral-k-induction~1]
def Laws.next_t2_cancelled_denote(a, pos, env, s, s_next, hdead):
  match pos s_next:
    case True{} GS.AdsState{_, _, False{}, _, _, _}: {==}
    case False{} GS.AdsState{_, _, False{}, _, _, _}: {==}
    case p GS.AdsState{m, b, True{}, pf, qf, sp}:
      Logic.bool_absurd(hdead,
        {Candidate.eval_os_denote(GS.OSNext{a}, p, env, s, GS.AdsState{m, b, True{}, pf, qf, sp}) == True{} : Bool})

# [proof->req~behavioral-k-induction~1]
def Laws.neg_next_t2_cancelled(a, env, s, s_next, hdead):
  +hd: {Candidate.eval_os_def(GS.OSNext{a}, env, s, s_next) == True{} : Bool} =
    Laws.next_t2_cancelled_def(a, env, s, s_next, hdead)
  +hv: {Candidate.eval_os_denote(GS.OSNext{a}, False{}, env, s, s_next) == True{} : Bool} =
    Laws.next_t2_cancelled_denote(a, False{}, env, s, s_next, hdead)
  Logic.and_join(Candidate.eval_os_def(GS.OSNext{a}, env, s, s_next),
    Candidate.eval_os_denote(GS.OSNext{a}, False{}, env, s, s_next), hd, hv)

# [proof->req~behavioral-k-induction~1]
def Laws.next_imp_t2_cancelled(p, q, env, s, s_next, hdead):
  +hdp: {Candidate.eval_os_def(GS.OSNext{p}, env, s, s_next) == True{} : Bool} =
    Laws.next_t2_cancelled_def(p, env, s, s_next, hdead)
  +hdq: {Candidate.eval_os_def(GS.OSNext{q}, env, s, s_next) == True{} : Bool} =
    Laws.next_t2_cancelled_def(q, env, s, s_next, hdead)
  +hdef: {Bool.and(Candidate.eval_os_def(GS.OSNext{p}, env, s, s_next),
            Candidate.eval_os_def(GS.OSNext{q}, env, s, s_next)) == True{} : Bool} =
    Logic.and_join(Candidate.eval_os_def(GS.OSNext{p}, env, s, s_next),
      Candidate.eval_os_def(GS.OSNext{q}, env, s, s_next), hdp, hdq)
  +hvp: {Candidate.eval_os_denote(GS.OSNext{p}, False{}, env, s, s_next) == True{} : Bool} =
    Laws.next_t2_cancelled_denote(p, False{}, env, s, s_next, hdead)
  +hval: {Bool.or(Candidate.eval_os_denote(GS.OSNext{p}, False{}, env, s, s_next),
            Candidate.eval_os_denote(GS.OSNext{q}, True{}, env, s, s_next)) == True{} : Bool} =
    Logic.or_left_true(Candidate.eval_os_denote(GS.OSNext{p}, False{}, env, s, s_next),
      Candidate.eval_os_denote(GS.OSNext{q}, True{}, env, s, s_next), hvp)
  Logic.and_join(
    Bool.and(Candidate.eval_os_def(GS.OSNext{p}, env, s, s_next),
      Candidate.eval_os_def(GS.OSNext{q}, env, s, s_next)),
    Bool.or(Candidate.eval_os_denote(GS.OSNext{p}, False{}, env, s, s_next),
      Candidate.eval_os_denote(GS.OSNext{q}, True{}, env, s, s_next)),
    hdef, hval)

# [proof->req~behavioral-k-induction~1]
def Laws.absent_speed_curr_rejected(mrm, brk, par, pf, qf, s_next):
  {==}

# [proof->req~behavioral-k-induction~1]
def Laws.absent_speed_next_rejected(mrm, brk, par, pf, qf, v, m2, b2, p2, q2):
  {==}

def ads_decel_two_constraint_case(+mrm: Bool, +brk: Bool, +pos: Bool, +par: Bool,
    +v: IntLib.Integer, +v_next: IntLib.Integer,
    hpol: {Logic.imp_bool(mrm, brk) == True{} : Bool},
    hdyn: {Logic.imp_bool(brk, IntLib.int_eq(v_next, IntLib.int_sub(v, IntLib.one()))) == True{} : Bool}) ->
    {Bool.or(Bool.or(Bool.not(mrm), Bool.not(pos)), Logic.imp_bool(par, IntLib.int_lt_bool(v_next, v))) == True{} : Bool}:
  match mrm brk:
    case False{} _: {==}
    case True{} False{}:
      Logic.false_eq_true_absurd(hpol,
        {Bool.or(Bool.or(False{}, Bool.not(pos)), Logic.imp_bool(par, IntLib.int_lt_bool(v_next, v))) == True{} : Bool})
    case True{} True{}:
      +heq: {v_next == IntLib.int_sub(v, IntLib.one()) : IntLib.Integer} =
        IntLib.int_eq_sound(v_next, IntLib.int_sub(v, IntLib.one()), hdyn)
      +hlt: {IntLib.int_lt_bool(v_next, v) == True{} : Bool} =
        (%Equal.sym(IntLib.Integer, v_next, IntLib.int_sub(v, IntLib.one()), heq) :
          {IntLib.int_lt_bool(_, v) == True{} : Bool}
         GS.int_sub_one_lt(v))
      +himp: {Logic.imp_bool(par, IntLib.int_lt_bool(v_next, v)) == True{} : Bool} =
        (%Equal.sym(Bool, IntLib.int_lt_bool(v_next, v), True{}, hlt) :
          {Logic.imp_bool(par, _) == True{} : Bool}
         GS.imp_bool_true_r(par))
      Logic.or_right_true(Bool.or(False{}, Bool.not(pos)),
        Logic.imp_bool(par, IntLib.int_lt_bool(v_next, v)), himp)

def ads_decel_speeds_sound(+mrm: Bool, +brk: Bool, +p1: Bool, +pf1: Bool, +qf1: Bool,
    +sp: Maybe<&2, IntLib.Integer>,
    +m2: Bool, +b2: Bool, +par: Bool, +pf2: Bool, +qf2: Bool,
    +sp_next: Maybe<&2, IntLib.Integer>,
    hpol: {Logic.imp_bool(mrm, brk) == True{} : Bool},
    hdyn: {GS.ads_dynamics_speeds(brk, sp, sp_next) == True{} : Bool}) ->
    {Candidate.eval_os_sat(GS.ads_decel_assertion(), True{}, Nil{},
      GS.AdsState{mrm, brk, p1, pf1, qf1, sp},
      GS.AdsState{m2, b2, par, pf2, qf2, sp_next}) == True{} : Bool}:
  match sp sp_next:
    case None{} _:
      Logic.false_eq_true_absurd(hdyn,
        {Candidate.eval_os_sat(GS.ads_decel_assertion(), True{}, Nil{},
          GS.AdsState{mrm, brk, p1, pf1, qf1, None{}},
          GS.AdsState{m2, b2, par, pf2, qf2, sp_next}) == True{} : Bool})
    case Some{v} None{}:
      Logic.false_eq_true_absurd(hdyn,
        {Candidate.eval_os_sat(GS.ads_decel_assertion(), True{}, Nil{},
          GS.AdsState{mrm, brk, p1, pf1, qf1, Some{v}},
          GS.AdsState{m2, b2, par, pf2, qf2, None{}}) == True{} : Bool})
    case Some{v} Some{v_next}:
      +hdef: {Logic.imp_bool(par, True{}) == True{} : Bool} = GS.imp_bool_true_r(par)
      +hval: {Bool.or(Bool.or(Bool.not(mrm), Bool.not(IntLib.int_lt_bool(IntLib.zero(), v))),
                Logic.imp_bool(par, IntLib.int_lt_bool(v_next, v))) == True{} : Bool} =
        ads_decel_two_constraint_case(mrm, brk, IntLib.int_lt_bool(IntLib.zero(), v), par,
          v, v_next, hpol, hdyn)
      Logic.and_join(
        Logic.imp_bool(par, True{}),
        Bool.or(Bool.or(Bool.not(mrm), Bool.not(IntLib.int_lt_bool(IntLib.zero(), v))),
          Logic.imp_bool(par, IntLib.int_lt_bool(v_next, v))),
        hdef, hval)

# [proof->req~behavioral-k-induction~1]
def Laws.ads_decel_step_sound(s, s_next, hpol, hdyn):
  match s s_next:
    case GS.AdsState{mrm, brk, p1, pf1, qf1, sp} GS.AdsState{m2, b2, par, pf2, qf2, sp_next}:
      ads_decel_speeds_sound(mrm, brk, p1, pf1, qf1, sp, m2, b2, par, pf2, qf2, sp_next, hpol, hdyn)

# [proof->req~behavioral-k-induction~1]
def Laws.monitor_step_delayed_equations(f, s0, s1, rest):
  {==}

def Laws.observations():
  {==}

def main() -> List<&2, Nat>:
  Comparison.main()
