import Base
import ../../../Common/Logic.bend as Logic
import ../../../Common/Nat.bend as NatLib

# Clafer/Behavioral/KInduction/TraceSystem: clean Data-first Bend 2 companion
# for optional T1 scopes (`userScopes`, unbounded primitives), monotone
# `everAlive` latches, replacement vs. reappearance, and 1-step modifiers.

# [impl->req~behavioral-k-induction~1]
type DeclOrigin is Data:
  UserDecl{}
  PrimitiveDecl{}

def user_scope(origin: DeclOrigin, bound: Nat) -> Maybe<&2, Nat>:
  match origin:
    case PrimitiveDecl{}: None{}
    case UserDecl{}: Some{bound}

# Primitives are always left unbounded (`None{}`) by `user_scope`.
# [proof->req~behavioral-k-induction~1]
def user_scope_primitive_unbounded(+bound: Nat) ->
    {user_scope(PrimitiveDecl{}, bound) == None{} : Maybe<&2, Nat>}:
  {==}

# Two-slot T1 `everAlive` latch state tracking live and ever-live status.
# [impl->req~behavioral-k-induction~1]
type ScopedLatch is Data:
  ScopedLatch{live0: Bool, live1: Bool, ever0: Bool, ever1: Bool}

def latch_init(+l0: Bool, +l1: Bool) -> ScopedLatch:
  ScopedLatch{l0, l1, l0, l1}

def latch_step(+st: ScopedLatch, +next0: Bool, +next1: Bool) -> ScopedLatch:
  match st:
    case ScopedLatch{_, _, e0, e1}:
      ScopedLatch{next0, next1, Bool.or(e0, next0), Bool.or(e1, next1)}

def bnat(b: Bool) -> Nat:
  match b:
    case False{}: 0n
    case True{}: 1n

def ever_count(+st: ScopedLatch) -> Nat:
  match st:
    case ScopedLatch{_, _, e0, e1}: Nat.add(bnat(e0), bnat(e1))

def scope_ok(+st: ScopedLatch, +scope: Maybe<&2, Nat>) -> Bool:
  match scope:
    case None{}: True{}
    case Some{n}: NatLib.is_le(ever_count(st), n)

type StepPair is Data:
  StepPair{+n0: Bool, +n1: Bool}

def run_latch_steps(+steps: List<&2, StepPair>, +st: ScopedLatch) -> ScopedLatch:
  match steps:
    case Nil{}: st
    case StepPair{n0, n1} <> rest: run_latch_steps(rest, latch_step(st, n0, n1))

# Monotonicity of `everAlive`: `ever_count` never decreases across a single step.
# [proof->req~behavioral-k-induction~1]
def ever_count_monotone(+st: ScopedLatch, +n0: Bool, +n1: Bool) ->
    NatLib.Le(ever_count(st), ever_count(latch_step(st, n0, n1))):
  match st:
    case ScopedLatch{_, _, e0, e1}:
      match e0 e1 n0 n1:
        case False{} False{} False{} False{}: {==}
        case False{} False{} False{} True{}: {==}
        case False{} False{} True{} False{}: {==}
        case False{} False{} True{} True{}: {==}
        case False{} True{} False{} False{}: {==}
        case False{} True{} False{} True{}: {==}
        case False{} True{} True{} False{}: {==}
        case False{} True{} True{} True{}: {==}
        case True{} False{} False{} False{}: {==}
        case True{} False{} False{} True{}: {==}
        case True{} False{} True{} False{}: {==}
        case True{} False{} True{} True{}: {==}
        case True{} True{} False{} False{}: {==}
        case True{} True{} False{} True{}: {==}
        case True{} True{} True{} False{}: {==}
        case True{} True{} True{} True{}: {==}

# Multi-step monotonicity of `everAlive` across arbitrary finite step sequences.
# [proof->req~behavioral-k-induction~1]
def ever_count_run_monotone(+steps: List<&2, StepPair>, +st: ScopedLatch) ->
    NatLib.Le(ever_count(st), ever_count(run_latch_steps(steps, st))):
  match steps:
    case Nil{}: NatLib.le_refl(ever_count(st))
    case StepPair{n0, n1} <> rest:
      NatLib.le_trans(
        ever_count(st),
        ever_count(latch_step(st, n0, n1)),
        ever_count(run_latch_steps(rest, latch_step(st, n0, n1))),
        ever_count_monotone(st, n0, n1),
        ever_count_run_monotone(rest, latch_step(st, n0, n1)))

# ---------------------------------------------------------------------------
# 1-step shallow behavioral modifiers (`final` and `initial`)
# ---------------------------------------------------------------------------

# [impl->req~behavioral-k-induction~1]
type ModStep is Data:
  ModStep{+par: Bool, +ch: Bool}

# 1-step `final` head stability check: whenever parent is live at `t` and `t+1`,
# child presence set must agree (`Modifiers.stable_iff_adjacent`).
def final_step_ok(+par0: Bool, +par1: Bool, +ch0: Bool, +ch1: Bool) -> Bool:
  Logic.imp_bool(Bool.and(par0, par1), Logic.bool_eq(ch0, ch1))

# 1-step `initial` modifier check at birth (`!prev_par && cur_par => cur_child`).
def initial_step_ok(+prev_par: Bool, +cur_par: Bool, +cur_ch: Bool) -> Bool:
  Logic.imp_bool(Bool.and(Bool.not(prev_par), cur_par), cur_ch)

def all_final_steps_from(+rest: List<&2, ModStep>, +par0: Bool, +ch0: Bool) -> Bool:
  match rest:
    case Nil{}: True{}
    case ModStep{par1, ch1} <> tail:
      Bool.and(final_step_ok(par0, par1, ch0, ch1), all_final_steps_from(tail, par1, ch1))

def all_final_steps_ok(+tr: List<&2, ModStep>) -> Bool:
  match tr:
    case Nil{}: True{}
    case ModStep{par0, ch0} <> rest: all_final_steps_from(rest, par0, ch0)

def all_par_live(+tr: List<&2, ModStep>) -> Bool:
  match tr:
    case Nil{}: True{}
    case ModStep{par, _} <> rest: Bool.and(par, all_par_live(rest))

def all_ch_eq(+c0: Bool, +tr: List<&2, ModStep>) -> Bool:
  match tr:
    case Nil{}: True{}
    case ModStep{_, ch} <> rest: Bool.and(Logic.bool_eq(c0, ch), all_ch_eq(c0, rest))

def final_adjacent_from_stable(+rest: List<&2, ModStep>, +ch0: Bool,
    +hlive: {all_par_live(rest) == True{} : Bool},
    +hfin: {all_final_steps_from(rest, True{}, ch0) == True{} : Bool}) ->
    {all_ch_eq(ch0, rest) == True{} : Bool}:
  match rest:
    case Nil{}: {==}
    case ModStep{par1, ch1} <> tail:
      +hp1: {par1 == True{} : Bool} = Logic.and_left(par1, all_par_live(tail), hlive)
      +hlt: {all_par_live(tail) == True{} : Bool} = Logic.and_right(par1, all_par_live(tail), hlive)
      +hf_head: {final_step_ok(True{}, par1, ch0, ch1) == True{} : Bool} =
        Logic.and_left(final_step_ok(True{}, par1, ch0, ch1), all_final_steps_from(tail, par1, ch1), hfin)
      +hf_tail: {all_final_steps_from(tail, par1, ch1) == True{} : Bool} =
        Logic.and_right(final_step_ok(True{}, par1, ch0, ch1), all_final_steps_from(tail, par1, ch1), hfin)
      +heq_b: {Logic.bool_eq(ch0, ch1) == True{} : Bool} =
        Logic.imp_sound(par1, Logic.bool_eq(ch0, ch1), hf_head, hp1)
      +heq: {ch0 == ch1 : Bool} = Logic.bool_eq_sound(ch0, ch1, heq_b)
      +hf_tail_true: {all_final_steps_from(tail, True{}, ch1) == True{} : Bool} =
        Equal.trans(Bool, all_final_steps_from(tail, True{}, ch1),
          all_final_steps_from(tail, par1, ch1), True{},
          Equal.cong(Bool, Bool, p => all_final_steps_from(tail, p, ch1), True{}, par1,
            Equal.sym(Bool, par1, True{}, hp1)),
          hf_tail)
      +htail_c1: {all_ch_eq(ch1, tail) == True{} : Bool} =
        final_adjacent_from_stable(tail, ch1, hlt, hf_tail_true)
      +htail_c0: {all_ch_eq(ch0, tail) == True{} : Bool} =
        Equal.trans(Bool, all_ch_eq(ch0, tail), all_ch_eq(ch1, tail), True{},
          Equal.cong(Bool, Bool, c => all_ch_eq(c, tail), ch0, ch1, heq),
          htail_c1)
      Logic.and_join(Logic.bool_eq(ch0, ch1), all_ch_eq(ch0, tail), heq_b, htail_c0)

# Adjacent 1-step `final` constraint enforces child stability across any continuous
# live-parent prefix (`Modifiers.stable_iff_adjacent` bridge).
# [proof->req~behavioral-k-induction~1]
def final_adjacent_implies_stable(+par0: Bool, +ch0: Bool, +rest: List<&2, ModStep>,
    +hlive: {all_par_live(ModStep{par0, ch0} <> rest) == True{} : Bool},
    +hfin: {all_final_steps_ok(ModStep{par0, ch0} <> rest) == True{} : Bool}) ->
    {all_ch_eq(ch0, ModStep{par0, ch0} <> rest) == True{} : Bool}:
  match par0:
    case False{}:
      Logic.false_eq_true_absurd(hlive,
        {all_ch_eq(ch0, ModStep{False{}, ch0} <> rest) == True{} : Bool})
    case True{}:
      Logic.and_join(
        Logic.bool_eq(ch0, ch0),
        all_ch_eq(ch0, rest),
        Logic.bool_eq_refl(ch0),
        final_adjacent_from_stable(rest, ch0, hlive, hfin))

# Multi-step `initial` modifier check starting with `prev_par = False{}` at `t = 0`.
def all_initial_steps_loop(+tr: List<&2, ModStep>, +prev_par: Bool) -> Bool:
  match tr:
    case Nil{}: True{}
    case ModStep{par, ch} <> rest:
      Bool.and(initial_step_ok(prev_par, par, ch), all_initial_steps_loop(rest, par))

def all_initial_steps_ok(+tr: List<&2, ModStep>) -> Bool:
  all_initial_steps_loop(tr, False{})

# At `t = 0` (`prev_par = False{}`), live parent `par0 = True{}` under `all_initial_steps_ok`
# forces `ch0 == True{}` (parent birth enforces `initial` child presence).
# [proof->req~behavioral-k-induction~1]
def initial_birth_enforces_child(+ch0: Bool, +rest: List<&2, ModStep>,
    hok: {all_initial_steps_ok(ModStep{True{}, ch0} <> rest) == True{} : Bool}) ->
    {ch0 == True{} : Bool}:
  Logic.and_left(ch0, all_initial_steps_loop(rest, True{}), hok)
