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

# Monotonicity of `everAlive`: `ever_count` never decreases across a step.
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

# 1-step `final` head stability check: whenever parent is live at `t` and `t+1`,
# child presence set must agree (`Modifiers.stable_iff_adjacent`).
def final_step_ok(+par0: Bool, +par1: Bool, +ch0: Bool, +ch1: Bool) -> Bool:
  Logic.imp_bool(Bool.and(par0, par1), Logic.bool_eq(ch0, ch1))

# 1-step `initial` modifier check at birth (`!prev_par && cur_par => cur_child`).
def initial_step_ok(+prev_par: Bool, +cur_par: Bool, +cur_ch: Bool) -> Bool:
  Logic.imp_bool(Bool.and(Bool.not(prev_par), cur_par), cur_ch)
