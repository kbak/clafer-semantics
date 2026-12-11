import Base
import ../../../Common/Logic.bend as Logic
import ../../../Common/Nat.bend as NatLib
import ../../../Common/Fin.bend as FinLib
import ./Lifetime.bend as Lifetime

# Past temporal operators within the parent's current lifetime
# (Clafer/Behavioral/Past.lean; extension of behavioral paper §5 Definitions 3–5 / §6.1,
# issue #187).
#
# All past operators recurse structurally on absolute time `t : Nat` with zero
# fuel cutoff, preserving time zero, current-state endpoints, parent gaps,
# rebirth, and nested-previous history sensitivity (which a predecessor-bearing
# finite lasso clock alone cannot distinguish).

# ---------------------------------------------------------------------------
# Ordinary past temporal operators (Clafer/Behavioral/Past.lean::Temporal)
# ---------------------------------------------------------------------------

# [impl->req~behavioral-past-foundation~1]
def previous_at(+last: Nat, +loop: FinLib.At(1n+last),
    +a: Lifetime.Sig(last), +t: Nat) -> Bool:
  match t:
    case 0n: False{}
    case 1n+p: Lifetime.sig_at(last, loop, a, p)

def weak_previous_at(+last: Nat, +loop: FinLib.At(1n+last),
    +a: Lifetime.Sig(last), +t: Nat) -> Bool:
  match t:
    case 0n: True{}
    case 1n+p: Lifetime.sig_at(last, loop, a, p)

# k-fold nested strong previous (witnesses history sensitivity beyond a 1-step clock).
def previous_n_at(+k: Nat, +last: Nat, +loop: FinLib.At(1n+last),
    +a: Lifetime.Sig(last), +t: Nat) -> Bool:
  match k:
    case 0n: Lifetime.sig_at(last, loop, a, t)
    case 1n+kp:
      match t:
        case 0n: False{}
        case 1n+p: previous_n_at(kp, last, loop, a, p)

def previous2_at(+last: Nat, +loop: FinLib.At(1n+last),
    +a: Lifetime.Sig(last), +t: Nat) -> Bool:
  previous_n_at(2n, last, loop, a, t)

def once_at(+last: Nat, +loop: FinLib.At(1n+last),
    +a: Lifetime.Sig(last), +t: Nat) -> Bool:
  match t:
    case 0n: Lifetime.sig_at(last, loop, a, 0n)
    case 1n+p:
      Bool.or(Lifetime.sig_at(last, loop, a, 1n+p), once_at(last, loop, a, p))

def historically_at(+last: Nat, +loop: FinLib.At(1n+last),
    +a: Lifetime.Sig(last), +t: Nat) -> Bool:
  match t:
    case 0n: Lifetime.sig_at(last, loop, a, 0n)
    case 1n+p:
      Bool.and(Lifetime.sig_at(last, loop, a, 1n+p), historically_at(last, loop, a, p))

def since_at(+last: Nat, +loop: FinLib.At(1n+last),
    +a: Lifetime.Sig(last), +b: Lifetime.Sig(last), +t: Nat) -> Bool:
  match t:
    case 0n: Lifetime.sig_at(last, loop, b, 0n)
    case 1n+p:
      Bool.or(Lifetime.sig_at(last, loop, b, 1n+p),
        Bool.and(Lifetime.sig_at(last, loop, a, 1n+p), since_at(last, loop, a, b, p)))

def triggered_at(+last: Nat, +loop: FinLib.At(1n+last),
    +a: Lifetime.Sig(last), +b: Lifetime.Sig(last), +t: Nat) -> Bool:
  match t:
    case 0n: Lifetime.sig_at(last, loop, b, 0n)
    case 1n+p:
      Bool.and(Lifetime.sig_at(last, loop, b, 1n+p),
        Bool.or(Lifetime.sig_at(last, loop, a, 1n+p), triggered_at(last, loop, a, b, p)))

def triggered_dual_step(+a: Bool, +b: Bool, +s: Bool) ->
    {Bool.and(b, Bool.or(a, Bool.not(s))) ==
     Bool.not(Bool.or(Bool.not(b), Bool.and(Bool.not(a), s))) : Bool}:
  match a b:
    case False{} False{}: {==}
    case False{} True{}: {==}
    case True{} False{}: {==}
    case True{} True{}: {==}

# [proof->req~behavioral-past-foundation~1]
def temporal_triggered_dual(+last: Nat, +loop: FinLib.At(1n+last),
    +a: Lifetime.Sig(last), +b: Lifetime.Sig(last), +t: Nat) ->
    {triggered_at(last, loop, a, b, t) ==
     Bool.not(since_at(last, loop, Lifetime.sig_not(last, a),
       Lifetime.sig_not(last, b), t)) : Bool}:
  match t:
    case 0n:
      Equal.trans(Bool,
        Lifetime.sig_at(last, loop, b, 0n),
        Bool.not(Bool.not(Lifetime.sig_at(last, loop, b, 0n))),
        Bool.not(Lifetime.sig_at(last, loop, Lifetime.sig_not(last, b), 0n)),
        Equal.sym(Bool,
          Bool.not(Bool.not(Lifetime.sig_at(last, loop, b, 0n))),
          Lifetime.sig_at(last, loop, b, 0n),
          Lifetime.bool_not_not(Lifetime.sig_at(last, loop, b, 0n))),
        Equal.cong(Bool, Bool, x => Bool.not(x),
          Bool.not(Lifetime.sig_at(last, loop, b, 0n)),
          Lifetime.sig_at(last, loop, Lifetime.sig_not(last, b), 0n),
          Equal.sym(Bool,
            Lifetime.sig_at(last, loop, Lifetime.sig_not(last, b), 0n),
            Bool.not(Lifetime.sig_at(last, loop, b, 0n)),
            Lifetime.sig_at_not(last, loop, b, 0n))))
    case 1n+p:
      Equal.trans(Bool,
        Bool.and(Lifetime.sig_at(last, loop, b, 1n+p),
          Bool.or(Lifetime.sig_at(last, loop, a, 1n+p), triggered_at(last, loop, a, b, p))),
        Bool.and(Lifetime.sig_at(last, loop, b, 1n+p),
          Bool.or(Lifetime.sig_at(last, loop, a, 1n+p),
            Bool.not(since_at(last, loop, Lifetime.sig_not(last, a),
              Lifetime.sig_not(last, b), p)))),
        Bool.not(Bool.or(Lifetime.sig_at(last, loop, Lifetime.sig_not(last, b), 1n+p),
          Bool.and(Lifetime.sig_at(last, loop, Lifetime.sig_not(last, a), 1n+p),
            since_at(last, loop, Lifetime.sig_not(last, a), Lifetime.sig_not(last, b), p)))),
        Equal.cong(Bool, Bool,
          r => Bool.and(Lifetime.sig_at(last, loop, b, 1n+p),
                 Bool.or(Lifetime.sig_at(last, loop, a, 1n+p), r)),
          triggered_at(last, loop, a, b, p),
          Bool.not(since_at(last, loop, Lifetime.sig_not(last, a),
            Lifetime.sig_not(last, b), p)),
          temporal_triggered_dual(last, loop, a, b, p)),
        Equal.trans(Bool,
          Bool.and(Lifetime.sig_at(last, loop, b, 1n+p),
            Bool.or(Lifetime.sig_at(last, loop, a, 1n+p),
              Bool.not(since_at(last, loop, Lifetime.sig_not(last, a),
                Lifetime.sig_not(last, b), p)))),
          Bool.not(Bool.or(Bool.not(Lifetime.sig_at(last, loop, b, 1n+p)),
            Bool.and(Bool.not(Lifetime.sig_at(last, loop, a, 1n+p)),
              since_at(last, loop, Lifetime.sig_not(last, a), Lifetime.sig_not(last, b), p)))),
          Bool.not(Bool.or(Lifetime.sig_at(last, loop, Lifetime.sig_not(last, b), 1n+p),
            Bool.and(Lifetime.sig_at(last, loop, Lifetime.sig_not(last, a), 1n+p),
              since_at(last, loop, Lifetime.sig_not(last, a), Lifetime.sig_not(last, b), p)))),
          triggered_dual_step(
            Lifetime.sig_at(last, loop, a, 1n+p),
            Lifetime.sig_at(last, loop, b, 1n+p),
            since_at(last, loop, Lifetime.sig_not(last, a), Lifetime.sig_not(last, b), p)),
          Equal.cong(Bool, Bool, x => Bool.not(x),
            Bool.or(Bool.not(Lifetime.sig_at(last, loop, b, 1n+p)),
              Bool.and(Bool.not(Lifetime.sig_at(last, loop, a, 1n+p)),
                since_at(last, loop, Lifetime.sig_not(last, a), Lifetime.sig_not(last, b), p))),
            Bool.or(Lifetime.sig_at(last, loop, Lifetime.sig_not(last, b), 1n+p),
              Bool.and(Lifetime.sig_at(last, loop, Lifetime.sig_not(last, a), 1n+p),
                since_at(last, loop, Lifetime.sig_not(last, a), Lifetime.sig_not(last, b), p))),
            Lifetime.bool_or_congr(
              Bool.not(Lifetime.sig_at(last, loop, b, 1n+p)),
              Lifetime.sig_at(last, loop, Lifetime.sig_not(last, b), 1n+p),
              Bool.and(Bool.not(Lifetime.sig_at(last, loop, a, 1n+p)),
                since_at(last, loop, Lifetime.sig_not(last, a), Lifetime.sig_not(last, b), p)),
              Bool.and(Lifetime.sig_at(last, loop, Lifetime.sig_not(last, a), 1n+p),
                since_at(last, loop, Lifetime.sig_not(last, a), Lifetime.sig_not(last, b), p)),
              Equal.sym(Bool,
                Lifetime.sig_at(last, loop, Lifetime.sig_not(last, b), 1n+p),
                Bool.not(Lifetime.sig_at(last, loop, b, 1n+p)),
                Lifetime.sig_at_not(last, loop, b, 1n+p)),
              Equal.cong(Bool, Bool,
                u => Bool.and(u,
                       since_at(last, loop, Lifetime.sig_not(last, a),
                         Lifetime.sig_not(last, b), p)),
                Bool.not(Lifetime.sig_at(last, loop, a, 1n+p)),
                Lifetime.sig_at(last, loop, Lifetime.sig_not(last, a), 1n+p),
                Equal.sym(Bool,
                  Lifetime.sig_at(last, loop, Lifetime.sig_not(last, a), 1n+p),
                  Bool.not(Lifetime.sig_at(last, loop, a, 1n+p)),
                  Lifetime.sig_at_not(last, loop, a, 1n+p)))))))

# ---------------------------------------------------------------------------
# Parent-bounded lifetime past operators (Clafer/Behavioral/Past.lean::Lifetime)
# ---------------------------------------------------------------------------

# [impl->req~behavioral-past-foundation~1]
# Matches Clafer/Behavioral/Past.lean::Lifetime.previous:
# strong previous tests the preceding state (`P p ∧ a p`); current-state
# presence belongs to attachment, not this operator.
def life_previous(+last: Nat, +loop: FinLib.At(1n+last),
    +P: Lifetime.Sig(last), +a: Lifetime.Sig(last), +t: Nat) -> Bool:
  match t:
    case 0n: False{}
    case 1n+p:
      Bool.and(Lifetime.sig_at(last, loop, P, p), Lifetime.sig_at(last, loop, a, p))

# Matches Clafer/Behavioral/Past.lean::Lifetime.weakPrevious:
# at 0 true; at p + 1, `P p → a p`.
def life_weak_previous(+last: Nat, +loop: FinLib.At(1n+last),
    +P: Lifetime.Sig(last), +a: Lifetime.Sig(last), +t: Nat) -> Bool:
  match t:
    case 0n: True{}
    case 1n+p:
      Logic.imp_bool(Lifetime.sig_at(last, loop, P, p), Lifetime.sig_at(last, loop, a, p))

def life_once(+last: Nat, +loop: FinLib.At(1n+last),
    +P: Lifetime.Sig(last), +a: Lifetime.Sig(last), +t: Nat) -> Bool:
  match t:
    case 0n:
      Bool.and(Lifetime.sig_at(last, loop, P, 0n), Lifetime.sig_at(last, loop, a, 0n))
    case 1n+p:
      Bool.and(Lifetime.sig_at(last, loop, P, 1n+p),
        Bool.or(Lifetime.sig_at(last, loop, a, 1n+p),
          life_once(last, loop, P, a, p)))

def life_historically(+last: Nat, +loop: FinLib.At(1n+last),
    +P: Lifetime.Sig(last), +a: Lifetime.Sig(last), +t: Nat) -> Bool:
  match t:
    case 0n:
      Logic.imp_bool(Lifetime.sig_at(last, loop, P, 0n), Lifetime.sig_at(last, loop, a, 0n))
    case 1n+p:
      Logic.imp_bool(Lifetime.sig_at(last, loop, P, 1n+p),
        Bool.and(Lifetime.sig_at(last, loop, a, 1n+p),
          life_historically(last, loop, P, a, p)))

def life_since(+last: Nat, +loop: FinLib.At(1n+last),
    +P: Lifetime.Sig(last), +a: Lifetime.Sig(last), +b: Lifetime.Sig(last), +t: Nat) -> Bool:
  match t:
    case 0n:
      Bool.and(Lifetime.sig_at(last, loop, P, 0n), Lifetime.sig_at(last, loop, b, 0n))
    case 1n+p:
      Bool.and(Lifetime.sig_at(last, loop, P, 1n+p),
        Bool.or(Lifetime.sig_at(last, loop, b, 1n+p),
          Bool.and(Lifetime.sig_at(last, loop, a, 1n+p),
            life_since(last, loop, P, a, b, p))))

def life_triggered(+last: Nat, +loop: FinLib.At(1n+last),
    +P: Lifetime.Sig(last), +a: Lifetime.Sig(last), +b: Lifetime.Sig(last), +t: Nat) -> Bool:
  match t:
    case 0n:
      Logic.imp_bool(Lifetime.sig_at(last, loop, P, 0n), Lifetime.sig_at(last, loop, b, 0n))
    case 1n+p:
      Logic.imp_bool(Lifetime.sig_at(last, loop, P, 1n+p),
        Bool.and(Lifetime.sig_at(last, loop, b, 1n+p),
          Bool.or(Lifetime.sig_at(last, loop, a, 1n+p),
            life_triggered(last, loop, P, a, b, p))))

# Pointwise agreement of two signals on the half-open interval (gap, t].
def signals_agree_after_step(+last: Nat, +loop: FinLib.At(1n+last),
    +a1: Lifetime.Sig(last), +a2: Lifetime.Sig(last),
    +p: Nat, +lt: Bool, +rest: Bool) -> Bool:
  match lt:
    case False{}: True{}
    case True{}:
      Bool.and(
        Logic.bool_eq(Lifetime.sig_at(last, loop, a1, 1n+p),
          Lifetime.sig_at(last, loop, a2, 1n+p)),
        rest)

def signals_agree_after(+last: Nat, +loop: FinLib.At(1n+last),
    +a1: Lifetime.Sig(last), +a2: Lifetime.Sig(last), +gap: Nat, +t: Nat) -> Bool:
  match t:
    case 0n: True{}
    case 1n+p:
      signals_agree_after_step(last, loop, a1, a2, p,
        NatLib.is_lt(gap, 1n+p),
        signals_agree_after(last, loop, a1, a2, gap, p))

# ---------------------------------------------------------------------------
# Duality theorems (previous_dual, historically_dual, triggered_dual)
# ---------------------------------------------------------------------------

def previous_dual_step(+p: Bool, +a: Bool) ->
    {Bool.not(Bool.and(p, a)) == Logic.imp_bool(p, Bool.not(a)) : Bool}:
  match p:
    case False{}: {==}
    case True{}: {==}

# [proof->req~behavioral-past-foundation~1]
def previous_dual(+last: Nat, +loop: FinLib.At(1n+last),
    +P: Lifetime.Sig(last), +a: Lifetime.Sig(last), +t: Nat) ->
    {Bool.not(life_previous(last, loop, P, a, t)) ==
     life_weak_previous(last, loop, P, Lifetime.sig_not(last, a), t) : Bool}:
  match t:
    case 0n: {==}
    case 1n+p:
      Equal.trans(Bool,
        Bool.not(Bool.and(Lifetime.sig_at(last, loop, P, p), Lifetime.sig_at(last, loop, a, p))),
        Logic.imp_bool(Lifetime.sig_at(last, loop, P, p),
          Bool.not(Lifetime.sig_at(last, loop, a, p))),
        Logic.imp_bool(Lifetime.sig_at(last, loop, P, p),
          Lifetime.sig_at(last, loop, Lifetime.sig_not(last, a), p)),
        previous_dual_step(Lifetime.sig_at(last, loop, P, p), Lifetime.sig_at(last, loop, a, p)),
        Equal.cong(Bool, Bool, u => Logic.imp_bool(Lifetime.sig_at(last, loop, P, p), u),
          Bool.not(Lifetime.sig_at(last, loop, a, p)),
          Lifetime.sig_at(last, loop, Lifetime.sig_not(last, a), p),
          Equal.sym(Bool,
            Lifetime.sig_at(last, loop, Lifetime.sig_not(last, a), p),
            Bool.not(Lifetime.sig_at(last, loop, a, p)),
            Lifetime.sig_at_not(last, loop, a, p))))

def historically_dual_step(+p: Bool, +a: Bool, +o: Bool) ->
    {Logic.imp_bool(p, Bool.and(a, Bool.not(o))) ==
     Bool.not(Bool.and(p, Bool.or(Bool.not(a), o))) : Bool}:
  match p a:
    case False{} _: {==}
    case True{} False{}: {==}
    case True{} True{}: {==}

# [proof->req~behavioral-past-foundation~1]
def historically_dual(+last: Nat, +loop: FinLib.At(1n+last),
    +P: Lifetime.Sig(last), +a: Lifetime.Sig(last), +t: Nat) ->
    {life_historically(last, loop, P, a, t) ==
     Bool.not(life_once(last, loop, P, Lifetime.sig_not(last, a), t)) : Bool}:
  match t:
    case 0n:
      Equal.trans(Bool,
        Logic.imp_bool(Lifetime.sig_at(last, loop, P, 0n), Lifetime.sig_at(last, loop, a, 0n)),
        Bool.not(Bool.and(Lifetime.sig_at(last, loop, P, 0n),
          Bool.not(Lifetime.sig_at(last, loop, a, 0n)))),
        Bool.not(Bool.and(Lifetime.sig_at(last, loop, P, 0n),
          Lifetime.sig_at(last, loop, Lifetime.sig_not(last, a), 0n))),
        Lifetime.imp_eq_not_and_not(
          Lifetime.sig_at(last, loop, P, 0n), Lifetime.sig_at(last, loop, a, 0n)),
        Equal.cong(Bool, Bool,
          u => Bool.not(Bool.and(Lifetime.sig_at(last, loop, P, 0n), u)),
          Bool.not(Lifetime.sig_at(last, loop, a, 0n)),
          Lifetime.sig_at(last, loop, Lifetime.sig_not(last, a), 0n),
          Equal.sym(Bool,
            Lifetime.sig_at(last, loop, Lifetime.sig_not(last, a), 0n),
            Bool.not(Lifetime.sig_at(last, loop, a, 0n)),
            Lifetime.sig_at_not(last, loop, a, 0n))))
    case 1n+p:
      Equal.trans(Bool,
        Logic.imp_bool(Lifetime.sig_at(last, loop, P, 1n+p),
          Bool.and(Lifetime.sig_at(last, loop, a, 1n+p),
            life_historically(last, loop, P, a, p))),
        Logic.imp_bool(Lifetime.sig_at(last, loop, P, 1n+p),
          Bool.and(Lifetime.sig_at(last, loop, a, 1n+p),
            Bool.not(life_once(last, loop, P, Lifetime.sig_not(last, a), p)))),
        Bool.not(Bool.and(Lifetime.sig_at(last, loop, P, 1n+p),
          Bool.or(Lifetime.sig_at(last, loop, Lifetime.sig_not(last, a), 1n+p),
            life_once(last, loop, P, Lifetime.sig_not(last, a), p)))),
        Equal.cong(Bool, Bool,
          r => Logic.imp_bool(Lifetime.sig_at(last, loop, P, 1n+p),
                 Bool.and(Lifetime.sig_at(last, loop, a, 1n+p), r)),
          life_historically(last, loop, P, a, p),
          Bool.not(life_once(last, loop, P, Lifetime.sig_not(last, a), p)),
          historically_dual(last, loop, P, a, p)),
        Equal.trans(Bool,
          Logic.imp_bool(Lifetime.sig_at(last, loop, P, 1n+p),
            Bool.and(Lifetime.sig_at(last, loop, a, 1n+p),
              Bool.not(life_once(last, loop, P, Lifetime.sig_not(last, a), p)))),
          Bool.not(Bool.and(Lifetime.sig_at(last, loop, P, 1n+p),
            Bool.or(Bool.not(Lifetime.sig_at(last, loop, a, 1n+p)),
              life_once(last, loop, P, Lifetime.sig_not(last, a), p)))),
          Bool.not(Bool.and(Lifetime.sig_at(last, loop, P, 1n+p),
            Bool.or(Lifetime.sig_at(last, loop, Lifetime.sig_not(last, a), 1n+p),
              life_once(last, loop, P, Lifetime.sig_not(last, a), p)))),
          historically_dual_step(
            Lifetime.sig_at(last, loop, P, 1n+p),
            Lifetime.sig_at(last, loop, a, 1n+p),
            life_once(last, loop, P, Lifetime.sig_not(last, a), p)),
          Equal.cong(Bool, Bool,
            u => Bool.not(Bool.and(Lifetime.sig_at(last, loop, P, 1n+p),
                   Bool.or(u, life_once(last, loop, P, Lifetime.sig_not(last, a), p)))),
            Bool.not(Lifetime.sig_at(last, loop, a, 1n+p)),
            Lifetime.sig_at(last, loop, Lifetime.sig_not(last, a), 1n+p),
            Equal.sym(Bool,
              Lifetime.sig_at(last, loop, Lifetime.sig_not(last, a), 1n+p),
              Bool.not(Lifetime.sig_at(last, loop, a, 1n+p)),
              Lifetime.sig_at_not(last, loop, a, 1n+p)))))

def life_triggered_dual_step(+p: Bool, +a: Bool, +b: Bool, +s: Bool) ->
    {Logic.imp_bool(p, Bool.and(b, Bool.or(a, Bool.not(s)))) ==
     Bool.not(Bool.and(p, Bool.or(Bool.not(b), Bool.and(Bool.not(a), s)))) : Bool}:
  match p a b:
    case False{} _ _: {==}
    case True{} False{} False{}: {==}
    case True{} False{} True{}: {==}
    case True{} True{} False{}: {==}
    case True{} True{} True{}: {==}

# [proof->req~behavioral-past-foundation~1]
def triggered_dual(+last: Nat, +loop: FinLib.At(1n+last),
    +P: Lifetime.Sig(last), +a: Lifetime.Sig(last), +b: Lifetime.Sig(last), +t: Nat) ->
    {life_triggered(last, loop, P, a, b, t) ==
     Bool.not(life_since(last, loop, P, Lifetime.sig_not(last, a),
       Lifetime.sig_not(last, b), t)) : Bool}:
  match t:
    case 0n:
      Equal.trans(Bool,
        Logic.imp_bool(Lifetime.sig_at(last, loop, P, 0n), Lifetime.sig_at(last, loop, b, 0n)),
        Bool.not(Bool.and(Lifetime.sig_at(last, loop, P, 0n),
          Bool.not(Lifetime.sig_at(last, loop, b, 0n)))),
        Bool.not(Bool.and(Lifetime.sig_at(last, loop, P, 0n),
          Lifetime.sig_at(last, loop, Lifetime.sig_not(last, b), 0n))),
        Lifetime.imp_eq_not_and_not(
          Lifetime.sig_at(last, loop, P, 0n), Lifetime.sig_at(last, loop, b, 0n)),
        Equal.cong(Bool, Bool,
          u => Bool.not(Bool.and(Lifetime.sig_at(last, loop, P, 0n), u)),
          Bool.not(Lifetime.sig_at(last, loop, b, 0n)),
          Lifetime.sig_at(last, loop, Lifetime.sig_not(last, b), 0n),
          Equal.sym(Bool,
            Lifetime.sig_at(last, loop, Lifetime.sig_not(last, b), 0n),
            Bool.not(Lifetime.sig_at(last, loop, b, 0n)),
            Lifetime.sig_at_not(last, loop, b, 0n))))
    case 1n+p:
      Equal.trans(Bool,
        Logic.imp_bool(Lifetime.sig_at(last, loop, P, 1n+p),
          Bool.and(Lifetime.sig_at(last, loop, b, 1n+p),
            Bool.or(Lifetime.sig_at(last, loop, a, 1n+p),
              life_triggered(last, loop, P, a, b, p)))),
        Logic.imp_bool(Lifetime.sig_at(last, loop, P, 1n+p),
          Bool.and(Lifetime.sig_at(last, loop, b, 1n+p),
            Bool.or(Lifetime.sig_at(last, loop, a, 1n+p),
              Bool.not(life_since(last, loop, P, Lifetime.sig_not(last, a),
                Lifetime.sig_not(last, b), p))))),
        Bool.not(Bool.and(Lifetime.sig_at(last, loop, P, 1n+p),
          Bool.or(Lifetime.sig_at(last, loop, Lifetime.sig_not(last, b), 1n+p),
            Bool.and(Lifetime.sig_at(last, loop, Lifetime.sig_not(last, a), 1n+p),
              life_since(last, loop, P, Lifetime.sig_not(last, a),
                Lifetime.sig_not(last, b), p))))),
        Equal.cong(Bool, Bool,
          r => Logic.imp_bool(Lifetime.sig_at(last, loop, P, 1n+p),
                 Bool.and(Lifetime.sig_at(last, loop, b, 1n+p),
                   Bool.or(Lifetime.sig_at(last, loop, a, 1n+p), r))),
          life_triggered(last, loop, P, a, b, p),
          Bool.not(life_since(last, loop, P, Lifetime.sig_not(last, a),
            Lifetime.sig_not(last, b), p)),
          triggered_dual(last, loop, P, a, b, p)),
        Equal.trans(Bool,
          Logic.imp_bool(Lifetime.sig_at(last, loop, P, 1n+p),
            Bool.and(Lifetime.sig_at(last, loop, b, 1n+p),
              Bool.or(Lifetime.sig_at(last, loop, a, 1n+p),
                Bool.not(life_since(last, loop, P, Lifetime.sig_not(last, a),
                  Lifetime.sig_not(last, b), p))))),
          Bool.not(Bool.and(Lifetime.sig_at(last, loop, P, 1n+p),
            Bool.or(Bool.not(Lifetime.sig_at(last, loop, b, 1n+p)),
              Bool.and(Bool.not(Lifetime.sig_at(last, loop, a, 1n+p)),
                life_since(last, loop, P, Lifetime.sig_not(last, a),
                  Lifetime.sig_not(last, b), p))))),
          Bool.not(Bool.and(Lifetime.sig_at(last, loop, P, 1n+p),
            Bool.or(Lifetime.sig_at(last, loop, Lifetime.sig_not(last, b), 1n+p),
              Bool.and(Lifetime.sig_at(last, loop, Lifetime.sig_not(last, a), 1n+p),
                life_since(last, loop, P, Lifetime.sig_not(last, a),
                  Lifetime.sig_not(last, b), p))))),
          life_triggered_dual_step(
            Lifetime.sig_at(last, loop, P, 1n+p),
            Lifetime.sig_at(last, loop, a, 1n+p),
            Lifetime.sig_at(last, loop, b, 1n+p),
            life_since(last, loop, P, Lifetime.sig_not(last, a),
              Lifetime.sig_not(last, b), p)),
          Equal.cong(Bool, Bool,
            x => Bool.not(Bool.and(Lifetime.sig_at(last, loop, P, 1n+p), x)),
            Bool.or(Bool.not(Lifetime.sig_at(last, loop, b, 1n+p)),
              Bool.and(Bool.not(Lifetime.sig_at(last, loop, a, 1n+p)),
                life_since(last, loop, P, Lifetime.sig_not(last, a),
                  Lifetime.sig_not(last, b), p))),
            Bool.or(Lifetime.sig_at(last, loop, Lifetime.sig_not(last, b), 1n+p),
              Bool.and(Lifetime.sig_at(last, loop, Lifetime.sig_not(last, a), 1n+p),
                life_since(last, loop, P, Lifetime.sig_not(last, a),
                  Lifetime.sig_not(last, b), p))),
            Lifetime.bool_or_congr(
              Bool.not(Lifetime.sig_at(last, loop, b, 1n+p)),
              Lifetime.sig_at(last, loop, Lifetime.sig_not(last, b), 1n+p),
              Bool.and(Bool.not(Lifetime.sig_at(last, loop, a, 1n+p)),
                life_since(last, loop, P, Lifetime.sig_not(last, a),
                  Lifetime.sig_not(last, b), p)),
              Bool.and(Lifetime.sig_at(last, loop, Lifetime.sig_not(last, a), 1n+p),
                life_since(last, loop, P, Lifetime.sig_not(last, a),
                  Lifetime.sig_not(last, b), p)),
              Equal.sym(Bool,
                Lifetime.sig_at(last, loop, Lifetime.sig_not(last, b), 1n+p),
                Bool.not(Lifetime.sig_at(last, loop, b, 1n+p)),
                Lifetime.sig_at_not(last, loop, b, 1n+p)),
              Equal.cong(Bool, Bool,
                u => Bool.and(u,
                       life_since(last, loop, P, Lifetime.sig_not(last, a),
                         Lifetime.sig_not(last, b), p)),
                Bool.not(Lifetime.sig_at(last, loop, a, 1n+p)),
                Lifetime.sig_at(last, loop, Lifetime.sig_not(last, a), 1n+p),
                Equal.sym(Bool,
                  Lifetime.sig_at(last, loop, Lifetime.sig_not(last, a), 1n+p),
                  Bool.not(Lifetime.sig_at(last, loop, a, 1n+p)),
                  Lifetime.sig_at_not(last, loop, a, 1n+p)))))))

# ---------------------------------------------------------------------------
# Lowering theorems to ordinary past operators (all 6 from Past.lean)
# ---------------------------------------------------------------------------

# [proof->req~behavioral-past-foundation~1]
def previous_lower(+last: Nat, +loop: FinLib.At(1n+last),
    +P: Lifetime.Sig(last), +a: Lifetime.Sig(last), +t: Nat) ->
    {life_previous(last, loop, P, a, t) ==
     previous_at(last, loop, Lifetime.sig_and(last, P, a), t) : Bool}:
  match t:
    case 0n: {==}
    case 1n+p:
      Equal.sym(Bool,
        Lifetime.sig_at(last, loop, Lifetime.sig_and(last, P, a), p),
        Bool.and(Lifetime.sig_at(last, loop, P, p), Lifetime.sig_at(last, loop, a, p)),
        Lifetime.sig_at_and(last, loop, P, a, p))

# [proof->req~behavioral-past-foundation~1]
def weak_previous_lower(+last: Nat, +loop: FinLib.At(1n+last),
    +P: Lifetime.Sig(last), +a: Lifetime.Sig(last), +t: Nat) ->
    {life_weak_previous(last, loop, P, a, t) ==
     Bool.not(previous_at(last, loop,
       Lifetime.sig_and(last, P, Lifetime.sig_not(last, a)), t)) : Bool}:
  match t:
    case 0n: {==}
    case 1n+p:
      Equal.trans(Bool,
        Logic.imp_bool(Lifetime.sig_at(last, loop, P, p), Lifetime.sig_at(last, loop, a, p)),
        Bool.not(Bool.and(Lifetime.sig_at(last, loop, P, p),
          Bool.not(Lifetime.sig_at(last, loop, a, p)))),
        Bool.not(Lifetime.sig_at(last, loop,
          Lifetime.sig_and(last, P, Lifetime.sig_not(last, a)), p)),
        Lifetime.imp_eq_not_and_not(
          Lifetime.sig_at(last, loop, P, p), Lifetime.sig_at(last, loop, a, p)),
        Equal.cong(Bool, Bool, x => Bool.not(x),
          Bool.and(Lifetime.sig_at(last, loop, P, p),
            Bool.not(Lifetime.sig_at(last, loop, a, p))),
          Lifetime.sig_at(last, loop,
            Lifetime.sig_and(last, P, Lifetime.sig_not(last, a)), p),
          Equal.trans(Bool,
            Bool.and(Lifetime.sig_at(last, loop, P, p),
              Bool.not(Lifetime.sig_at(last, loop, a, p))),
            Bool.and(Lifetime.sig_at(last, loop, P, p),
              Lifetime.sig_at(last, loop, Lifetime.sig_not(last, a), p)),
            Lifetime.sig_at(last, loop,
              Lifetime.sig_and(last, P, Lifetime.sig_not(last, a)), p),
            Equal.cong(Bool, Bool, u => Bool.and(Lifetime.sig_at(last, loop, P, p), u),
              Bool.not(Lifetime.sig_at(last, loop, a, p)),
              Lifetime.sig_at(last, loop, Lifetime.sig_not(last, a), p),
              Equal.sym(Bool,
                Lifetime.sig_at(last, loop, Lifetime.sig_not(last, a), p),
                Bool.not(Lifetime.sig_at(last, loop, a, p)),
                Lifetime.sig_at_not(last, loop, a, p))),
            Equal.sym(Bool,
              Lifetime.sig_at(last, loop,
                Lifetime.sig_and(last, P, Lifetime.sig_not(last, a)), p),
              Bool.and(Lifetime.sig_at(last, loop, P, p),
                Lifetime.sig_at(last, loop, Lifetime.sig_not(last, a), p)),
              Lifetime.sig_at_and(last, loop, P, Lifetime.sig_not(last, a), p)))))

def once_lower_step(+p: Bool, +a: Bool, +r: Bool) ->
    {Bool.and(p, Bool.or(a, r)) == Bool.or(Bool.and(p, a), Bool.and(p, r)) : Bool}:
  match p:
    case False{}: {==}
    case True{}: {==}

# [proof->req~behavioral-past-foundation~1]
def once_lower(+last: Nat, +loop: FinLib.At(1n+last),
    +P: Lifetime.Sig(last), +a: Lifetime.Sig(last), +t: Nat) ->
    {life_once(last, loop, P, a, t) ==
     since_at(last, loop, P, Lifetime.sig_and(last, P, a), t) : Bool}:
  match t:
    case 0n:
      Equal.sym(Bool,
        Lifetime.sig_at(last, loop, Lifetime.sig_and(last, P, a), 0n),
        Bool.and(Lifetime.sig_at(last, loop, P, 0n), Lifetime.sig_at(last, loop, a, 0n)),
        Lifetime.sig_at_and(last, loop, P, a, 0n))
    case 1n+p:
      Equal.trans(Bool,
        Bool.and(Lifetime.sig_at(last, loop, P, 1n+p),
          Bool.or(Lifetime.sig_at(last, loop, a, 1n+p), life_once(last, loop, P, a, p))),
        Bool.or(
          Bool.and(Lifetime.sig_at(last, loop, P, 1n+p), Lifetime.sig_at(last, loop, a, 1n+p)),
          Bool.and(Lifetime.sig_at(last, loop, P, 1n+p), life_once(last, loop, P, a, p))),
        Bool.or(
          Lifetime.sig_at(last, loop, Lifetime.sig_and(last, P, a), 1n+p),
          Bool.and(Lifetime.sig_at(last, loop, P, 1n+p),
            since_at(last, loop, P, Lifetime.sig_and(last, P, a), p))),
        once_lower_step(Lifetime.sig_at(last, loop, P, 1n+p),
          Lifetime.sig_at(last, loop, a, 1n+p), life_once(last, loop, P, a, p)),
        Lifetime.bool_or_congr(
          Bool.and(Lifetime.sig_at(last, loop, P, 1n+p), Lifetime.sig_at(last, loop, a, 1n+p)),
          Lifetime.sig_at(last, loop, Lifetime.sig_and(last, P, a), 1n+p),
          Bool.and(Lifetime.sig_at(last, loop, P, 1n+p), life_once(last, loop, P, a, p)),
          Bool.and(Lifetime.sig_at(last, loop, P, 1n+p),
            since_at(last, loop, P, Lifetime.sig_and(last, P, a), p)),
          Equal.sym(Bool,
            Lifetime.sig_at(last, loop, Lifetime.sig_and(last, P, a), 1n+p),
            Bool.and(Lifetime.sig_at(last, loop, P, 1n+p), Lifetime.sig_at(last, loop, a, 1n+p)),
            Lifetime.sig_at_and(last, loop, P, a, 1n+p)),
          Equal.cong(Bool, Bool, u => Bool.and(Lifetime.sig_at(last, loop, P, 1n+p), u),
            life_once(last, loop, P, a, p),
            since_at(last, loop, P, Lifetime.sig_and(last, P, a), p),
            once_lower(last, loop, P, a, p))))

# [proof->req~behavioral-past-foundation~1]
def historically_lower(+last: Nat, +loop: FinLib.At(1n+last),
    +P: Lifetime.Sig(last), +a: Lifetime.Sig(last), +t: Nat) ->
    {life_historically(last, loop, P, a, t) ==
     Bool.not(since_at(last, loop, P,
       Lifetime.sig_and(last, P, Lifetime.sig_not(last, a)), t)) : Bool}:
  Equal.trans(Bool,
    life_historically(last, loop, P, a, t),
    Bool.not(life_once(last, loop, P, Lifetime.sig_not(last, a), t)),
    Bool.not(since_at(last, loop, P,
      Lifetime.sig_and(last, P, Lifetime.sig_not(last, a)), t)),
    historically_dual(last, loop, P, a, t),
    Equal.cong(Bool, Bool, x => Bool.not(x),
      life_once(last, loop, P, Lifetime.sig_not(last, a), t),
      since_at(last, loop, P, Lifetime.sig_and(last, P, Lifetime.sig_not(last, a)), t),
      once_lower(last, loop, P, Lifetime.sig_not(last, a), t)))

def since_lower_step(+p: Bool, +a: Bool, +b: Bool, +r: Bool) ->
    {Bool.and(p, Bool.or(b, Bool.and(a, r))) ==
     Bool.or(Bool.and(p, b), Bool.and(Bool.and(p, a), r)) : Bool}:
  match p:
    case False{}: {==}
    case True{}: {==}

# [proof->req~behavioral-past-foundation~1]
def since_lower(+last: Nat, +loop: FinLib.At(1n+last),
    +P: Lifetime.Sig(last), +a: Lifetime.Sig(last), +b: Lifetime.Sig(last), +t: Nat) ->
    {life_since(last, loop, P, a, b, t) ==
     since_at(last, loop, Lifetime.sig_and(last, P, a),
       Lifetime.sig_and(last, P, b), t) : Bool}:
  match t:
    case 0n:
      Equal.sym(Bool,
        Lifetime.sig_at(last, loop, Lifetime.sig_and(last, P, b), 0n),
        Bool.and(Lifetime.sig_at(last, loop, P, 0n), Lifetime.sig_at(last, loop, b, 0n)),
        Lifetime.sig_at_and(last, loop, P, b, 0n))
    case 1n+p:
      Equal.trans(Bool,
        Bool.and(Lifetime.sig_at(last, loop, P, 1n+p),
          Bool.or(Lifetime.sig_at(last, loop, b, 1n+p),
            Bool.and(Lifetime.sig_at(last, loop, a, 1n+p),
              life_since(last, loop, P, a, b, p)))),
        Bool.or(
          Bool.and(Lifetime.sig_at(last, loop, P, 1n+p), Lifetime.sig_at(last, loop, b, 1n+p)),
          Bool.and(
            Bool.and(Lifetime.sig_at(last, loop, P, 1n+p), Lifetime.sig_at(last, loop, a, 1n+p)),
            life_since(last, loop, P, a, b, p))),
        Bool.or(
          Lifetime.sig_at(last, loop, Lifetime.sig_and(last, P, b), 1n+p),
          Bool.and(
            Lifetime.sig_at(last, loop, Lifetime.sig_and(last, P, a), 1n+p),
            since_at(last, loop, Lifetime.sig_and(last, P, a),
              Lifetime.sig_and(last, P, b), p))),
        since_lower_step(Lifetime.sig_at(last, loop, P, 1n+p),
          Lifetime.sig_at(last, loop, a, 1n+p),
          Lifetime.sig_at(last, loop, b, 1n+p),
          life_since(last, loop, P, a, b, p)),
        Lifetime.bool_or_congr(
          Bool.and(Lifetime.sig_at(last, loop, P, 1n+p), Lifetime.sig_at(last, loop, b, 1n+p)),
          Lifetime.sig_at(last, loop, Lifetime.sig_and(last, P, b), 1n+p),
          Bool.and(
            Bool.and(Lifetime.sig_at(last, loop, P, 1n+p), Lifetime.sig_at(last, loop, a, 1n+p)),
            life_since(last, loop, P, a, b, p)),
          Bool.and(
            Lifetime.sig_at(last, loop, Lifetime.sig_and(last, P, a), 1n+p),
            since_at(last, loop, Lifetime.sig_and(last, P, a),
              Lifetime.sig_and(last, P, b), p)),
          Equal.sym(Bool,
            Lifetime.sig_at(last, loop, Lifetime.sig_and(last, P, b), 1n+p),
            Bool.and(Lifetime.sig_at(last, loop, P, 1n+p), Lifetime.sig_at(last, loop, b, 1n+p)),
            Lifetime.sig_at_and(last, loop, P, b, 1n+p)),
          Lifetime.bool_and_congr(
            Bool.and(Lifetime.sig_at(last, loop, P, 1n+p), Lifetime.sig_at(last, loop, a, 1n+p)),
            Lifetime.sig_at(last, loop, Lifetime.sig_and(last, P, a), 1n+p),
            life_since(last, loop, P, a, b, p),
            since_at(last, loop, Lifetime.sig_and(last, P, a),
              Lifetime.sig_and(last, P, b), p),
            Equal.sym(Bool,
              Lifetime.sig_at(last, loop, Lifetime.sig_and(last, P, a), 1n+p),
              Bool.and(Lifetime.sig_at(last, loop, P, 1n+p), Lifetime.sig_at(last, loop, a, 1n+p)),
              Lifetime.sig_at_and(last, loop, P, a, 1n+p)),
            since_lower(last, loop, P, a, b, p))))

# [proof->req~behavioral-past-foundation~1]
def triggered_lower(+last: Nat, +loop: FinLib.At(1n+last),
    +P: Lifetime.Sig(last), +a: Lifetime.Sig(last), +b: Lifetime.Sig(last), +t: Nat) ->
    {life_triggered(last, loop, P, a, b, t) ==
     Bool.not(since_at(last, loop,
       Lifetime.sig_and(last, P, Lifetime.sig_not(last, a)),
       Lifetime.sig_and(last, P, Lifetime.sig_not(last, b)), t)) : Bool}:
  Equal.trans(Bool,
    life_triggered(last, loop, P, a, b, t),
    Bool.not(life_since(last, loop, P, Lifetime.sig_not(last, a),
      Lifetime.sig_not(last, b), t)),
    Bool.not(since_at(last, loop,
      Lifetime.sig_and(last, P, Lifetime.sig_not(last, a)),
      Lifetime.sig_and(last, P, Lifetime.sig_not(last, b)), t)),
    triggered_dual(last, loop, P, a, b, t),
    Equal.cong(Bool, Bool, x => Bool.not(x),
      life_since(last, loop, P, Lifetime.sig_not(last, a), Lifetime.sig_not(last, b), t),
      since_at(last, loop,
        Lifetime.sig_and(last, P, Lifetime.sig_not(last, a)),
        Lifetime.sig_and(last, P, Lifetime.sig_not(last, b)), t),
      since_lower(last, loop, P, Lifetime.sig_not(last, a), Lifetime.sig_not(last, b), t)))

# ---------------------------------------------------------------------------
# Absent-parent, single-step reset, and arbitrary multi-step gap forgetting
# ---------------------------------------------------------------------------

# [proof->req~behavioral-past-foundation~1]
def once_absent(+last: Nat, +loop: FinLib.At(1n+last),
    +P: Lifetime.Sig(last), +a: Lifetime.Sig(last), +t: Nat,
    hp: {Lifetime.sig_at(last, loop, P, t) == False{} : Bool}) ->
    {life_once(last, loop, P, a, t) == False{} : Bool}:
  match t:
    case 0n:
      %Equal.sym(Bool, Lifetime.sig_at(last, loop, P, 0n), False{}, hp) :
        {Bool.and(_, Lifetime.sig_at(last, loop, a, 0n)) == False{} : Bool}
      {==}
    case 1n+p:
      %Equal.sym(Bool, Lifetime.sig_at(last, loop, P, 1n+p), False{}, hp) :
        {Bool.and(_,
           Bool.or(Lifetime.sig_at(last, loop, a, 1n+p),
             life_once(last, loop, P, a, p))) == False{} : Bool}
      {==}

# [proof->req~behavioral-past-foundation~1]
def since_absent(+last: Nat, +loop: FinLib.At(1n+last),
    +P: Lifetime.Sig(last), +a: Lifetime.Sig(last), +b: Lifetime.Sig(last), +t: Nat,
    hp: {Lifetime.sig_at(last, loop, P, t) == False{} : Bool}) ->
    {life_since(last, loop, P, a, b, t) == False{} : Bool}:
  match t:
    case 0n:
      %Equal.sym(Bool, Lifetime.sig_at(last, loop, P, 0n), False{}, hp) :
        {Bool.and(_, Lifetime.sig_at(last, loop, b, 0n)) == False{} : Bool}
      {==}
    case 1n+p:
      %Equal.sym(Bool, Lifetime.sig_at(last, loop, P, 1n+p), False{}, hp) :
        {Bool.and(_,
           Bool.or(Lifetime.sig_at(last, loop, b, 1n+p),
             Bool.and(Lifetime.sig_at(last, loop, a, 1n+p),
               life_since(last, loop, P, a, b, p)))) == False{} : Bool}
      {==}

# [proof->req~behavioral-past-foundation~1]
def historically_absent(+last: Nat, +loop: FinLib.At(1n+last),
    +P: Lifetime.Sig(last), +a: Lifetime.Sig(last), +t: Nat,
    hp: {Lifetime.sig_at(last, loop, P, t) == False{} : Bool}) ->
    {life_historically(last, loop, P, a, t) == True{} : Bool}:
  match t:
    case 0n:
      %Equal.sym(Bool, Lifetime.sig_at(last, loop, P, 0n), False{}, hp) :
        {Logic.imp_bool(_, Lifetime.sig_at(last, loop, a, 0n)) == True{} : Bool}
      {==}
    case 1n+p:
      %Equal.sym(Bool, Lifetime.sig_at(last, loop, P, 1n+p), False{}, hp) :
        {Logic.imp_bool(_,
           Bool.and(Lifetime.sig_at(last, loop, a, 1n+p),
             life_historically(last, loop, P, a, p))) == True{} : Bool}
      {==}

# [proof->req~behavioral-past-foundation~1]
def triggered_absent(+last: Nat, +loop: FinLib.At(1n+last),
    +P: Lifetime.Sig(last), +a: Lifetime.Sig(last), +b: Lifetime.Sig(last), +t: Nat,
    hp: {Lifetime.sig_at(last, loop, P, t) == False{} : Bool}) ->
    {life_triggered(last, loop, P, a, b, t) == True{} : Bool}:
  match t:
    case 0n:
      %Equal.sym(Bool, Lifetime.sig_at(last, loop, P, 0n), False{}, hp) :
        {Logic.imp_bool(_, Lifetime.sig_at(last, loop, b, 0n)) == True{} : Bool}
      {==}
    case 1n+p:
      %Equal.sym(Bool, Lifetime.sig_at(last, loop, P, 1n+p), False{}, hp) :
        {Logic.imp_bool(_,
           Bool.and(Lifetime.sig_at(last, loop, b, 1n+p),
             Bool.or(Lifetime.sig_at(last, loop, a, 1n+p),
               life_triggered(last, loop, P, a, b, p)))) == True{} : Bool}
      {==}

# Direct match to Clafer/Behavioral/Past.lean::Lifetime.once_reset.
# [proof->req~behavioral-past-foundation~1]
def once_reset(+last: Nat, +loop: FinLib.At(1n+last),
    +P: Lifetime.Sig(last), +a: Lifetime.Sig(last), +t: Nat,
    hp: {Lifetime.sig_at(last, loop, P, t) == False{} : Bool}) ->
    {life_once(last, loop, P, a, 1n+t) ==
     Bool.and(Lifetime.sig_at(last, loop, P, 1n+t),
       Lifetime.sig_at(last, loop, a, 1n+t)) : Bool}:
  Equal.trans(Bool,
    Bool.and(Lifetime.sig_at(last, loop, P, 1n+t),
      Bool.or(Lifetime.sig_at(last, loop, a, 1n+t), life_once(last, loop, P, a, t))),
    Bool.and(Lifetime.sig_at(last, loop, P, 1n+t),
      Bool.or(Lifetime.sig_at(last, loop, a, 1n+t), False{})),
    Bool.and(Lifetime.sig_at(last, loop, P, 1n+t), Lifetime.sig_at(last, loop, a, 1n+t)),
    Equal.cong(Bool, Bool,
      x => Bool.and(Lifetime.sig_at(last, loop, P, 1n+t),
             Bool.or(Lifetime.sig_at(last, loop, a, 1n+t), x)),
      life_once(last, loop, P, a, t), False{},
      once_absent(last, loop, P, a, t, hp)),
    Equal.cong(Bool, Bool, x => Bool.and(Lifetime.sig_at(last, loop, P, 1n+t), x),
      Bool.or(Lifetime.sig_at(last, loop, a, 1n+t), False{}),
      Lifetime.sig_at(last, loop, a, 1n+t),
      Lifetime.bool_or_false_r(Lifetime.sig_at(last, loop, a, 1n+t))))

# Direct match to Clafer/Behavioral/Past.lean::Lifetime.since_reset.
# [proof->req~behavioral-past-foundation~1]
def since_reset(+last: Nat, +loop: FinLib.At(1n+last),
    +P: Lifetime.Sig(last), +a: Lifetime.Sig(last), +b: Lifetime.Sig(last), +t: Nat,
    hp: {Lifetime.sig_at(last, loop, P, t) == False{} : Bool}) ->
    {life_since(last, loop, P, a, b, 1n+t) ==
     Bool.and(Lifetime.sig_at(last, loop, P, 1n+t),
       Lifetime.sig_at(last, loop, b, 1n+t)) : Bool}:
  Equal.trans(Bool,
    Bool.and(Lifetime.sig_at(last, loop, P, 1n+t),
      Bool.or(Lifetime.sig_at(last, loop, b, 1n+t),
        Bool.and(Lifetime.sig_at(last, loop, a, 1n+t),
          life_since(last, loop, P, a, b, t)))),
    Bool.and(Lifetime.sig_at(last, loop, P, 1n+t),
      Bool.or(Lifetime.sig_at(last, loop, b, 1n+t), False{})),
    Bool.and(Lifetime.sig_at(last, loop, P, 1n+t), Lifetime.sig_at(last, loop, b, 1n+t)),
    Equal.cong(Bool, Bool,
      x => Bool.and(Lifetime.sig_at(last, loop, P, 1n+t),
             Bool.or(Lifetime.sig_at(last, loop, b, 1n+t), x)),
      Bool.and(Lifetime.sig_at(last, loop, a, 1n+t), life_since(last, loop, P, a, b, t)),
      False{},
      Equal.trans(Bool,
        Bool.and(Lifetime.sig_at(last, loop, a, 1n+t), life_since(last, loop, P, a, b, t)),
        Bool.and(Lifetime.sig_at(last, loop, a, 1n+t), False{}),
        False{},
        Equal.cong(Bool, Bool, x => Bool.and(Lifetime.sig_at(last, loop, a, 1n+t), x),
          life_since(last, loop, P, a, b, t), False{},
          since_absent(last, loop, P, a, b, t, hp)),
        Lifetime.bool_and_false_r(Lifetime.sig_at(last, loop, a, 1n+t)))),
    Equal.cong(Bool, Bool, x => Bool.and(Lifetime.sig_at(last, loop, P, 1n+t), x),
      Bool.or(Lifetime.sig_at(last, loop, b, 1n+t), False{}),
      Lifetime.sig_at(last, loop, b, 1n+t),
      Lifetime.bool_or_false_r(Lifetime.sig_at(last, loop, b, 1n+t))))

# Multi-step gap forgetfulness: when `gap <= t`, `P(gap) == False`, and `a1`/`a2`
# agree on `(gap, t]`, `life_once(P, a1, t) == life_once(P, a2, t)`.
def le_zero_eq(+n: Nat, h: NatLib.Le(n, 0n)) -> {n == 0n : Nat}:
  match n:
    case 0n: {==}
    case 1n+p: Logic.false_eq_true_absurd(h, {1n+p == 0n : Nat})

def signals_agree_after_unfold(+last: Nat, +loop: FinLib.At(1n+last),
    +a1: Lifetime.Sig(last), +a2: Lifetime.Sig(last),
    +gap: Nat, +p: Nat,
    hlt: NatLib.Lt(gap, 1n+p),
    hagree: {signals_agree_after(last, loop, a1, a2, gap, 1n+p) == True{} : Bool}) ->
    {Bool.and(
       Logic.bool_eq(Lifetime.sig_at(last, loop, a1, 1n+p),
         Lifetime.sig_at(last, loop, a2, 1n+p)),
       signals_agree_after(last, loop, a1, a2, gap, p)) == True{} : Bool}:
  %hlt :
    {signals_agree_after_step(last, loop, a1, a2, p, _,
       signals_agree_after(last, loop, a1, a2, gap, p)) == True{} : Bool}
  hagree

def once_reset_after_gap_split(+last: Nat, +loop: FinLib.At(1n+last),
    +P: Lifetime.Sig(last), +a1: Lifetime.Sig(last), +a2: Lifetime.Sig(last),
    +gap: Nat, +p: Nat,
    hle: NatLib.Le(gap, 1n+p),
    hgap: {Lifetime.sig_at(last, loop, P, gap) == False{} : Bool},
    hagree: {signals_agree_after(last, loop, a1, a2, gap, 1n+p) == True{} : Bool},
    cmp: Logic.OrData(NatLib.Le(1n+p, gap), NatLib.Lt(gap, 1n+p)),
    ih: NatLib.Le(gap, p) ->
        {signals_agree_after(last, loop, a1, a2, gap, p) == True{} : Bool} ->
        {life_once(last, loop, P, a1, p) == life_once(last, loop, P, a2, p) : Bool}) ->
    {life_once(last, loop, P, a1, 1n+p) == life_once(last, loop, P, a2, 1n+p) : Bool}:
  match cmp:
    case Inl{hge}:
      eq = NatLib.le_antisym(gap, 1n+p, hle, hge)
      +hp_false = Equal.trans(Bool,
        Lifetime.sig_at(last, loop, P, 1n+p),
        Lifetime.sig_at(last, loop, P, gap),
        False{},
        Equal.cong(Nat, Bool, k => Lifetime.sig_at(last, loop, P, k),
          1n+p, gap, Equal.sym(Nat, gap, 1n+p, eq)),
        hgap)
      Equal.trans(Bool,
        life_once(last, loop, P, a1, 1n+p),
        False{},
        life_once(last, loop, P, a2, 1n+p),
        once_absent(last, loop, P, a1, 1n+p, hp_false),
        Equal.sym(Bool, life_once(last, loop, P, a2, 1n+p), False{},
          once_absent(last, loop, P, a2, 1n+p, hp_false)))
    case Inr{+hlt}:
      +hpair = signals_agree_after_unfold(last, loop, a1, a2, gap, p, hlt, hagree)
      ha_eq = Logic.bool_eq_sound(
        Lifetime.sig_at(last, loop, a1, 1n+p),
        Lifetime.sig_at(last, loop, a2, 1n+p),
        Logic.and_left(
          Logic.bool_eq(Lifetime.sig_at(last, loop, a1, 1n+p),
            Lifetime.sig_at(last, loop, a2, 1n+p)),
          signals_agree_after(last, loop, a1, a2, gap, p),
          hpair))
      hrest = Logic.and_right(
        Logic.bool_eq(Lifetime.sig_at(last, loop, a1, 1n+p),
          Lifetime.sig_at(last, loop, a2, 1n+p)),
        signals_agree_after(last, loop, a1, a2, gap, p),
        hpair)
      Equal.cong(Bool, Bool, x => Bool.and(Lifetime.sig_at(last, loop, P, 1n+p), x),
        Bool.or(Lifetime.sig_at(last, loop, a1, 1n+p), life_once(last, loop, P, a1, p)),
        Bool.or(Lifetime.sig_at(last, loop, a2, 1n+p), life_once(last, loop, P, a2, p)),
        Lifetime.bool_or_congr(
          Lifetime.sig_at(last, loop, a1, 1n+p),
          Lifetime.sig_at(last, loop, a2, 1n+p),
          life_once(last, loop, P, a1, p),
          life_once(last, loop, P, a2, p),
          ha_eq,
          ih(hlt, hrest)))

# [proof->req~behavioral-past-foundation~1]
def once_reset_after_gap(+last: Nat, +loop: FinLib.At(1n+last),
    +P: Lifetime.Sig(last), +a1: Lifetime.Sig(last), +a2: Lifetime.Sig(last),
    +gap: Nat, +t: Nat,
    hle: NatLib.Le(gap, t),
    +hgap: {Lifetime.sig_at(last, loop, P, gap) == False{} : Bool},
    hagree: {signals_agree_after(last, loop, a1, a2, gap, t) == True{} : Bool}) ->
    {life_once(last, loop, P, a1, t) == life_once(last, loop, P, a2, t) : Bool}:
  match t:
    case 0n:
      eq0 = le_zero_eq(gap, hle)
      +hp0 = Equal.trans(Bool,
        Lifetime.sig_at(last, loop, P, 0n),
        Lifetime.sig_at(last, loop, P, gap),
        False{},
        Equal.cong(Nat, Bool, k => Lifetime.sig_at(last, loop, P, k),
          0n, gap, Equal.sym(Nat, gap, 0n, eq0)),
        hgap)
      Equal.trans(Bool,
        life_once(last, loop, P, a1, 0n),
        False{},
        life_once(last, loop, P, a2, 0n),
        once_absent(last, loop, P, a1, 0n, hp0),
        Equal.sym(Bool, life_once(last, loop, P, a2, 0n), False{},
          once_absent(last, loop, P, a2, 0n, hp0)))
    case 1n+p:
      once_reset_after_gap_split(last, loop, P, a1, a2, gap, p, hle, hgap, hagree,
        NatLib.le_or_gt(1n+p, gap),
        hle_p => hagree_p =>
          once_reset_after_gap(last, loop, P, a1, a2, gap, p, hle_p, hgap, hagree_p))

def since_reset_after_gap_split(+last: Nat, +loop: FinLib.At(1n+last),
    +P: Lifetime.Sig(last),
    +a1: Lifetime.Sig(last), +a2: Lifetime.Sig(last),
    +b1: Lifetime.Sig(last), +b2: Lifetime.Sig(last),
    +gap: Nat, +p: Nat,
    hle: NatLib.Le(gap, 1n+p),
    hgap: {Lifetime.sig_at(last, loop, P, gap) == False{} : Bool},
    ha: {signals_agree_after(last, loop, a1, a2, gap, 1n+p) == True{} : Bool},
    hb: {signals_agree_after(last, loop, b1, b2, gap, 1n+p) == True{} : Bool},
    cmp: Logic.OrData(NatLib.Le(1n+p, gap), NatLib.Lt(gap, 1n+p)),
    ih: NatLib.Le(gap, p) ->
        {signals_agree_after(last, loop, a1, a2, gap, p) == True{} : Bool} ->
        {signals_agree_after(last, loop, b1, b2, gap, p) == True{} : Bool} ->
        {life_since(last, loop, P, a1, b1, p) == life_since(last, loop, P, a2, b2, p) : Bool}) ->
    {life_since(last, loop, P, a1, b1, 1n+p) == life_since(last, loop, P, a2, b2, 1n+p) : Bool}:
  match cmp:
    case Inl{hge}:
      eq = NatLib.le_antisym(gap, 1n+p, hle, hge)
      +hp_false = Equal.trans(Bool,
        Lifetime.sig_at(last, loop, P, 1n+p),
        Lifetime.sig_at(last, loop, P, gap),
        False{},
        Equal.cong(Nat, Bool, k => Lifetime.sig_at(last, loop, P, k),
          1n+p, gap, Equal.sym(Nat, gap, 1n+p, eq)),
        hgap)
      Equal.trans(Bool,
        life_since(last, loop, P, a1, b1, 1n+p),
        False{},
        life_since(last, loop, P, a2, b2, 1n+p),
        since_absent(last, loop, P, a1, b1, 1n+p, hp_false),
        Equal.sym(Bool, life_since(last, loop, P, a2, b2, 1n+p), False{},
          since_absent(last, loop, P, a2, b2, 1n+p, hp_false)))
    case Inr{+hlt}:
      +hpa = signals_agree_after_unfold(last, loop, a1, a2, gap, p, hlt, ha)
      +hpb = signals_agree_after_unfold(last, loop, b1, b2, gap, p, hlt, hb)
      ha_eq = Logic.bool_eq_sound(
        Lifetime.sig_at(last, loop, a1, 1n+p),
        Lifetime.sig_at(last, loop, a2, 1n+p),
        Logic.and_left(
          Logic.bool_eq(Lifetime.sig_at(last, loop, a1, 1n+p),
            Lifetime.sig_at(last, loop, a2, 1n+p)),
          signals_agree_after(last, loop, a1, a2, gap, p),
          hpa))
      hb_eq = Logic.bool_eq_sound(
        Lifetime.sig_at(last, loop, b1, 1n+p),
        Lifetime.sig_at(last, loop, b2, 1n+p),
        Logic.and_left(
          Logic.bool_eq(Lifetime.sig_at(last, loop, b1, 1n+p),
            Lifetime.sig_at(last, loop, b2, 1n+p)),
          signals_agree_after(last, loop, b1, b2, gap, p),
          hpb))
      ha_rest = Logic.and_right(
        Logic.bool_eq(Lifetime.sig_at(last, loop, a1, 1n+p),
          Lifetime.sig_at(last, loop, a2, 1n+p)),
        signals_agree_after(last, loop, a1, a2, gap, p),
        hpa)
      hb_rest = Logic.and_right(
        Logic.bool_eq(Lifetime.sig_at(last, loop, b1, 1n+p),
          Lifetime.sig_at(last, loop, b2, 1n+p)),
        signals_agree_after(last, loop, b1, b2, gap, p),
        hpb)
      Equal.cong(Bool, Bool, x => Bool.and(Lifetime.sig_at(last, loop, P, 1n+p), x),
        Bool.or(Lifetime.sig_at(last, loop, b1, 1n+p),
          Bool.and(Lifetime.sig_at(last, loop, a1, 1n+p), life_since(last, loop, P, a1, b1, p))),
        Bool.or(Lifetime.sig_at(last, loop, b2, 1n+p),
          Bool.and(Lifetime.sig_at(last, loop, a2, 1n+p), life_since(last, loop, P, a2, b2, p))),
        Lifetime.bool_or_congr(
          Lifetime.sig_at(last, loop, b1, 1n+p),
          Lifetime.sig_at(last, loop, b2, 1n+p),
          Bool.and(Lifetime.sig_at(last, loop, a1, 1n+p), life_since(last, loop, P, a1, b1, p)),
          Bool.and(Lifetime.sig_at(last, loop, a2, 1n+p), life_since(last, loop, P, a2, b2, p)),
          hb_eq,
          Lifetime.bool_and_congr(
            Lifetime.sig_at(last, loop, a1, 1n+p),
            Lifetime.sig_at(last, loop, a2, 1n+p),
            life_since(last, loop, P, a1, b1, p),
            life_since(last, loop, P, a2, b2, p),
            ha_eq,
            ih(hlt, ha_rest, hb_rest))))

# [proof->req~behavioral-past-foundation~1]
def since_reset_after_gap(+last: Nat, +loop: FinLib.At(1n+last),
    +P: Lifetime.Sig(last),
    +a1: Lifetime.Sig(last), +a2: Lifetime.Sig(last),
    +b1: Lifetime.Sig(last), +b2: Lifetime.Sig(last),
    +gap: Nat, +t: Nat,
    hle: NatLib.Le(gap, t),
    +hgap: {Lifetime.sig_at(last, loop, P, gap) == False{} : Bool},
    ha: {signals_agree_after(last, loop, a1, a2, gap, t) == True{} : Bool},
    hb: {signals_agree_after(last, loop, b1, b2, gap, t) == True{} : Bool}) ->
    {life_since(last, loop, P, a1, b1, t) == life_since(last, loop, P, a2, b2, t) : Bool}:
  match t:
    case 0n:
      eq0 = le_zero_eq(gap, hle)
      +hp0 = Equal.trans(Bool,
        Lifetime.sig_at(last, loop, P, 0n),
        Lifetime.sig_at(last, loop, P, gap),
        False{},
        Equal.cong(Nat, Bool, k => Lifetime.sig_at(last, loop, P, k),
          0n, gap, Equal.sym(Nat, gap, 0n, eq0)),
        hgap)
      Equal.trans(Bool,
        life_since(last, loop, P, a1, b1, 0n),
        False{},
        life_since(last, loop, P, a2, b2, 0n),
        since_absent(last, loop, P, a1, b1, 0n, hp0),
        Equal.sym(Bool, life_since(last, loop, P, a2, b2, 0n), False{},
          since_absent(last, loop, P, a2, b2, 0n, hp0)))
    case 1n+p:
      since_reset_after_gap_split(last, loop, P, a1, a2, b1, b2, gap, p, hle, hgap, ha, hb,
        NatLib.le_or_gt(1n+p, gap),
        hle_p => ha_p => hb_p =>
          since_reset_after_gap(last, loop, P, a1, a2, b1, b2, gap, p, hle_p, hgap, ha_p, hb_p))

# ---------------------------------------------------------------------------
# Permanent-parent simplifications (Clafer/Behavioral/Past.lean lines 163–186)
# ---------------------------------------------------------------------------

# [proof->req~behavioral-past-foundation~1]
def life_previous_true(+last: Nat, +loop: FinLib.At(1n+last),
    +a: Lifetime.Sig(last), +t: Nat) ->
    {life_previous(last, loop, Lifetime.sig_const(last, True{}), a, t) ==
     previous_at(last, loop, a, t) : Bool}:
  match t:
    case 0n: {==}
    case 1n+p:
      %Equal.sym(Bool, Lifetime.sig_at(last, loop, Lifetime.sig_const(last, True{}), p), True{},
        Lifetime.sig_at_const(last, loop, True{}, p)) :
        {Bool.and(_, Lifetime.sig_at(last, loop, a, p)) == Lifetime.sig_at(last, loop, a, p) : Bool}
      {==}

def life_weak_previous_true(+last: Nat, +loop: FinLib.At(1n+last),
    +a: Lifetime.Sig(last), +t: Nat) ->
    {life_weak_previous(last, loop, Lifetime.sig_const(last, True{}), a, t) ==
     weak_previous_at(last, loop, a, t) : Bool}:
  match t:
    case 0n: {==}
    case 1n+p:
      %Equal.sym(Bool, Lifetime.sig_at(last, loop, Lifetime.sig_const(last, True{}), p), True{},
        Lifetime.sig_at_const(last, loop, True{}, p)) :
        {Logic.imp_bool(_, Lifetime.sig_at(last, loop, a, p)) ==
         Lifetime.sig_at(last, loop, a, p) : Bool}
      {==}

def life_once_true(+last: Nat, +loop: FinLib.At(1n+last),
    +a: Lifetime.Sig(last), +t: Nat) ->
    {life_once(last, loop, Lifetime.sig_const(last, True{}), a, t) ==
     once_at(last, loop, a, t) : Bool}:
  match t:
    case 0n:
      %Equal.sym(Bool, Lifetime.sig_at(last, loop, Lifetime.sig_const(last, True{}), 0n), True{},
        Lifetime.sig_at_const(last, loop, True{}, 0n)) :
        {Bool.and(_, Lifetime.sig_at(last, loop, a, 0n)) ==
         Lifetime.sig_at(last, loop, a, 0n) : Bool}
      {==}
    case 1n+p:
      %Equal.sym(Bool, Lifetime.sig_at(last, loop, Lifetime.sig_const(last, True{}), 1n+p), True{},
        Lifetime.sig_at_const(last, loop, True{}, 1n+p)) :
        {Bool.and(_,
           Bool.or(Lifetime.sig_at(last, loop, a, 1n+p),
             life_once(last, loop, Lifetime.sig_const(last, True{}), a, p))) ==
         Bool.or(Lifetime.sig_at(last, loop, a, 1n+p), once_at(last, loop, a, p)) : Bool}
      Equal.cong(Bool, Bool, x => Bool.or(Lifetime.sig_at(last, loop, a, 1n+p), x),
        life_once(last, loop, Lifetime.sig_const(last, True{}), a, p),
        once_at(last, loop, a, p),
        life_once_true(last, loop, a, p))

def life_historically_true(+last: Nat, +loop: FinLib.At(1n+last),
    +a: Lifetime.Sig(last), +t: Nat) ->
    {life_historically(last, loop, Lifetime.sig_const(last, True{}), a, t) ==
     historically_at(last, loop, a, t) : Bool}:
  match t:
    case 0n:
      %Equal.sym(Bool, Lifetime.sig_at(last, loop, Lifetime.sig_const(last, True{}), 0n), True{},
        Lifetime.sig_at_const(last, loop, True{}, 0n)) :
        {Logic.imp_bool(_, Lifetime.sig_at(last, loop, a, 0n)) ==
         Lifetime.sig_at(last, loop, a, 0n) : Bool}
      {==}
    case 1n+p:
      %Equal.sym(Bool, Lifetime.sig_at(last, loop, Lifetime.sig_const(last, True{}), 1n+p), True{},
        Lifetime.sig_at_const(last, loop, True{}, 1n+p)) :
        {Logic.imp_bool(_,
           Bool.and(Lifetime.sig_at(last, loop, a, 1n+p),
             life_historically(last, loop, Lifetime.sig_const(last, True{}), a, p))) ==
         Bool.and(Lifetime.sig_at(last, loop, a, 1n+p), historically_at(last, loop, a, p)) : Bool}
      Equal.cong(Bool, Bool, x => Bool.and(Lifetime.sig_at(last, loop, a, 1n+p), x),
        life_historically(last, loop, Lifetime.sig_const(last, True{}), a, p),
        historically_at(last, loop, a, p),
        life_historically_true(last, loop, a, p))

def life_since_true(+last: Nat, +loop: FinLib.At(1n+last),
    +a: Lifetime.Sig(last), +b: Lifetime.Sig(last), +t: Nat) ->
    {life_since(last, loop, Lifetime.sig_const(last, True{}), a, b, t) ==
     since_at(last, loop, a, b, t) : Bool}:
  match t:
    case 0n:
      %Equal.sym(Bool, Lifetime.sig_at(last, loop, Lifetime.sig_const(last, True{}), 0n), True{},
        Lifetime.sig_at_const(last, loop, True{}, 0n)) :
        {Bool.and(_, Lifetime.sig_at(last, loop, b, 0n)) ==
         Lifetime.sig_at(last, loop, b, 0n) : Bool}
      {==}
    case 1n+p:
      %Equal.sym(Bool, Lifetime.sig_at(last, loop, Lifetime.sig_const(last, True{}), 1n+p), True{},
        Lifetime.sig_at_const(last, loop, True{}, 1n+p)) :
        {Bool.and(_,
           Bool.or(Lifetime.sig_at(last, loop, b, 1n+p),
             Bool.and(Lifetime.sig_at(last, loop, a, 1n+p),
               life_since(last, loop, Lifetime.sig_const(last, True{}), a, b, p)))) ==
         Bool.or(Lifetime.sig_at(last, loop, b, 1n+p),
           Bool.and(Lifetime.sig_at(last, loop, a, 1n+p), since_at(last, loop, a, b, p))) : Bool}
      Equal.cong(Bool, Bool,
        x => Bool.or(Lifetime.sig_at(last, loop, b, 1n+p),
               Bool.and(Lifetime.sig_at(last, loop, a, 1n+p), x)),
        life_since(last, loop, Lifetime.sig_const(last, True{}), a, b, p),
        since_at(last, loop, a, b, p),
        life_since_true(last, loop, a, b, p))

def life_triggered_true(+last: Nat, +loop: FinLib.At(1n+last),
    +a: Lifetime.Sig(last), +b: Lifetime.Sig(last), +t: Nat) ->
    {life_triggered(last, loop, Lifetime.sig_const(last, True{}), a, b, t) ==
     triggered_at(last, loop, a, b, t) : Bool}:
  match t:
    case 0n:
      %Equal.sym(Bool, Lifetime.sig_at(last, loop, Lifetime.sig_const(last, True{}), 0n), True{},
        Lifetime.sig_at_const(last, loop, True{}, 0n)) :
        {Logic.imp_bool(_, Lifetime.sig_at(last, loop, b, 0n)) ==
         Lifetime.sig_at(last, loop, b, 0n) : Bool}
      {==}
    case 1n+p:
      %Equal.sym(Bool, Lifetime.sig_at(last, loop, Lifetime.sig_const(last, True{}), 1n+p), True{},
        Lifetime.sig_at_const(last, loop, True{}, 1n+p)) :
        {Logic.imp_bool(_,
           Bool.and(Lifetime.sig_at(last, loop, b, 1n+p),
             Bool.or(Lifetime.sig_at(last, loop, a, 1n+p),
               life_triggered(last, loop, Lifetime.sig_const(last, True{}), a, b, p)))) ==
         Bool.and(Lifetime.sig_at(last, loop, b, 1n+p),
           Bool.or(Lifetime.sig_at(last, loop, a, 1n+p),
             triggered_at(last, loop, a, b, p))) : Bool}
      Equal.cong(Bool, Bool,
        x => Bool.and(Lifetime.sig_at(last, loop, b, 1n+p),
               Bool.or(Lifetime.sig_at(last, loop, a, 1n+p), x)),
        life_triggered(last, loop, Lifetime.sig_const(last, True{}), a, b, p),
        triggered_at(last, loop, a, b, p),
        life_triggered_true(last, loop, a, b, p))
