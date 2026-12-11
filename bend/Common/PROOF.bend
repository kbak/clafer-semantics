import Base
import ./LAWS.bend as Laws
import ./Logic.bend as Logic
import ./Nat.bend as NatLib
import ./Int.bend as IntLib
import ./Fin.bend as FinLib
import ./List.bend as ListLib

def Laws.bool_eq_refl(a):
  Logic.bool_eq_refl(a)

def Laws.bool_eq_sound(a, b, h):
  Logic.bool_eq_sound(a, b, h)

def Laws.bool_eq_complete(a, b, h):
  Logic.bool_eq_complete(a, b, h)

def Laws.true_unique(b, p, q):
  Logic.true_unique(b, p, q)

def Laws.nat_eq_refl(a):
  NatLib.nat_eq_refl(a)

def Laws.nat_eq_sound(a, b, h):
  NatLib.nat_eq_sound(a, b, h)

def Laws.nat_eq_complete(a, b, h):
  NatLib.nat_eq_complete(a, b, h)

def Laws.le_sound(a, b, h):
  NatLib.le_sound(a, b, h)

def Laws.le_complete(a, b, h):
  NatLib.le_complete(a, b, h)

def Laws.in_range_sound(r, k, h):
  NatLib.in_range_sound(r, k, h)

def Laws.in_range_complete(r, k, cr):
  NatLib.in_range_complete(r, k, cr)

def Laws.int_eq_refl(a):
  IntLib.int_eq_refl(a)

def Laws.int_eq_sound(a, b, h):
  IntLib.int_eq_sound(a, b, h)

def Laws.int_eq_complete(a, b, h):
  IntLib.int_eq_complete(a, b, h)

def Laws.int_tdiv_zero(a):
  IntLib.int_tdiv_zero(a)

def Laws.fin_eq_refl(n, i):
  FinLib.fin_eq_refl(n, i)

def Laws.fin_eq_sound(n, i, j, h):
  FinLib.fin_eq_sound(n, i, j, h)

def Laws.fin_eq_complete(n, i, j, h):
  FinLib.fin_eq_complete(n, i, j, h)

def Laws.vec_ext(A, n, xs, ys, eqs):
  FinLib.vec_ext(A, n, xs, ys, eqs)

def Laws.str_eq_refl(a):
  ListLib.str_eq_refl(a)

def Laws.candidate_range_exact():
  {==}

def Laws.observations():
  {==}
