import Base
import ./LAWS.bend as Laws
import ./Trace.bend as Trace
import ./Snapshot.bend as Snapshot
import ./Lifetime.bend as Lifetime
import ./Past.bend as Past

def Laws.parent_stable(n, nu, last, tr, i, j, p, q, x, hi, hj):
  Trace.parent_stable(n, nu, last, tr, i, j, p, q, x, hi, hj)

def Laws.end_then_start(n, nu, last, tr, t, x, k, hend, hlive):
  Trace.end_then_start(n, nu, last, tr, t, x, k, hend, hlive)

def Laws.root_starts_iff_zero(n, nu, last, core, tr, t, hv):
  Trace.root_starts_iff_zero(n, nu, last, core, tr, t, hv)

def Laws.root_never_ends(n, nu, last, core, tr, t, hv):
  Trace.root_never_ends(n, nu, last, core, tr, t, hv)

def Laws.constant_starts_iff_zero(n, nu, core, cand, t, x):
  Snapshot.constant_starts_iff_zero(n, nu, core, cand, t, x)

def Laws.constant_never_ends(n, nu, core, cand, t, x):
  Snapshot.constant_never_ends(n, nu, core, cand, t, x)

def Laws.constant_valid_of_check(n, nu, core, cand, hwf, hsupp, hchk):
  Snapshot.constant_valid_of_check(n, nu, core, cand, hwf, hsupp, hchk)

def Laws.next_lower(last, loop, P, a, t):
  Lifetime.next_lower(last, loop, P, a, t)

def Laws.eventually_lower(last, loop, P, a, t):
  Lifetime.eventually_lower(last, loop, P, a, t)

def Laws.always_lower(last, loop, P, a, t):
  Lifetime.always_lower(last, loop, P, a, t)

def Laws.until_lower(last, loop, P, a, b, t):
  Lifetime.until_lower(last, loop, P, a, b, t)

def Laws.eventually_cancel(last, loop, P, a, d, t, hd, hgap):
  Lifetime.eventually_cancel(last, loop, P, a, d, t, hd, hgap)

def Laws.always_before_end(last, loop, P, a, d, t, hd, hgap):
  Lifetime.always_before_end(last, loop, P, a, d, t, hd, hgap)

def Laws.previous_dual(last, loop, P, a, t):
  Past.previous_dual(last, loop, P, a, t)

def Laws.historically_dual(last, loop, P, a, t):
  Past.historically_dual(last, loop, P, a, t)

def Laws.triggered_dual(last, loop, P, a, b, t):
  Past.triggered_dual(last, loop, P, a, b, t)

def Laws.once_lower(last, loop, P, a, t):
  Past.once_lower(last, loop, P, a, t)

def Laws.once_reset(last, loop, P, a, t, hp):
  Past.once_reset(last, loop, P, a, t, hp)

def Laws.lifetime_always_stops_at_gap():
  {==}

def Laws.observations():
  {==}
