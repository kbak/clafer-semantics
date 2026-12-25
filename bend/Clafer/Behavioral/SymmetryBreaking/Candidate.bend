import Base
import ../../../Common/Logic.bend as Logic
import ./SymmetryBreaking.bend as SB
import ./Examples.bend as Ex

# Candidate multi-parent `Releases` symmetry-breaking checker (#444).
# Single-site mutation target: replacing `Logic.imp_bool(c, ok)` with unconditional `ok`
# in `release_guard` turns `(prev /\ (curr -> ok)) R (curr -> prev /\ ok)` into the
# unsound `(prev /\ ok) R (curr -> prev /\ ok)`, breaking universal law
# `Laws.candidate_releases_mp_exact` and flipping obs 4 (`sib_sorted_trace`) from 1 to 0.

# [impl->req~behavioral-identities~1]
def release_guard(+p: Bool, +c: Bool, +ok: Bool) -> Bool:
  Bool.and(p, Logic.imp_bool(c, ok))

# [impl->req~behavioral-identities~1]
def releases_mp(+tr: List<&2, SB.PairBool>, +ok: Bool) -> Bool:
  match tr:
    case Nil{}: True{}
    case SB.PairBool{p, c} <> rest:
      Bool.and(
        Logic.imp_bool(c, Bool.and(p, ok)),
        Bool.or(release_guard(p, c, ok), releases_mp(rest, ok)))

def multi_parent_ordered3(+tr: SB.Trace3) -> Bool:
  match tr:
    case SB.Trace3{SB.TriplePar{p0, p1, p2}, steps}:
      Bool.and(
        releases_mp(SB.proj01(steps), SB.par_lt(p0, p1)),
        releases_mp(SB.proj12(steps), SB.par_lt(p1, p2)))

def obs_sorted_mp_and_counts() -> Bool:
  Bool.and(
    multi_parent_ordered3(Ex.sib_sorted_trace()),
    SB.trace_counts_eq(
      SB.trace3_steps(Ex.sib_sorted_trace()),
      SB.trace3_steps(Ex.sib_unsorted_trace())))
