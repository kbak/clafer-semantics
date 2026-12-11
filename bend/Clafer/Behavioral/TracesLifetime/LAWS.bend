import Base
import ../../../Common/Nat.bend as NatLib
import ../../../Common/Fin.bend as FinLib
import ../../Core/MCS.bend as MCS
import ../../Verification/Semantics.bend as Semantics
import ../../Verification/Finite.bend as Finite
import ./Trace.bend as Trace
import ./Snapshot.bend as Snapshot
import ./Lifetime.bend as Lifetime
import ./Past.bend as Past
import ./Candidate.bend as Candidate
import ./Comparison.bend as Comparison

# V2-06 Clafer/Behavioral/TracesLifetime semantic laws
# (20 laws matching bend/check.py::BEHAVIORAL_TRACES_SPEC.laws).

# [proof->req~behavioral-identities~1]
law parent_stable:
  for +n: Nat
  for +nu: Nat
  for +last: Nat
  for +tr: Trace.LassoTrace<n, nu, last>
  for +i: Nat
  for +j: Nat
  for +p: FinLib.At(nu)
  for +q: FinLib.At(nu)
  for +x: FinLib.At(nu)
  for hi: {Trace.parent_at(n, nu, last, tr, i, p, x) == True{} : Bool}
  for hj: {Trace.parent_at(n, nu, last, tr, j, q, x) == True{} : Bool}
  {p == q : FinLib.At(nu)}

# [proof->req~behavioral-traces~1]
law end_then_start:
  for +n: Nat
  for +nu: Nat
  for +last: Nat
  for +tr: Trace.LassoTrace<n, nu, last>
  for +t: Nat
  for +x: FinLib.At(nu)
  for +k: Nat
  for hend: {Trace.ends_at(n, nu, last, tr, t, x) == True{} : Bool}
  for hlive: {Trace.is_live_at(n, nu, last, tr, Nat.add(1n+t, k), x) == True{} : Bool}
  Trace.ExistsStartAfter<n, nu, last, tr, t, k, x>

# [proof->req~behavioral-traces~1]
law root_starts_iff_zero:
  for +n: Nat
  for +nu: Nat
  for +last: Nat
  for +core: MCS.EffectiveCore<n>
  for +tr: Trace.LassoTrace<n, nu, last>
  for +t: Nat
  for +hv: {Trace.trace_valid_bool(n, nu, last, core, tr) == True{} : Bool}
  {Trace.starts_at(n, nu, last, tr, t, Trace.ids_root(n, nu, Trace.trace_ids(n, nu, last, tr))) ==
   NatLib.nat_eq(t, 0n) : Bool}

# [proof->req~behavioral-traces~1]
law root_never_ends:
  for +n: Nat
  for +nu: Nat
  for +last: Nat
  for +core: MCS.EffectiveCore<n>
  for +tr: Trace.LassoTrace<n, nu, last>
  for +t: Nat
  for +hv: {Trace.trace_valid_bool(n, nu, last, core, tr) == True{} : Bool}
  {Trace.ends_at(n, nu, last, tr, t, Trace.ids_root(n, nu, Trace.trace_ids(n, nu, last, tr))) ==
   False{} : Bool}

# [proof->req~behavioral-traces~1]
law constant_starts_iff_zero:
  for +n: Nat
  for +nu: Nat
  for +core: MCS.EffectiveCore<n>
  for +cand: Semantics.FinCandidate<n, nu>
  for +t: Nat
  for +x: FinLib.At(nu)
  {Trace.starts_at(n, nu, 0n, Snapshot.constant_trace(n, nu, core, cand), t, x) ==
   NatLib.nat_eq(t, 0n) : Bool}

# [proof->req~behavioral-traces~1]
law constant_never_ends:
  for +n: Nat
  for +nu: Nat
  for +core: MCS.EffectiveCore<n>
  for +cand: Semantics.FinCandidate<n, nu>
  for +t: Nat
  for +x: FinLib.At(nu)
  {Trace.ends_at(n, nu, 0n, Snapshot.constant_trace(n, nu, core, cand), t, x) == False{} : Bool}

# [proof->req~behavioral-snapshot-bridge~1]
law constant_valid_of_check:
  for +n: Nat
  for +nu: Nat
  for +core: MCS.EffectiveCore<n>
  for +cand: Semantics.FinCandidate<n, nu>
  for +hwf: {MCS.core_well_formed_bool(n, core) == True{} : Bool}
  for +hsupp: {MCS.core_supported_bool(n, core) == True{} : Bool}
  for +hchk: {Finite.check_candidate_bool(n, nu, core, cand) == True{} : Bool}
  {Trace.trace_valid_bool(n, nu, 0n, core, Snapshot.constant_trace(n, nu, core, cand)) == True{} : Bool}

# [proof->req~behavioral-formula-denotation~1]
law next_lower:
  for +last: Nat
  for +loop: FinLib.At(1n+last)
  for +P: Lifetime.Sig(last)
  for +a: Lifetime.Sig(last)
  for +t: Nat
  {Lifetime.life_next(last, loop, P, a, t) ==
   Lifetime.next_at(last, loop, Lifetime.sig_or(last, Lifetime.sig_not(last, P), a), t) : Bool}

# [proof->req~behavioral-formula-denotation~1]
law eventually_lower:
  for +last: Nat
  for +loop: FinLib.At(1n+last)
  for +P: Lifetime.Sig(last)
  for +a: Lifetime.Sig(last)
  for +t: Nat
  {Lifetime.life_eventually(last, loop, P, a, t) ==
   Lifetime.eventually_at(last, loop, Lifetime.sig_or(last, Lifetime.sig_not(last, P), a), t) : Bool}

# [proof->req~behavioral-formula-denotation~1]
law always_lower:
  for +last: Nat
  for +loop: FinLib.At(1n+last)
  for +P: Lifetime.Sig(last)
  for +a: Lifetime.Sig(last)
  for +t: Nat
  {Lifetime.life_always(last, loop, P, a, t) ==
   Lifetime.weak_until_at(last, loop, Lifetime.sig_and(last, P, a), Lifetime.sig_not(last, P), t) : Bool}

# [proof->req~behavioral-formula-denotation~1]
law until_lower:
  for +last: Nat
  for +loop: FinLib.At(1n+last)
  for +P: Lifetime.Sig(last)
  for +a: Lifetime.Sig(last)
  for +b: Lifetime.Sig(last)
  for +t: Nat
  {Lifetime.life_until(last, loop, P, a, b, t) ==
   Lifetime.until_at(last, loop, Lifetime.sig_and(last, P, a),
     Lifetime.sig_or(last, Lifetime.sig_not(last, P), b), t) : Bool}

# [proof->req~behavioral-formula-denotation~1]
law eventually_cancel:
  for +last: Nat
  for +loop: FinLib.At(1n+last)
  for +P: Lifetime.Sig(last)
  for +a: Lifetime.Sig(last)
  for +d: Nat
  for +t: Nat
  for hd: NatLib.Le(d, last)
  for hgap: {Lifetime.sig_at(last, loop, P, Nat.add(t, d)) == False{} : Bool}
  {Lifetime.life_eventually(last, loop, P, a, t) == True{} : Bool}

# [proof->req~behavioral-formula-denotation~1]
law always_before_end:
  for +last: Nat
  for +loop: FinLib.At(1n+last)
  for +P: Lifetime.Sig(last)
  for +a: Lifetime.Sig(last)
  for +d: Nat
  for +t: Nat
  for hd: NatLib.Le(d, last)
  for hgap: {Lifetime.sig_at(last, loop, P, Nat.add(t, d)) == False{} : Bool}
  {Lifetime.life_always(last, loop, P, a, t) ==
   Lifetime.life_always_before(last, loop, P, a, d, t) : Bool}

# [proof->req~behavioral-past-foundation~1]
law previous_dual:
  for +last: Nat
  for +loop: FinLib.At(1n+last)
  for +P: Lifetime.Sig(last)
  for +a: Lifetime.Sig(last)
  for +t: Nat
  {Bool.not(Past.life_previous(last, loop, P, a, t)) ==
   Past.life_weak_previous(last, loop, P, Lifetime.sig_not(last, a), t) : Bool}

# [proof->req~behavioral-past-foundation~1]
law historically_dual:
  for +last: Nat
  for +loop: FinLib.At(1n+last)
  for +P: Lifetime.Sig(last)
  for +a: Lifetime.Sig(last)
  for +t: Nat
  {Past.life_historically(last, loop, P, a, t) ==
   Bool.not(Past.life_once(last, loop, P, Lifetime.sig_not(last, a), t)) : Bool}

# [proof->req~behavioral-past-foundation~1]
law triggered_dual:
  for +last: Nat
  for +loop: FinLib.At(1n+last)
  for +P: Lifetime.Sig(last)
  for +a: Lifetime.Sig(last)
  for +b: Lifetime.Sig(last)
  for +t: Nat
  {Past.life_triggered(last, loop, P, a, b, t) ==
   Bool.not(Past.life_since(last, loop, P, Lifetime.sig_not(last, a),
     Lifetime.sig_not(last, b), t)) : Bool}

# [proof->req~behavioral-past-foundation~1]
law once_lower:
  for +last: Nat
  for +loop: FinLib.At(1n+last)
  for +P: Lifetime.Sig(last)
  for +a: Lifetime.Sig(last)
  for +t: Nat
  {Past.life_once(last, loop, P, a, t) ==
   Past.since_at(last, loop, P, Lifetime.sig_and(last, P, a), t) : Bool}

# [proof->req~behavioral-past-foundation~1]
law once_reset:
  for +last: Nat
  for +loop: FinLib.At(1n+last)
  for +P: Lifetime.Sig(last)
  for +a: Lifetime.Sig(last)
  for +t: Nat
  for hp: {Lifetime.sig_at(last, loop, P, t) == False{} : Bool}
  {Past.life_once(last, loop, P, a, 1n+t) ==
   Bool.and(Lifetime.sig_at(last, loop, P, 1n+t),
     Lifetime.sig_at(last, loop, a, 1n+t)) : Bool}

# [proof->req~behavioral-formula-denotation~1]
# [utest->req~behavioral-formula-denotation~1]
law lifetime_always_stops_at_gap:
  {Candidate.eval_always_across_gap() == True{} : Bool}

# [itest->req~behavioral-structural-compatibility~1]
# [itest->req~clafer-finite-checker~1]
# [itest->req~clafer-checker-witnesses~1]
# [utest->req~behavioral-traces~1]
# [utest->req~behavioral-identities~1]
# [utest->req~behavioral-snapshot-bridge~1]
# [utest->req~behavioral-formula-denotation~1]
# [utest->req~behavioral-past-foundation~1]
law observations:
  {Comparison.main() ==
   [1n, 1n, 1n, 1n, 0n, 0n, 1n, 1n, 0n, 1n, 1n, 0n, 1n, 1n, 0n, 1n, 0n, 0n, 1n, 1n] :
   List<&2, Nat>}
