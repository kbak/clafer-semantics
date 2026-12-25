import Base
import ../../../Common/Nat.bend as NatLib
import ./SymmetryBreaking.bend as SB
import ./Candidate.bend as Candidate
import ./Comparison.bend as Comparison

# Clafer/Behavioral/SymmetryBreaking semantic laws (#444).

# [proof->req~behavioral-identities~1]
law slice_end_le_sum:
  for +lens: List<&2, Nat>
  for +idx: Nat
  NatLib.Le(SB.slice_end(lens, idx), SB.sum_nats(lens))

# [proof->req~behavioral-identities~1]
law slice_disjoint_next:
  for +lens: List<&2, Nat>
  for +idx: Nat
  NatLib.Le(SB.slice_end(lens, idx), SB.slice_offset(lens, 1n+idx))

# [proof->req~behavioral-identities~1]
law slice_fits_pool:
  for +lens: List<&2, Nat>
  for +idx: Nat
  for +pool: Nat
  for hfit: NatLib.Le(SB.sum_nats(lens), pool)
  NatLib.Le(SB.slice_end(lens, idx), pool)

# [proof->req~behavioral-identities~1]
# [proof->req~behavioral-k-induction~1]
law releases_1p_eq_ft_le:
  for +tr: List<&2, SB.PairBool>
  {SB.releases_1p(tr) == SB.ft_le(SB.first_appear_prev(tr), SB.first_appear_curr(tr)) : Bool}

# [proof->req~behavioral-identities~1]
# [proof->req~behavioral-k-induction~1]
law releases_mp_eq_lex:
  for +tr: List<&2, SB.PairBool>
  for +ok: Bool
  {SB.releases_mp(tr, ok) == SB.lex_first_appear(tr, ok) : Bool}

# [proof->req~behavioral-identities~1]
law releases_mp_eq_simple:
  for +tr: List<&2, SB.PairBool>
  for +ok: Bool
  {SB.releases_mp(tr, ok) == SB.releases_mp_simple(tr, ok) : Bool}

# [proof->req~behavioral-identities~1]
law swap01_preserves_count:
  for +st: SB.Step3
  {SB.step_live_count(SB.swap01_step(st)) == SB.step_live_count(st) : Nat}

# [proof->req~behavioral-identities~1]
law swap12_preserves_count:
  for +st: SB.Step3
  {SB.step_live_count(SB.swap12_step(st)) == SB.step_live_count(st) : Nat}

# [proof->req~behavioral-identities~1]
law swap01_preserves_parent_live:
  for +ps: SB.TriplePar
  for +st: SB.Step3
  for +q: SB.ParId
  {SB.parent_has_live(SB.swap01_pars(ps), SB.swap01_step(st), q) == SB.parent_has_live(ps, st, q) : Bool}

# [proof->req~behavioral-identities~1]
law swap12_preserves_parent_live:
  for +ps: SB.TriplePar
  for +st: SB.Step3
  for +q: SB.ParId
  {SB.parent_has_live(SB.swap12_pars(ps), SB.swap12_step(st), q) == SB.parent_has_live(ps, st, q) : Bool}

# [proof->req~behavioral-identities~1]
law sort3_preserves_counts:
  for +tr: SB.Trace3
  {SB.trace_counts_eq(SB.trace3_steps(SB.sort3_trace(tr)), SB.trace3_steps(tr)) == True{} : Bool}

# [proof->req~behavioral-identities~1]
law sort3_preserves_parent_live:
  for +tr: SB.Trace3
  for +q: SB.ParId
  {SB.trace_parent_live_eq(SB.trace3_pars(SB.sort3_trace(tr)), SB.trace3_steps(SB.sort3_trace(tr)),
    SB.trace3_pars(tr), SB.trace3_steps(tr), q) == True{} : Bool}

# [proof->req~behavioral-identities~1]
law sort3_preserves_card1:
  for +tr: SB.Trace3
  {SB.card1_trace3(SB.sort3_trace(tr)) == SB.card1_trace3(tr) : Bool}

# [proof->req~behavioral-identities~1]
# [proof->req~behavioral-k-induction~1]
law sort3_satisfies_releases:
  for +tr: SB.Trace3
  for hc1: {SB.card1_trace3(tr) == True{} : Bool}
  {SB.multi_parent_ordered3(SB.sort3_trace(tr)) == True{} : Bool}

# [proof->req~behavioral-identities~1]
law card1_pair_key_le_implies_releases:
  for +pa: SB.ParId
  for +pb: SB.ParId
  for +tr: List<&2, SB.PairBool>
  for hc1: {SB.card1_pair(pa, pb, tr) == True{} : Bool}
  for hkey: {SB.key_le(SB.first_appear_prev(tr), pa, SB.first_appear_curr(tr), pb) == True{} : Bool}
  {SB.releases_mp(tr, SB.par_lt(pa, pb)) == True{} : Bool}

# [proof->req~behavioral-identities~1]
law releases_1p_blocks_slot1_only_at_0:
  for +tr: List<&2, SB.PairBool>
  for hrel: {SB.releases_1p(tr) == True{} : Bool}
  {SB.slot1_only_at_0(tr) == False{} : Bool}

# [proof->req~behavioral-identities~1]
law cyclic_double_break_unsat:
  for +r0: Bool
  for +r1: Bool
  for +s0: Bool
  for +s1: Bool
  {Bool.and(SB.cyc_model_sat(r0, r1, s0, s1),
    Bool.and(SB.break_id2(r0, r1), SB.break_id2(s0, s1))) == False{} : Bool}

# Mutation-sensitive universal law: candidate `releases_mp` agrees identically with
# `lex_first_appear` across every finite trace and tie-breaker `ok`.
# [proof->req~behavioral-identities~1]
law candidate_releases_mp_exact:
  for +tr: List<&2, SB.PairBool>
  for +ok: Bool
  {Candidate.releases_mp(tr, ok) == SB.lex_first_appear(tr, ok) : Bool}

# [utest->req~behavioral-identities~1]
law observations:
  {Comparison.main() == [1n, 1n, 0n, 0n, 1n, 0n, 1n, 0n, 1n, 0n, 0n] : List<&2, Nat>}
