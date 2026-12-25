import Base
import ../../../Common/Logic.bend as Logic
import ./SymmetryBreaking.bend as SB
import ./Candidate.bend as Candidate
import ./Comparison.bend as Comparison
import ./LAWS.bend as Laws

def Laws.slice_end_le_sum(lens, idx):
  SB.slice_end_le_sum(lens, idx)

def Laws.slice_disjoint_next(lens, idx):
  SB.slice_disjoint_next(lens, idx)

def Laws.slice_fits_pool(lens, idx, pool, hfit):
  SB.slice_fits_pool(lens, idx, pool, hfit)

def Laws.releases_1p_eq_ft_le(tr):
  SB.releases_1p_eq_ft_le(tr)

def Laws.releases_mp_eq_lex(tr, ok):
  SB.releases_mp_eq_lex(tr, ok)

def Laws.releases_mp_eq_simple(tr, ok):
  SB.releases_mp_eq_simple(tr, ok)

def Laws.swap01_preserves_count(st):
  SB.swap01_preserves_count(st)

def Laws.swap12_preserves_count(st):
  SB.swap12_preserves_count(st)

def Laws.swap01_preserves_parent_live(ps, st, q):
  SB.swap01_preserves_parent_live(ps, st, q)

def Laws.swap12_preserves_parent_live(ps, st, q):
  SB.swap12_preserves_parent_live(ps, st, q)

def Laws.sort3_preserves_counts(tr):
  SB.sort3_preserves_counts(tr)

def Laws.sort3_preserves_parent_live(tr, q):
  SB.sort3_preserves_parent_live(tr, q)

def Laws.sort3_preserves_card1(tr):
  SB.sort3_preserves_card1(tr)

def Laws.sort3_satisfies_releases(tr, hc1):
  SB.sort3_satisfies_releases(tr, hc1)

def Laws.card1_pair_key_le_implies_releases(pa, pb, tr, hc1, hkey):
  SB.card1_pair_key_le_implies_releases(pa, pb, tr, hc1, hkey)

def Laws.releases_1p_blocks_slot1_only_at_0(tr, hrel):
  SB.releases_1p_blocks_slot1_only_at_0(tr, hrel)

def Laws.cyclic_double_break_unsat(r0, r1, s0, s1):
  SB.cyclic_double_break_unsat(r0, r1, s0, s1)

def Laws.candidate_releases_mp_exact(tr, ok):
  match tr:
    case Nil{}: {==}
    case SB.PairBool{True{}, True{}} <> rest:
      SB.bool_and_self_or(ok, Candidate.releases_mp(rest, ok))
    case SB.PairBool{True{}, False{}} <> rest:
      %Equal.sym(Bool, SB.ft_lt(SB.At{0n}, SB.shift_ft(SB.first_appear_curr(rest))), True{},
        SB.ft_lt_zero_shift(SB.first_appear_curr(rest))) :
        {True{} == Bool.or(_, Bool.and(SB.ft_eq(SB.At{0n}, SB.shift_ft(SB.first_appear_curr(rest))),
          Logic.imp_bool(SB.is_at(SB.shift_ft(SB.first_appear_curr(rest))), ok))) : Bool}
      {==}
    case SB.PairBool{False{}, True{}} <> rest:
      %Equal.sym(Bool, SB.ft_lt(SB.shift_ft(SB.first_appear_prev(rest)), SB.At{0n}), False{},
        SB.ft_lt_shift_zero(SB.first_appear_prev(rest))) :
        {False{} == Bool.or(_, Bool.and(SB.ft_eq(SB.shift_ft(SB.first_appear_prev(rest)), SB.At{0n}), ok)) : Bool}
      %Equal.sym(Bool, SB.ft_eq(SB.shift_ft(SB.first_appear_prev(rest)), SB.At{0n}), False{},
        SB.ft_eq_shift_zero(SB.first_appear_prev(rest))) :
        {False{} == Bool.or(False{}, Bool.and(_, ok)) : Bool}
      {==}
    case SB.PairBool{False{}, False{}} <> rest:
      Equal.trans(Bool,
        Candidate.releases_mp(rest, ok),
        SB.lex_first_appear(rest, ok),
        SB.lex_first_appear(SB.PairBool{False{}, False{}} <> rest, ok),
        Laws.candidate_releases_mp_exact(rest, ok),
        Equal.sym(Bool,
          SB.lex_first_appear(SB.PairBool{False{}, False{}} <> rest, ok),
          SB.lex_first_appear(rest, ok),
          SB.lex_shift_eq(SB.first_appear_prev(rest), SB.first_appear_curr(rest), ok)))

def Laws.observations():
  {==}

def main() -> List<&2, Nat>:
  Comparison.main()
