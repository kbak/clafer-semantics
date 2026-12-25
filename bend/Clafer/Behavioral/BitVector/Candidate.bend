import Base
import ./BitVector.bend as BV

# Candidate D3 bitvector evaluator (#442, chocosolver#196).
# Single-site mutation target: replacing `case True{}: None{}` in `udiv` with
# `case True{}: Some{BV.all_ones()}` switches from D3 strict zero-divisor
# partiality to SMT-LIB2 total `bvudiv`, breaking `Laws.candidate_udiv_zero_none`
# and flipping observation 4 in `Comparison.bend`.

# [impl->req~behavioral-reference-atoms~1]
def extract(+xs: List<&2, BV.BV4>) -> Maybe<&2, BV.BV4>:
  BV.bv4_extract(xs)

def udiv_branch(+is_z: Bool, +x: BV.BV4, +y: BV.BV4) -> Maybe<&2, BV.BV4>:
  match is_z:
    case True{}: None{}
    case False{}: Some{BV.bv4_udiv_raw(x, y)}

# [impl->req~behavioral-reference-atoms~1]
def udiv(+x: BV.BV4, +y: BV.BV4) -> Maybe<&2, BV.BV4>:
  udiv_branch(BV.is_zero(y), x, y)

def urem(+x: BV.BV4, +y: BV.BV4) -> Maybe<&2, BV.BV4>:
  BV.bv4_urem(x, y)

def sdiv(+x: BV.BV4, +y: BV.BV4) -> Maybe<&2, BV.BV4>:
  BV.bv4_sdiv(x, y)

def srem(+x: BV.BV4, +y: BV.BV4) -> Maybe<&2, BV.BV4>:
  BV.bv4_srem(x, y)

def obs_candidate_udiv_zero_vs_smt() -> Bool:
  Bool.and(
    BV.maybe_bv4_eq(udiv(BV.of_nat(5n), BV.zero()), None{}),
    BV.bv4_eq(BV.bv4_smt_udiv(BV.of_nat(5n), BV.zero()), BV.all_ones()))
