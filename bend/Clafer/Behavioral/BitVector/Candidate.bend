import Base
import ../../../Common/Int.bend as IntLib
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

def obs_candidate_extract_empty_vs_int_coerce() -> Bool:
  Bool.and(
    BV.maybe_bv4_eq(extract(Nil{}), None{}),
    IntLib.int_eq(BV.int_coerce(Nil{}), IntLib.zero()))

def obs_candidate_extract_singleton_and_pair() -> Bool:
  Bool.and(
    BV.maybe_bv4_eq(extract([BV.of_nat(5n)]), Some{BV.of_nat(5n)}),
    BV.maybe_bv4_eq(extract([BV.of_nat(1n), BV.of_nat(2n)]), None{}))

def obs_candidate_udiv_zero_vs_smt() -> Bool:
  Bool.and(
    BV.maybe_bv4_eq(udiv(BV.of_nat(5n), BV.zero()), None{}),
    BV.bv4_eq(BV.bv4_smt_udiv(BV.of_nat(5n), BV.zero()), BV.all_ones()))
