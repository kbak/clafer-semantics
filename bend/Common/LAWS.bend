import Base
import ./Logic.bend as Logic
import ./Nat.bend as NatLib
import ./Int.bend as IntLib
import ./Fin.bend as FinLib
import ./List.bend as ListLib
import ./Candidate.bend as Candidate
import ./Comparison.bend as Comparison

# Shared V2-01 foundation laws (22 laws).

# [proof->req~clafer-finite-checker~1]
law bool_eq_refl:
  for +a: Bool
  {Logic.bool_eq(a, a) == True{} : Bool}

# [proof->req~clafer-finite-checker~1]
law bool_eq_sound:
  for +a: Bool
  for +b: Bool
  for h: {Logic.bool_eq(a, b) == True{} : Bool}
  {a == b : Bool}

# [proof->req~clafer-finite-checker~1]
law bool_eq_complete:
  for +a: Bool
  for +b: Bool
  for h: {a == b : Bool}
  {Logic.bool_eq(a, b) == True{} : Bool}

# [proof->req~clafer-finite-checker~1]
law true_unique:
  for +b: Bool
  for +p: {b == True{} : Bool}
  for +q: {b == True{} : Bool}
  {p == q : {b == True{} : Bool}}

# [proof->req~clafer-finite-checker~1]
law nat_eq_refl:
  for +a: Nat
  {NatLib.nat_eq(a, a) == True{} : Bool}

# [proof->req~clafer-finite-checker~1]
law nat_eq_sound:
  for +a: Nat
  for +b: Nat
  for h: {NatLib.nat_eq(a, b) == True{} : Bool}
  {a == b : Nat}

# [proof->req~clafer-finite-checker~1]
law nat_eq_complete:
  for +a: Nat
  for +b: Nat
  for h: {a == b : Nat}
  {NatLib.nat_eq(a, b) == True{} : Bool}

# [proof->req~clafer-finite-checker~1]
law le_sound:
  for +a: Nat
  for +b: Nat
  for h: {NatLib.is_le(a, b) == True{} : Bool}
  NatLib.Le(a, b)

# [proof->req~clafer-finite-checker~1]
law le_complete:
  for +a: Nat
  for +b: Nat
  for h: NatLib.Le(a, b)
  {NatLib.is_le(a, b) == True{} : Bool}

# [proof->req~clafer-finite-checker~1]
law in_range_sound:
  for +r: NatLib.Range
  for +k: Nat
  for +h: {NatLib.in_range_bool(r, k) == True{} : Bool}
  NatLib.CountInRange<r, k>

# [proof->req~clafer-finite-checker~1]
law in_range_complete:
  for +r: NatLib.Range
  for +k: Nat
  for cr: NatLib.CountInRange<r, k>
  {NatLib.in_range_bool(r, k) == True{} : Bool}

# [proof->req~behavioral-integer-arithmetic~1]
law int_eq_refl:
  for +a: IntLib.Integer
  {IntLib.int_eq(a, a) == True{} : Bool}

# [proof->req~behavioral-integer-arithmetic~1]
law int_eq_sound:
  for +a: IntLib.Integer
  for +b: IntLib.Integer
  for h: {IntLib.int_eq(a, b) == True{} : Bool}
  {a == b : IntLib.Integer}

# [proof->req~behavioral-integer-arithmetic~1]
law int_eq_complete:
  for +a: IntLib.Integer
  for +b: IntLib.Integer
  for h: {a == b : IntLib.Integer}
  {IntLib.int_eq(a, b) == True{} : Bool}

# [proof->req~behavioral-integer-arithmetic~1]
law int_tdiv_zero:
  for +a: IntLib.Integer
  {IntLib.int_tdiv(a, IntLib.zero()) == None{} : Maybe<&2, IntLib.Integer>}

# [proof->req~clafer-finite-checker~1]
law fin_eq_refl:
  for +n: Nat
  for +i: FinLib.At(n)
  {FinLib.fin_eq(n, i, i) == True{} : Bool}

# [proof->req~clafer-finite-checker~1]
law fin_eq_sound:
  for +n: Nat
  for +i: FinLib.At(n)
  for +j: FinLib.At(n)
  for h: {FinLib.fin_eq(n, i, j) == True{} : Bool}
  {i == j : FinLib.At(n)}

# [proof->req~clafer-finite-checker~1]
law fin_eq_complete:
  for +n: Nat
  for +i: FinLib.At(n)
  for +j: FinLib.At(n)
  for h: {i == j : FinLib.At(n)}
  {FinLib.fin_eq(n, i, j) == True{} : Bool}

# [proof->req~clafer-finite-checker~1]
law vec_ext:
  for -A: Data
  for +n: Nat
  for +xs: FinLib.Vec(A, n)
  for +ys: FinLib.Vec(A, n)
  for eqs: FinLib.VecEq(A, n, xs, ys)
  {xs == ys : FinLib.Vec(A, n)}

# [proof->req~clafer-finite-checker~1]
law str_eq_refl:
  for +a: String
  {ListLib.str_eq(a, a) == True{} : Bool}

# [proof->req~clafer-finite-checker~1]
# [utest->req~clafer-finite-checker~1]
law candidate_range_exact:
  {Candidate.selected_in_range(NatLib.optional(), 2n) == False{} : Bool}

# [itest->req~clafer-finite-checker~1]
# [itest->req~behavioral-integer-arithmetic~1]
law observations:
  {Comparison.main() == [1n, 1n, 0n, 1n, 0n, 1n, 1n, 0n, 1n, 1n, 1n, 1n, 1n, 0n] : List<&2, Nat>}
