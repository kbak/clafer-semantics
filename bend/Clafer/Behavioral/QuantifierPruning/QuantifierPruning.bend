import Base
import ../../../Common/Logic.bend as Logic
import ../../../Common/Nat.bend as NatLib

# Data-first Bend 2 companion for D3 strict-definedness quantifier dead-pair
# pruning, static optional-singleton inequality, symmetric-pair folding
# (`all`/`some`/`no` vs. `one`/`lone`), definedness asymmetry, and
# non-associative 1-decimal-digit rounded multiplication.
# Canonical Lean reference: Clafer/Behavioral/QuantifierPruning.lean (#445).

# ---------------------------------------------------------------------------
# 1. Strict 3-valued D3 evaluation results and Boolean connectives
# ---------------------------------------------------------------------------

# [impl->req~behavioral-reference-atoms~1]
type EvalRes is Data:
  Undefined{}
  DefFalse{}
  DefTrue{}

# [impl->req~behavioral-reference-atoms~1]
def res_defined(+r: EvalRes) -> Bool:
  match r:
    case Undefined{}: False{}
    case DefFalse{}: True{}
    case DefTrue{}: True{}

# Signed strict satisfaction: Undefined fails in BOTH polarities.
# [impl->req~behavioral-reference-atoms~1]
def res_satisfies(+sign: Bool, +r: EvalRes) -> Bool:
  match r:
    case Undefined{}: False{}
    case DefFalse{}: Bool.not(sign)
    case DefTrue{}: sign

def bool_to_res(+b: Bool) -> EvalRes:
  match b:
    case False{}: DefFalse{}
    case True{}: DefTrue{}

def res_eq(+a: EvalRes, +b: EvalRes) -> Bool:
  match a b:
    case Undefined{} Undefined{}: True{}
    case DefFalse{} DefFalse{}: True{}
    case DefTrue{} DefTrue{}: True{}
    case _ _: False{}

def res_eq_sound(+a: EvalRes, +b: EvalRes, h: {res_eq(a, b) == True{} : Bool}) ->
    {a == b : EvalRes}:
  match a b:
    case Undefined{} Undefined{}: {==}
    case Undefined{} DefFalse{}: Logic.false_eq_true_absurd(h, {Undefined{} == DefFalse{} : EvalRes})
    case Undefined{} DefTrue{}: Logic.false_eq_true_absurd(h, {Undefined{} == DefTrue{} : EvalRes})
    case DefFalse{} Undefined{}: Logic.false_eq_true_absurd(h, {DefFalse{} == Undefined{} : EvalRes})
    case DefFalse{} DefFalse{}: {==}
    case DefFalse{} DefTrue{}: Logic.false_eq_true_absurd(h, {DefFalse{} == DefTrue{} : EvalRes})
    case DefTrue{} Undefined{}: Logic.false_eq_true_absurd(h, {DefTrue{} == Undefined{} : EvalRes})
    case DefTrue{} DefFalse{}: Logic.false_eq_true_absurd(h, {DefTrue{} == DefFalse{} : EvalRes})
    case DefTrue{} DefTrue{}: {==}

# [impl->req~behavioral-reference-atoms~1]
def res_not(+a: EvalRes) -> EvalRes:
  match a:
    case Undefined{}: Undefined{}
    case DefFalse{}: DefTrue{}
    case DefTrue{}: DefFalse{}

# Strict D3 conjunction: BOTH operands must be defined.
# [impl->req~behavioral-reference-atoms~1]
def res_and(+a: EvalRes, +b: EvalRes) -> EvalRes:
  match a b:
    case Undefined{} _: Undefined{}
    case _ Undefined{}: Undefined{}
    case DefFalse{} _: DefFalse{}
    case DefTrue{} DefFalse{}: DefFalse{}
    case DefTrue{} DefTrue{}: DefTrue{}

# Strict D3 disjunction: BOTH operands must be defined.
# [impl->req~behavioral-reference-atoms~1]
def res_or(+a: EvalRes, +b: EvalRes) -> EvalRes:
  match a b:
    case Undefined{} _: Undefined{}
    case _ Undefined{}: Undefined{}
    case DefTrue{} _: DefTrue{}
    case DefFalse{} DefTrue{}: DefTrue{}
    case DefFalse{} DefFalse{}: DefFalse{}

# Strict D3 implication: BOTH antecedent and consequent must be defined.
# [impl->req~behavioral-reference-atoms~1]
def res_imp(+a: EvalRes, +b: EvalRes) -> EvalRes:
  match a b:
    case Undefined{} _: Undefined{}
    case _ Undefined{}: Undefined{}
    case DefFalse{} _: DefTrue{}
    case DefTrue{} DefFalse{}: DefFalse{}
    case DefTrue{} DefTrue{}: DefTrue{}

# [proof->req~behavioral-reference-atoms~1]
def undefined_satisfies_neither(+sign: Bool) ->
    {res_satisfies(sign, Undefined{}) == False{} : Bool}:
  {==}

# [proof->req~behavioral-reference-atoms~1]
def res_imp_defined_iff(+a: EvalRes, +b: EvalRes) ->
    {res_defined(res_imp(a, b)) == Bool.and(res_defined(a), res_defined(b)) : Bool}:
  match a b:
    case Undefined{} Undefined{}: {==}
    case Undefined{} DefFalse{}: {==}
    case Undefined{} DefTrue{}: {==}
    case DefFalse{} Undefined{}: {==}
    case DefFalse{} DefFalse{}: {==}
    case DefFalse{} DefTrue{}: {==}
    case DefTrue{} Undefined{}: {==}
    case DefTrue{} DefFalse{}: {==}
    case DefTrue{} DefTrue{}: {==}

# [proof->req~behavioral-reference-atoms~1]
def res_and_defined_iff(+a: EvalRes, +b: EvalRes) ->
    {res_defined(res_and(a, b)) == Bool.and(res_defined(a), res_defined(b)) : Bool}:
  match a b:
    case Undefined{} Undefined{}: {==}
    case Undefined{} DefFalse{}: {==}
    case Undefined{} DefTrue{}: {==}
    case DefFalse{} Undefined{}: {==}
    case DefFalse{} DefFalse{}: {==}
    case DefFalse{} DefTrue{}: {==}
    case DefTrue{} Undefined{}: {==}
    case DefTrue{} DefFalse{}: {==}
    case DefTrue{} DefTrue{}: {==}

# [proof->req~behavioral-reference-atoms~1]
def res_or_defined_iff(+a: EvalRes, +b: EvalRes) ->
    {res_defined(res_or(a, b)) == Bool.and(res_defined(a), res_defined(b)) : Bool}:
  match a b:
    case Undefined{} Undefined{}: {==}
    case Undefined{} DefFalse{}: {==}
    case Undefined{} DefTrue{}: {==}
    case DefFalse{} Undefined{}: {==}
    case DefFalse{} DefFalse{}: {==}
    case DefFalse{} DefTrue{}: {==}
    case DefTrue{} Undefined{}: {==}
    case DefTrue{} DefFalse{}: {==}
    case DefTrue{} DefTrue{}: {==}

# [proof->req~behavioral-reference-atoms~1]
def imp_false_short_circuit_of_defined(+b: EvalRes,
    hdef: {res_defined(b) == True{} : Bool}) ->
    {res_imp(DefFalse{}, b) == DefTrue{} : EvalRes}:
  match b:
    case Undefined{}: Logic.false_eq_true_absurd(hdef, {Undefined{} == DefTrue{} : EvalRes})
    case DefFalse{}: {==}
    case DefTrue{}: {==}

# [proof->req~behavioral-reference-atoms~1]
def imp_false_undef_diverges() -> {res_imp(DefFalse{}, Undefined{}) == Undefined{} : EvalRes}:
  {==}

# [proof->req~behavioral-reference-atoms~1]
def and_false_short_circuit_of_defined(+b: EvalRes,
    hdef: {res_defined(b) == True{} : Bool}) ->
    {res_and(DefFalse{}, b) == DefFalse{} : EvalRes}:
  match b:
    case Undefined{}: Logic.false_eq_true_absurd(hdef, {Undefined{} == DefFalse{} : EvalRes})
    case DefFalse{}: {==}
    case DefTrue{}: {==}

# [proof->req~behavioral-reference-atoms~1]
def and_false_undef_diverges() -> {res_and(DefFalse{}, Undefined{}) == Undefined{} : EvalRes}:
  {==}

# [proof->req~behavioral-reference-atoms~1]
def or_true_short_circuit_of_defined(+b: EvalRes,
    hdef: {res_defined(b) == True{} : Bool}) ->
    {res_or(DefTrue{}, b) == DefTrue{} : EvalRes}:
  match b:
    case Undefined{}: Logic.false_eq_true_absurd(hdef, {Undefined{} == DefTrue{} : EvalRes})
    case DefFalse{}: {==}
    case DefTrue{}: {==}

# [proof->req~behavioral-reference-atoms~1]
def or_true_undef_diverges() -> {res_or(DefTrue{}, Undefined{}) == Undefined{} : EvalRes}:
  {==}

def res_and_idem(+a: EvalRes) -> {res_and(a, a) == a : EvalRes}:
  match a:
    case Undefined{}: {==}
    case DefFalse{}: {==}
    case DefTrue{}: {==}

def res_or_idem(+a: EvalRes) -> {res_or(a, a) == a : EvalRes}:
  match a:
    case Undefined{}: {==}
    case DefFalse{}: {==}
    case DefTrue{}: {==}

def res_and_congr(+a1: EvalRes, +a2: EvalRes, +b1: EvalRes, +b2: EvalRes,
    ha: {a1 == a2 : EvalRes}, hb: {b1 == b2 : EvalRes}) ->
    {res_and(a1, b1) == res_and(a2, b2) : EvalRes}:
  Equal.trans(EvalRes, res_and(a1, b1), res_and(a2, b1), res_and(a2, b2),
    Equal.cong(EvalRes, EvalRes, x => res_and(x, b1), a1, a2, ha),
    Equal.cong(EvalRes, EvalRes, y => res_and(a2, y), b1, b2, hb))

def res_or_congr(+a1: EvalRes, +a2: EvalRes, +b1: EvalRes, +b2: EvalRes,
    ha: {a1 == a2 : EvalRes}, hb: {b1 == b2 : EvalRes}) ->
    {res_or(a1, b1) == res_or(a2, b2) : EvalRes}:
  Equal.trans(EvalRes, res_or(a1, b1), res_or(a2, b1), res_or(a2, b2),
    Equal.cong(EvalRes, EvalRes, x => res_or(x, b1), a1, a2, ha),
    Equal.cong(EvalRes, EvalRes, y => res_or(a2, y), b1, b2, hb))

# ---------------------------------------------------------------------------
# 2. Static optional-singleton inequality vs. optional `empty = empty`
# ---------------------------------------------------------------------------

# [impl->req~behavioral-reference-atoms~1]
type OptSing is Data:
  SEmpty{}
  SSome{+val: Nat}

# [impl->req~behavioral-reference-atoms~1]
def opt_within(+s: OptSing, +c: Nat) -> Bool:
  match s:
    case SEmpty{}: True{}
    case SSome{v}: NatLib.nat_eq(v, c)

# [impl->req~behavioral-reference-atoms~1]
def opt_nonempty(+s: OptSing) -> Bool:
  match s:
    case SEmpty{}: False{}
    case SSome{_}: True{}

# [impl->req~behavioral-reference-atoms~1]
def opt_eq(+a: OptSing, +b: OptSing) -> Bool:
  match a b:
    case SEmpty{} SEmpty{}: True{}
    case SEmpty{} SSome{_}: False{}
    case SSome{_} SEmpty{}: False{}
    case SSome{x} SSome{y}: NatLib.nat_eq(x, y)

# [proof->req~behavioral-reference-atoms~1]
def static_singleton_ne_of_nonempty(+a: OptSing, +b: OptSing, +x: Nat, +y: Nat,
    ha: {opt_within(a, x) == True{} : Bool},
    hb: {opt_within(b, y) == True{} : Bool},
    hxy: {NatLib.nat_eq(x, y) == False{} : Bool},
    hne: {Bool.or(opt_nonempty(a), opt_nonempty(b)) == True{} : Bool}) ->
    {opt_eq(a, b) == False{} : Bool}:
  match a b:
    case SEmpty{} SEmpty{}:
      Logic.false_eq_true_absurd(hne, {True{} == False{} : Bool})
    case SEmpty{} SSome{_}: {==}
    case SSome{_} SEmpty{}: {==}
    case SSome{u} SSome{v}:
      +eu: {u == x : Nat} = NatLib.nat_eq_sound(u, x, ha)
      +ev: {v == y : Nat} = NatLib.nat_eq_sound(v, y, hb)
      %Equal.sym(Nat, u, x, eu) : {NatLib.nat_eq(_, v) == False{} : Bool}
      %Equal.sym(Nat, v, y, ev) : {NatLib.nat_eq(x, _) == False{} : Bool}
      hxy

# [proof->req~behavioral-reference-atoms~1]
def optional_both_empty_eq_true(+x: Nat, +y: Nat) ->
    Logic.And({opt_within(SEmpty{}, x) == True{} : Bool},
      Logic.And({opt_within(SEmpty{}, y) == True{} : Bool},
        {opt_eq(SEmpty{}, SEmpty{}) == True{} : Bool})):
  ({==}, ({==}, {==}))

# ---------------------------------------------------------------------------
# 3. Data-first symmetric-pair folding (`EvalMatrix`) for `all`, `some`, `no`
# ---------------------------------------------------------------------------

# Recursive peeling representation of an arbitrary finite `n x n` matrix of
# strict 3-valued `EvalRes` entries:
#   - `EMNil{}` is `0 x 0`
#   - `EMCons{diag, row, col, sub}` peels index `0`:
#     `diag = M(0, 0)`, `row = [M(0, 1), ...]`, `col = [M(1, 0), ...]`,
#     `sub` is the remaining `(n - 1) x (n - 1)` matrix.
# [impl->req~behavioral-formula-denotation~1]
# [impl->req~behavioral-reference-atoms~1]
type EvalMatrix is Data:
  EMNil{}
  EMCons{+diag: EvalRes, +row: List<&2, EvalRes>, +col: List<&2, EvalRes>, +sub: EvalMatrix}

def res_list_eq(+xs: List<&2, EvalRes>, +ys: List<&2, EvalRes>) -> Bool:
  match xs ys:
    case Nil{} Nil{}: True{}
    case Nil{} _ <> _: False{}
    case _ <> _ Nil{}: False{}
    case x <> xr y <> yr: Bool.and(res_eq(x, y), res_list_eq(xr, yr))

def res_list_congr(+x1: EvalRes, +x2: EvalRes, +r1: List<&2, EvalRes>, +r2: List<&2, EvalRes>,
    hx: {x1 == x2 : EvalRes}, hr: {r1 == r2 : List<&2, EvalRes>}) ->
    {x1 <> r1 == x2 <> r2 : List<&2, EvalRes>}:
  Equal.trans(List<&2, EvalRes>, x1 <> r1, x2 <> r1, x2 <> r2,
    Equal.cong(EvalRes, List<&2, EvalRes>, a => a <> r1, x1, x2, hx),
    Equal.cong(List<&2, EvalRes>, List<&2, EvalRes>, t => x2 <> t, r1, r2, hr))

def res_list_eq_sound(+xs: List<&2, EvalRes>, +ys: List<&2, EvalRes>,
    +h: {res_list_eq(xs, ys) == True{} : Bool}) -> {xs == ys : List<&2, EvalRes>}:
  match xs ys:
    case Nil{} Nil{}: {==}
    case Nil{} y <> yr: Logic.false_eq_true_absurd(h, {Nil{} == y <> yr : List<&2, EvalRes>})
    case x <> xr Nil{}: Logic.false_eq_true_absurd(h, {x <> xr == Nil{} : List<&2, EvalRes>})
    case x <> xr y <> yr:
      res_list_congr(x, y, xr, yr,
        res_eq_sound(x, y, Logic.and_left(res_eq(x, y), res_list_eq(xr, yr), h)),
        res_list_eq_sound(xr, yr, Logic.and_right(res_eq(x, y), res_list_eq(xr, yr), h)))

# Strict D3 symmetry predicate: requires BOTH truth and definedness symmetry
# (`row == col` in `EvalRes` at every layer).
# [impl->req~behavioral-reference-atoms~1]
def eval_matrix_symm(+m: EvalMatrix) -> Bool:
  match m:
    case EMNil{}: True{}
    case EMCons{_, row, col, sub}:
      Bool.and(res_list_eq(row, col), eval_matrix_symm(sub))

def all_list(+xs: List<&2, EvalRes>) -> EvalRes:
  match xs:
    case Nil{}: DefTrue{}
    case x <> rest: res_and(x, all_list(rest))

def some_list(+xs: List<&2, EvalRes>) -> EvalRes:
  match xs:
    case Nil{}: DefFalse{}
    case x <> rest: res_or(x, some_list(rest))

# [impl->req~behavioral-formula-denotation~1]
def all_disj_full(+m: EvalMatrix) -> EvalRes:
  match m:
    case EMNil{}: DefTrue{}
    case EMCons{_, row, col, sub}:
      res_and(res_and(all_list(row), all_list(col)), all_disj_full(sub))

# [impl->req~behavioral-formula-denotation~1]
def all_disj_fold(+m: EvalMatrix) -> EvalRes:
  match m:
    case EMNil{}: DefTrue{}
    case EMCons{_, row, _, sub}: res_and(all_list(row), all_disj_fold(sub))

# [impl->req~behavioral-formula-denotation~1]
def all_non_disj_full(+m: EvalMatrix) -> EvalRes:
  match m:
    case EMNil{}: DefTrue{}
    case EMCons{diag, row, col, sub}:
      res_and(diag, res_and(res_and(all_list(row), all_list(col)), all_non_disj_full(sub)))

# [impl->req~behavioral-formula-denotation~1]
def all_non_disj_fold(+m: EvalMatrix) -> EvalRes:
  match m:
    case EMNil{}: DefTrue{}
    case EMCons{diag, row, _, sub}: res_and(diag, res_and(all_list(row), all_non_disj_fold(sub)))

# [impl->req~behavioral-formula-denotation~1]
def some_disj_full(+m: EvalMatrix) -> EvalRes:
  match m:
    case EMNil{}: DefFalse{}
    case EMCons{_, row, col, sub}:
      res_or(res_or(some_list(row), some_list(col)), some_disj_full(sub))

# [impl->req~behavioral-formula-denotation~1]
def some_disj_fold(+m: EvalMatrix) -> EvalRes:
  match m:
    case EMNil{}: DefFalse{}
    case EMCons{_, row, _, sub}: res_or(some_list(row), some_disj_fold(sub))

# [impl->req~behavioral-formula-denotation~1]
def some_non_disj_full(+m: EvalMatrix) -> EvalRes:
  match m:
    case EMNil{}: DefFalse{}
    case EMCons{diag, row, col, sub}:
      res_or(diag, res_or(res_or(some_list(row), some_list(col)), some_non_disj_full(sub)))

# [impl->req~behavioral-formula-denotation~1]
def some_non_disj_fold(+m: EvalMatrix) -> EvalRes:
  match m:
    case EMNil{}: DefFalse{}
    case EMCons{diag, row, _, sub}: res_or(diag, res_or(some_list(row), some_non_disj_fold(sub)))

# [impl->req~behavioral-formula-denotation~1]
def no_disj_full(+m: EvalMatrix) -> EvalRes:
  res_not(some_disj_full(m))

# [impl->req~behavioral-formula-denotation~1]
def no_disj_fold(+m: EvalMatrix) -> EvalRes:
  res_not(some_disj_fold(m))

# [impl->req~behavioral-formula-denotation~1]
def no_non_disj_full(+m: EvalMatrix) -> EvalRes:
  res_not(some_non_disj_full(m))

# [impl->req~behavioral-formula-denotation~1]
def no_non_disj_fold(+m: EvalMatrix) -> EvalRes:
  res_not(some_non_disj_fold(m))

# [proof->req~behavioral-formula-denotation~1]
# [proof->req~behavioral-reference-atoms~1]
def all_disj_symm_fold(+m: EvalMatrix, +hsym: {eval_matrix_symm(m) == True{} : Bool}) ->
    {all_disj_full(m) == all_disj_fold(m) : EvalRes}:
  match m:
    case EMNil{}: {==}
    case EMCons{_, row, col, sub}:
      +hrc: {row == col : List<&2, EvalRes>} =
        res_list_eq_sound(row, col, Logic.and_left(res_list_eq(row, col), eval_matrix_symm(sub), hsym))
      +hsub: {eval_matrix_symm(sub) == True{} : Bool} =
        Logic.and_right(res_list_eq(row, col), eval_matrix_symm(sub), hsym)
      +hpair: {res_and(all_list(row), all_list(col)) == all_list(row) : EvalRes} =
        Equal.trans(EvalRes,
          res_and(all_list(row), all_list(col)),
          res_and(all_list(row), all_list(row)),
          all_list(row),
          Equal.cong(List<&2, EvalRes>, EvalRes, c => res_and(all_list(row), all_list(c)),
            col, row, Equal.sym(List<&2, EvalRes>, row, col, hrc)),
          res_and_idem(all_list(row)))
      res_and_congr(
        res_and(all_list(row), all_list(col)), all_list(row),
        all_disj_full(sub), all_disj_fold(sub),
        hpair, all_disj_symm_fold(sub, hsub))

# [proof->req~behavioral-formula-denotation~1]
# [proof->req~behavioral-reference-atoms~1]
def all_non_disj_symm_fold(+m: EvalMatrix, +hsym: {eval_matrix_symm(m) == True{} : Bool}) ->
    {all_non_disj_full(m) == all_non_disj_fold(m) : EvalRes}:
  match m:
    case EMNil{}: {==}
    case EMCons{diag, row, col, sub}:
      +hrc: {row == col : List<&2, EvalRes>} =
        res_list_eq_sound(row, col, Logic.and_left(res_list_eq(row, col), eval_matrix_symm(sub), hsym))
      +hsub: {eval_matrix_symm(sub) == True{} : Bool} =
        Logic.and_right(res_list_eq(row, col), eval_matrix_symm(sub), hsym)
      +hpair: {res_and(all_list(row), all_list(col)) == all_list(row) : EvalRes} =
        Equal.trans(EvalRes,
          res_and(all_list(row), all_list(col)),
          res_and(all_list(row), all_list(row)),
          all_list(row),
          Equal.cong(List<&2, EvalRes>, EvalRes, c => res_and(all_list(row), all_list(c)),
            col, row, Equal.sym(List<&2, EvalRes>, row, col, hrc)),
          res_and_idem(all_list(row)))
      +hrest: {res_and(res_and(all_list(row), all_list(col)), all_non_disj_full(sub)) ==
               res_and(all_list(row), all_non_disj_fold(sub)) : EvalRes} =
        res_and_congr(
          res_and(all_list(row), all_list(col)), all_list(row),
          all_non_disj_full(sub), all_non_disj_fold(sub),
          hpair, all_non_disj_symm_fold(sub, hsub))
      Equal.cong(EvalRes, EvalRes, r => res_and(diag, r),
        res_and(res_and(all_list(row), all_list(col)), all_non_disj_full(sub)),
        res_and(all_list(row), all_non_disj_fold(sub)), hrest)

# [proof->req~behavioral-formula-denotation~1]
# [proof->req~behavioral-reference-atoms~1]
def some_disj_symm_fold(+m: EvalMatrix, +hsym: {eval_matrix_symm(m) == True{} : Bool}) ->
    {some_disj_full(m) == some_disj_fold(m) : EvalRes}:
  match m:
    case EMNil{}: {==}
    case EMCons{_, row, col, sub}:
      +hrc: {row == col : List<&2, EvalRes>} =
        res_list_eq_sound(row, col, Logic.and_left(res_list_eq(row, col), eval_matrix_symm(sub), hsym))
      +hsub: {eval_matrix_symm(sub) == True{} : Bool} =
        Logic.and_right(res_list_eq(row, col), eval_matrix_symm(sub), hsym)
      +hpair: {res_or(some_list(row), some_list(col)) == some_list(row) : EvalRes} =
        Equal.trans(EvalRes,
          res_or(some_list(row), some_list(col)),
          res_or(some_list(row), some_list(row)),
          some_list(row),
          Equal.cong(List<&2, EvalRes>, EvalRes, c => res_or(some_list(row), some_list(c)),
            col, row, Equal.sym(List<&2, EvalRes>, row, col, hrc)),
          res_or_idem(some_list(row)))
      res_or_congr(
        res_or(some_list(row), some_list(col)), some_list(row),
        some_disj_full(sub), some_disj_fold(sub),
        hpair, some_disj_symm_fold(sub, hsub))

# [proof->req~behavioral-formula-denotation~1]
# [proof->req~behavioral-reference-atoms~1]
def some_non_disj_symm_fold(+m: EvalMatrix, +hsym: {eval_matrix_symm(m) == True{} : Bool}) ->
    {some_non_disj_full(m) == some_non_disj_fold(m) : EvalRes}:
  match m:
    case EMNil{}: {==}
    case EMCons{diag, row, col, sub}:
      +hrc: {row == col : List<&2, EvalRes>} =
        res_list_eq_sound(row, col, Logic.and_left(res_list_eq(row, col), eval_matrix_symm(sub), hsym))
      +hsub: {eval_matrix_symm(sub) == True{} : Bool} =
        Logic.and_right(res_list_eq(row, col), eval_matrix_symm(sub), hsym)
      +hpair: {res_or(some_list(row), some_list(col)) == some_list(row) : EvalRes} =
        Equal.trans(EvalRes,
          res_or(some_list(row), some_list(col)),
          res_or(some_list(row), some_list(row)),
          some_list(row),
          Equal.cong(List<&2, EvalRes>, EvalRes, c => res_or(some_list(row), some_list(c)),
            col, row, Equal.sym(List<&2, EvalRes>, row, col, hrc)),
          res_or_idem(some_list(row)))
      +hrest: {res_or(res_or(some_list(row), some_list(col)), some_non_disj_full(sub)) ==
               res_or(some_list(row), some_non_disj_fold(sub)) : EvalRes} =
        res_or_congr(
          res_or(some_list(row), some_list(col)), some_list(row),
          some_non_disj_full(sub), some_non_disj_fold(sub),
          hpair, some_non_disj_symm_fold(sub, hsub))
      Equal.cong(EvalRes, EvalRes, r => res_or(diag, r),
        res_or(res_or(some_list(row), some_list(col)), some_non_disj_full(sub)),
        res_or(some_list(row), some_non_disj_fold(sub)), hrest)

# [proof->req~behavioral-formula-denotation~1]
def no_disj_symm_fold(+m: EvalMatrix, +hsym: {eval_matrix_symm(m) == True{} : Bool}) ->
    {no_disj_full(m) == no_disj_fold(m) : EvalRes}:
  Equal.cong(EvalRes, EvalRes, r => res_not(r),
    some_disj_full(m), some_disj_fold(m), some_disj_symm_fold(m, hsym))

# [proof->req~behavioral-formula-denotation~1]
def no_non_disj_symm_fold(+m: EvalMatrix, +hsym: {eval_matrix_symm(m) == True{} : Bool}) ->
    {no_non_disj_full(m) == no_non_disj_fold(m) : EvalRes}:
  Equal.cong(EvalRes, EvalRes, r => res_not(r),
    some_non_disj_full(m), some_non_disj_fold(m), some_non_disj_symm_fold(m, hsym))

# ---------------------------------------------------------------------------
# 4. Data-first pair counting (`BoolMatrix`) for `one` / `lone` and even-count law
# ---------------------------------------------------------------------------

# [impl->req~behavioral-formula-denotation~1]
type BoolMatrix is Data:
  BMNil{}
  BMCons{+diag: Bool, +row: List<&2, Bool>, +col: List<&2, Bool>, +sub: BoolMatrix}

def bool_list_eq(+xs: List<&2, Bool>, +ys: List<&2, Bool>) -> Bool:
  match xs ys:
    case Nil{} Nil{}: True{}
    case Nil{} _ <> _: False{}
    case _ <> _ Nil{}: False{}
    case x <> xr y <> yr: Bool.and(Logic.bool_eq(x, y), bool_list_eq(xr, yr))

def bool_list_congr(+x1: Bool, +x2: Bool, +r1: List<&2, Bool>, +r2: List<&2, Bool>,
    hx: {x1 == x2 : Bool}, hr: {r1 == r2 : List<&2, Bool>}) ->
    {x1 <> r1 == x2 <> r2 : List<&2, Bool>}:
  Equal.trans(List<&2, Bool>, x1 <> r1, x2 <> r1, x2 <> r2,
    Equal.cong(Bool, List<&2, Bool>, a => a <> r1, x1, x2, hx),
    Equal.cong(List<&2, Bool>, List<&2, Bool>, t => x2 <> t, r1, r2, hr))

def bool_list_eq_sound(+xs: List<&2, Bool>, +ys: List<&2, Bool>,
    +h: {bool_list_eq(xs, ys) == True{} : Bool}) -> {xs == ys : List<&2, Bool>}:
  match xs ys:
    case Nil{} Nil{}: {==}
    case Nil{} y <> yr: Logic.false_eq_true_absurd(h, {Nil{} == y <> yr : List<&2, Bool>})
    case x <> xr Nil{}: Logic.false_eq_true_absurd(h, {x <> xr == Nil{} : List<&2, Bool>})
    case x <> xr y <> yr:
      bool_list_congr(x, y, xr, yr,
        Logic.bool_eq_sound(x, y, Logic.and_left(Logic.bool_eq(x, y), bool_list_eq(xr, yr), h)),
        bool_list_eq_sound(xr, yr, Logic.and_right(Logic.bool_eq(x, y), bool_list_eq(xr, yr), h)))

def bool_matrix_symm(+m: BoolMatrix) -> Bool:
  match m:
    case BMNil{}: True{}
    case BMCons{_, row, col, sub}:
      Bool.and(bool_list_eq(row, col), bool_matrix_symm(sub))

def count_list(+xs: List<&2, Bool>) -> Nat:
  match xs:
    case Nil{}: 0n
    case x <> rest: Nat.add(Logic.bool_to_nat(x), count_list(rest))

# [impl->req~behavioral-formula-denotation~1]
def count_disj_full(+m: BoolMatrix) -> Nat:
  match m:
    case BMNil{}: 0n
    case BMCons{_, row, col, sub}:
      Nat.add(Nat.add(count_list(row), count_list(col)), count_disj_full(sub))

# [impl->req~behavioral-formula-denotation~1]
def count_disj_fold(+m: BoolMatrix) -> Nat:
  match m:
    case BMNil{}: 0n
    case BMCons{_, row, _, sub}: Nat.add(count_list(row), count_disj_fold(sub))

# [impl->req~behavioral-formula-denotation~1]
def one_disj_full(+m: BoolMatrix) -> Bool:
  NatLib.nat_eq(count_disj_full(m), 1n)

def one_disj_fold(+m: BoolMatrix) -> Bool:
  NatLib.nat_eq(count_disj_fold(m), 1n)

# [impl->req~behavioral-formula-denotation~1]
def lone_disj_full(+m: BoolMatrix) -> Bool:
  NatLib.is_le(count_disj_full(m), 1n)

def lone_disj_fold(+m: BoolMatrix) -> Bool:
  NatLib.is_le(count_disj_fold(m), 1n)

def add_congr(+a1: Nat, +a2: Nat, +b1: Nat, +b2: Nat,
    ha: {a1 == a2 : Nat}, hb: {b1 == b2 : Nat}) ->
    {Nat.add(a1, b1) == Nat.add(a2, b2) : Nat}:
  Equal.trans(Nat, Nat.add(a1, b1), Nat.add(a2, b1), Nat.add(a2, b2),
    Equal.cong(Nat, Nat, x => Nat.add(x, b1), a1, a2, ha),
    Equal.cong(Nat, Nat, y => Nat.add(a2, y), b1, b2, hb))

def add_assoc(+a: Nat, +b: Nat, +c: Nat) ->
    {Nat.add(Nat.add(a, b), c) == Nat.add(a, Nat.add(b, c)) : Nat}:
  match a:
    case 0n: {==}
    case 1n+p:
      Equal.cong(Nat, Nat, x => 1n+x,
        Nat.add(Nat.add(p, b), c), Nat.add(p, Nat.add(b, c)), add_assoc(p, b, c))

def add_interchange(+a: Nat, +b: Nat, +c: Nat, +d: Nat) ->
    {Nat.add(Nat.add(a, b), Nat.add(c, d)) == Nat.add(Nat.add(a, c), Nat.add(b, d)) : Nat}:
  +e1: {Nat.add(Nat.add(a, b), Nat.add(c, d)) == Nat.add(a, Nat.add(b, Nat.add(c, d))) : Nat} =
    add_assoc(a, b, Nat.add(c, d))
  +e2: {Nat.add(b, Nat.add(c, d)) == Nat.add(Nat.add(b, c), d) : Nat} =
    Equal.sym(Nat, Nat.add(Nat.add(b, c), d), Nat.add(b, Nat.add(c, d)), add_assoc(b, c, d))
  +e3: {Nat.add(Nat.add(b, c), d) == Nat.add(Nat.add(c, b), d) : Nat} =
    Equal.cong(Nat, Nat, x => Nat.add(x, d), Nat.add(b, c), Nat.add(c, b), NatLib.add_comm(b, c))
  +e4: {Nat.add(Nat.add(c, b), d) == Nat.add(c, Nat.add(b, d)) : Nat} =
    add_assoc(c, b, d)
  +e24: {Nat.add(b, Nat.add(c, d)) == Nat.add(c, Nat.add(b, d)) : Nat} =
    Equal.trans(Nat, Nat.add(b, Nat.add(c, d)), Nat.add(Nat.add(b, c), d),
      Nat.add(c, Nat.add(b, d)), e2,
      Equal.trans(Nat, Nat.add(Nat.add(b, c), d), Nat.add(Nat.add(c, b), d),
        Nat.add(c, Nat.add(b, d)), e3, e4))
  +e5: {Nat.add(a, Nat.add(b, Nat.add(c, d))) == Nat.add(a, Nat.add(c, Nat.add(b, d))) : Nat} =
    Equal.cong(Nat, Nat, x => Nat.add(a, x),
      Nat.add(b, Nat.add(c, d)), Nat.add(c, Nat.add(b, d)), e24)
  +e6: {Nat.add(a, Nat.add(c, Nat.add(b, d))) == Nat.add(Nat.add(a, c), Nat.add(b, d)) : Nat} =
    Equal.sym(Nat, Nat.add(Nat.add(a, c), Nat.add(b, d)),
      Nat.add(a, Nat.add(c, Nat.add(b, d))), add_assoc(a, c, Nat.add(b, d)))
  Equal.trans(Nat, Nat.add(Nat.add(a, b), Nat.add(c, d)),
    Nat.add(a, Nat.add(b, Nat.add(c, d))), Nat.add(Nat.add(a, c), Nat.add(b, d)),
    e1, Equal.trans(Nat, Nat.add(a, Nat.add(b, Nat.add(c, d))),
      Nat.add(a, Nat.add(c, Nat.add(b, d))), Nat.add(Nat.add(a, c), Nat.add(b, d)), e5, e6))

# Universal even-count theorem: for ANY symmetric `BoolMatrix`, the full
# disjoint pair count equals twice the folded `i < j` pair count (`c + c`).
# Hence `one disj` is ALWAYS impossible (`c + c != 1`)!
# [proof->req~behavioral-formula-denotation~1]
def count_disj_symm_even(+m: BoolMatrix, +hsym: {bool_matrix_symm(m) == True{} : Bool}) ->
    {count_disj_full(m) == Nat.add(count_disj_fold(m), count_disj_fold(m)) : Nat}:
  match m:
    case BMNil{}: {==}
    case BMCons{_, row, col, sub}:
      +hrc: {row == col : List<&2, Bool>} =
        bool_list_eq_sound(row, col, Logic.and_left(bool_list_eq(row, col), bool_matrix_symm(sub), hsym))
      +hsub: {bool_matrix_symm(sub) == True{} : Bool} =
        Logic.and_right(bool_list_eq(row, col), bool_matrix_symm(sub), hsym)
      +r: Nat = count_list(row)
      +c: Nat = count_disj_fold(sub)
      +hcol: {count_list(col) == r : Nat} =
        Equal.cong(List<&2, Bool>, Nat, xs => count_list(xs), col, row,
          Equal.sym(List<&2, Bool>, row, col, hrc))
      +htail: {count_disj_full(sub) == Nat.add(c, c) : Nat} = count_disj_symm_even(sub, hsub)
      +h1: {Nat.add(Nat.add(r, count_list(col)), count_disj_full(sub)) ==
            Nat.add(Nat.add(r, r), Nat.add(c, c)) : Nat} =
        add_congr(
          Nat.add(r, count_list(col)), Nat.add(r, r),
          count_disj_full(sub), Nat.add(c, c),
          Equal.cong(Nat, Nat, x => Nat.add(r, x), count_list(col), r, hcol),
          htail)
      Equal.trans(Nat,
        Nat.add(Nat.add(r, count_list(col)), count_disj_full(sub)),
        Nat.add(Nat.add(r, r), Nat.add(c, c)),
        Nat.add(Nat.add(r, c), Nat.add(r, c)),
        h1, add_interchange(r, r, c, c))

# ---------------------------------------------------------------------------
# 5. Non-associative 1-decimal-digit half-up rounded multiplication
# ---------------------------------------------------------------------------

# [impl->req~behavioral-reference-atoms~1]
def round_mul10(+x: Nat, +y: Nat) -> Nat:
  Nat.div(Nat.add(Nat.mul(x, y), 5n), 10n)

def mul_zero_r(+a: Nat) -> {Nat.mul(a, 0n) == 0n : Nat}:
  match a:
    case 0n: {==}
    case 1n+p: mul_zero_r(p)

def mul_succ_r(+a: Nat, +b: Nat) -> {Nat.mul(a, 1n+b) == Nat.add(a, Nat.mul(a, b)) : Nat}:
  match a:
    case 0n: {==}
    case 1n+p:
      +ih: {Nat.mul(p, 1n+b) == Nat.add(p, Nat.mul(p, b)) : Nat} = mul_succ_r(p, b)
      +h1: {Nat.add(1n+b, Nat.mul(p, 1n+b)) == Nat.add(1n+b, Nat.add(p, Nat.mul(p, b))) : Nat} =
        Equal.cong(Nat, Nat, x => Nat.add(1n+b, x),
          Nat.mul(p, 1n+b), Nat.add(p, Nat.mul(p, b)), ih)
      +h2: {Nat.add(b, Nat.add(p, Nat.mul(p, b))) == Nat.add(p, Nat.add(b, Nat.mul(p, b))) : Nat} =
        Equal.trans(Nat,
          Nat.add(b, Nat.add(p, Nat.mul(p, b))),
          Nat.add(Nat.add(b, p), Nat.mul(p, b)),
          Nat.add(p, Nat.add(b, Nat.mul(p, b))),
          Equal.sym(Nat, Nat.add(Nat.add(b, p), Nat.mul(p, b)),
            Nat.add(b, Nat.add(p, Nat.mul(p, b))), add_assoc(b, p, Nat.mul(p, b))),
          Equal.trans(Nat,
            Nat.add(Nat.add(b, p), Nat.mul(p, b)),
            Nat.add(Nat.add(p, b), Nat.mul(p, b)),
            Nat.add(p, Nat.add(b, Nat.mul(p, b))),
            Equal.cong(Nat, Nat, x => Nat.add(x, Nat.mul(p, b)),
              Nat.add(b, p), Nat.add(p, b), NatLib.add_comm(b, p)),
            add_assoc(p, b, Nat.mul(p, b))))
      Equal.trans(Nat,
        Nat.add(1n+b, Nat.mul(p, 1n+b)),
        Nat.add(1n+b, Nat.add(p, Nat.mul(p, b))),
        1n+Nat.add(p, Nat.add(b, Nat.mul(p, b))),
        h1, Equal.cong(Nat, Nat, x => 1n+x,
          Nat.add(b, Nat.add(p, Nat.mul(p, b))),
          Nat.add(p, Nat.add(b, Nat.mul(p, b))), h2))

def mul_comm(+a: Nat, +b: Nat) -> {Nat.mul(a, b) == Nat.mul(b, a) : Nat}:
  match a:
    case 0n: Equal.sym(Nat, Nat.mul(b, 0n), 0n, mul_zero_r(b))
    case 1n+p:
      Equal.trans(Nat,
        Nat.add(b, Nat.mul(p, b)),
        Nat.add(b, Nat.mul(b, p)),
        Nat.mul(b, 1n+p),
        Equal.cong(Nat, Nat, x => Nat.add(b, x), Nat.mul(p, b), Nat.mul(b, p), mul_comm(p, b)),
        Equal.sym(Nat, Nat.mul(b, 1n+p), Nat.add(b, Nat.mul(b, p)), mul_succ_r(b, p)))

# Universal commutativity of `round_mul10`: commutativity alone does NOT imply
# 3-way swap symmetry!
# [proof->req~behavioral-formula-denotation~1]
def round_mul10_comm(+x: Nat, +y: Nat) -> {round_mul10(x, y) == round_mul10(y, x) : Nat}:
  Equal.cong(Nat, Nat, z => Nat.div(Nat.add(z, 5n), 10n),
    Nat.mul(x, y), Nat.mul(y, x), mul_comm(x, y))
