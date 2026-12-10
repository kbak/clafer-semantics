import Base
import ./Binding.bend as Binding
import ./Fragment.bend as Fragment
import ./Navigation.bend as Navigation
import ../../FormalCD/integer/Integer.bend as Z
import ../../FormalCD/integer/Order.bend as Order
import ../../FormalCD/integer/OrderNat.bend as NatOrder
import ../../FormalCD/integer/Realization.bend as R
import ../../DPGraph/ambient/Vertex.bend as Vertex

# SoSyM Appendix 6 (PDF p.34), D.3–D.4, §5.3 and §5.5:
# structural strict order `<` on Z.Integer, equivalence between `not (d < e)`
# and `e <= d` (accepted Q7 direction: display.version >= server.version),
# relational partial comparison semantics, uniqueness, and definedness.

def absurd(-A: Type, e: Empty) -> A:
  match e:

# ============================================================================
# 1. Structural strict order `<` on Z.Integer and `not (d < e) == (e <= d)`
# ============================================================================

def nat_lt(a: Nat, b: Nat) -> Bool:
  match a b:
    case 0n 0n: False{}
    case 0n 1n+q: True{}
    case 1n+p 0n: False{}
    case 1n+p 1n+q: nat_lt(p, q)

def not_nat_lt_eq_le(+a: Nat, +b: Nat) ->
    {Bool.not(nat_lt(a, b)) == NatOrder.compare(b, a) : Bool}:
  match a b:
    case 0n 0n: {==}
    case 0n 1n+q: {==}
    case 1n+p 0n: {==}
    case 1n+p 1n+q: not_nat_lt_eq_le(p, q)

# Canonical signed-natural strict `<`: Negative(m) denotes -(m+1).
# [impl->req~clafer-version-navigation~1]
def int_lt(d: Z.Integer, e: Z.Integer) -> Bool:
  match d e:
    case Z.Nonnegative{m} Z.Nonnegative{n}: nat_lt(m, n)
    case Z.Negative{m} Z.Negative{n}: nat_lt(n, m)
    case Z.Negative{m} Z.Nonnegative{n}: True{}
    case Z.Nonnegative{m} Z.Negative{n}: False{}

# Accepted Q7 equivalence: `not (d < e)` coincides with `e <= d`.
# [proof->req~clafer-version-navigation~1]
def not_lt_eq_le(+d: Z.Integer, +e: Z.Integer) ->
    {Bool.not(int_lt(d, e)) == Order.compare(e, d) : Bool}:
  match d e:
    case Z.Nonnegative{m} Z.Nonnegative{n}: not_nat_lt_eq_le(m, n)
    case Z.Negative{m} Z.Negative{n}: not_nat_lt_eq_le(n, m)
    case Z.Negative{m} Z.Nonnegative{n}: {==}
    case Z.Nonnegative{m} Z.Negative{n}: {==}

# ============================================================================
# 2. Relational partial comparison semantics (`display.version >= server.version`)
# ============================================================================

# Graph of partial evaluation of `compareVersions` on ambient predicates.
# [impl->req~clafer-version-navigation~1]
def CompareVersionsValid(-U: Data, +r: R.Code<U>,
    -displayP: U -> Type, -serverP: U -> Type, res: Maybe<&2, Bool>) -> Type:
  match res:
    case None{}:
      (Navigation.PredWellDefined(U, r, displayP) & Navigation.PredWellDefined(U, r, serverP)) -> Empty
    case Some{b}:
      &d: Z.Integer -> (&e: Z.Integer ->
        (Navigation.PredExtracts(U, r, displayP, d) &
         (Navigation.PredExtracts(U, r, serverP, e) &
          {Order.compare(e, d) == b : Bool})))

# [proof->req~clafer-version-navigation~1]
def compare_versions_encoded(-U: Data, +r: R.Code<U>,
    -displayP: U -> Type, -serverP: U -> Type, +d: Z.Integer, +e: Z.Integer,
    hd: Navigation.PredExtracts(U, r, displayP, d),
    he: Navigation.PredExtracts(U, r, serverP, e)) ->
    CompareVersionsValid(U, r, displayP, serverP, Some{Order.compare(e, d)}):
  (d, (e, (hd, (he, {==}))))

# [proof->req~clafer-version-navigation~1]
def compare_versions_not_less(-U: Data, +r: R.Code<U>,
    -displayP: U -> Type, -serverP: U -> Type, +d: Z.Integer, +e: Z.Integer,
    hd: Navigation.PredExtracts(U, r, displayP, d),
    he: Navigation.PredExtracts(U, r, serverP, e)) ->
    CompareVersionsValid(U, r, displayP, serverP, Some{Bool.not(int_lt(d, e))}):
  (d, (e, (hd, (he,
    Equal.sym(Bool, Bool.not(int_lt(d, e)), Order.compare(e, d), not_lt_eq_le(d, e))))))

def none_left_at(-U: Data, +r: R.Code<U>, -displayP: U -> Type, -serverP: U -> Type,
    bad: Navigation.PredResult(U, r, displayP, None{}),
    both: Navigation.PredWellDefined(U, r, displayP) & Navigation.PredWellDefined(U, r, serverP)) -> Empty:
  match both:
    case (wd_d, wd_s): bad(wd_d)

# [proof->req~clafer-version-navigation~1]
def compare_versions_none_left(-U: Data, +r: R.Code<U>, -displayP: U -> Type, -serverP: U -> Type,
    bad: Navigation.PredResult(U, r, displayP, None{})) ->
    CompareVersionsValid(U, r, displayP, serverP, None{}):
  both => none_left_at(U, r, displayP, serverP, bad, both)

def none_right_at(-U: Data, +r: R.Code<U>, -displayP: U -> Type, -serverP: U -> Type,
    bad: Navigation.PredResult(U, r, serverP, None{}),
    both: Navigation.PredWellDefined(U, r, displayP) & Navigation.PredWellDefined(U, r, serverP)) -> Empty:
  match both:
    case (wd_d, wd_s): bad(wd_s)

# [proof->req~clafer-version-navigation~1]
def compare_versions_none_right(-U: Data, +r: R.Code<U>, -displayP: U -> Type, -serverP: U -> Type,
    bad: Navigation.PredResult(U, r, serverP, None{})) ->
    CompareVersionsValid(U, r, displayP, serverP, None{}):
  both => none_right_at(U, r, displayP, serverP, bad, both)

# Uniqueness of CompareVersionsValid results via left & right PredExtracts uniqueness.
def refute_none_some_inner(-U: Data, +r: R.Code<U>, -displayP: U -> Type, -serverP: U -> Type,
    +b: Bool,
    no: (Navigation.PredWellDefined(U, r, displayP) & Navigation.PredWellDefined(U, r, serverP)) -> Empty,
    +d: Z.Integer, +e: Z.Integer,
    body: Navigation.PredExtracts(U, r, displayP, d) &
      (Navigation.PredExtracts(U, r, serverP, e) & {Order.compare(e, d) == b : Bool})) -> Empty:
  match body:
    case (hd, (he, eq)):
      no(((d, hd), (e, he)))

def refute_none_some_e(-U: Data, +r: R.Code<U>, -displayP: U -> Type, -serverP: U -> Type,
    +b: Bool,
    no: (Navigation.PredWellDefined(U, r, displayP) & Navigation.PredWellDefined(U, r, serverP)) -> Empty,
    +d: Z.Integer,
    rest: &e: Z.Integer ->
      (Navigation.PredExtracts(U, r, displayP, d) &
       (Navigation.PredExtracts(U, r, serverP, e) & {Order.compare(e, d) == b : Bool}))) -> Empty:
  match rest:
    case (e, body):
      refute_none_some_inner(U, r, displayP, serverP, b, no, d, e, body)

def refute_none_some(-U: Data, +r: R.Code<U>, -displayP: U -> Type, -serverP: U -> Type,
    +b: Bool,
    no: CompareVersionsValid(U, r, displayP, serverP, None{}),
    yes: CompareVersionsValid(U, r, displayP, serverP, Some{b})) -> Empty:
  match yes:
    case (d, rest):
      refute_none_some_e(U, r, displayP, serverP, b, no, d, rest)

def compare_bool_eq(+d1: Z.Integer, +e1: Z.Integer, +d2: Z.Integer, +e2: Z.Integer,
    +b1: Bool, +b2: Bool,
    eq_d: {d1 == d2 : Z.Integer}, eq_e: {e1 == e2 : Z.Integer},
    eq1: {Order.compare(e1, d1) == b1 : Bool},
    eq2: {Order.compare(e2, d2) == b2 : Bool}) -> {b1 == b2 : Bool}:
  Equal.trans(Bool, b1, Order.compare(e1, d1), b2,
    Equal.sym(Bool, Order.compare(e1, d1), b1, eq1),
    Equal.trans(Bool, Order.compare(e1, d1), Order.compare(e2, d1), b2,
      Equal.cong(Z.Integer, Bool, x => Order.compare(x, d1), e1, e2, eq_e),
      Equal.trans(Bool, Order.compare(e2, d1), Order.compare(e2, d2), b2,
        Equal.cong(Z.Integer, Bool, x => Order.compare(e2, x), d1, d2, eq_d),
        eq2)))

def unique_some_finish(-U: Data, +r: R.Code<U>, -displayP: U -> Type, -serverP: U -> Type,
    rv_display: R.Valid(U, r), rv_server: R.Valid(U, r),
    +b1: Bool, +b2: Bool,
    +d1: Z.Integer, +e1: Z.Integer,
    body1: Navigation.PredExtracts(U, r, displayP, d1) &
      (Navigation.PredExtracts(U, r, serverP, e1) & {Order.compare(e1, d1) == b1 : Bool}),
    +d2: Z.Integer, +e2: Z.Integer,
    body2: Navigation.PredExtracts(U, r, displayP, d2) &
      (Navigation.PredExtracts(U, r, serverP, e2) & {Order.compare(e2, d2) == b2 : Bool})) ->
    {b1 == b2 : Bool}:
  match body1:
    case (hd1, (he1, eq1)):
      match body2:
        case (hd2, (he2, eq2)):
          compare_bool_eq(d1, e1, d2, e2, b1, b2,
            Navigation.pred_extracts_unique(U, r, displayP, d1, d2, rv_display, hd1, hd2),
            Navigation.pred_extracts_unique(U, r, serverP, e1, e2, rv_server, he1, he2),
            eq1, eq2)

def unique_some_e2(-U: Data, +r: R.Code<U>, -displayP: U -> Type, -serverP: U -> Type,
    rv_display: R.Valid(U, r), rv_server: R.Valid(U, r),
    +b1: Bool, +b2: Bool,
    +d1: Z.Integer, +e1: Z.Integer,
    body1: Navigation.PredExtracts(U, r, displayP, d1) &
      (Navigation.PredExtracts(U, r, serverP, e1) & {Order.compare(e1, d1) == b1 : Bool}),
    +d2: Z.Integer,
    rest2: &e2: Z.Integer ->
      (Navigation.PredExtracts(U, r, displayP, d2) &
       (Navigation.PredExtracts(U, r, serverP, e2) & {Order.compare(e2, d2) == b2 : Bool}))) ->
    {b1 == b2 : Bool}:
  match rest2:
    case (e2, body2):
      unique_some_finish(U, r, displayP, serverP, rv_display, rv_server,
        b1, b2, d1, e1, body1, d2, e2, body2)

def unique_some_d2(-U: Data, +r: R.Code<U>, -displayP: U -> Type, -serverP: U -> Type,
    rv_display: R.Valid(U, r), rv_server: R.Valid(U, r),
    +b1: Bool, +b2: Bool,
    +d1: Z.Integer, +e1: Z.Integer,
    body1: Navigation.PredExtracts(U, r, displayP, d1) &
      (Navigation.PredExtracts(U, r, serverP, e1) & {Order.compare(e1, d1) == b1 : Bool}),
    h2: CompareVersionsValid(U, r, displayP, serverP, Some{b2})) ->
    {b1 == b2 : Bool}:
  match h2:
    case (d2, rest2):
      unique_some_e2(U, r, displayP, serverP, rv_display, rv_server,
        b1, b2, d1, e1, body1, d2, rest2)

def unique_some_e1(-U: Data, +r: R.Code<U>, -displayP: U -> Type, -serverP: U -> Type,
    rv_display: R.Valid(U, r), rv_server: R.Valid(U, r),
    +b1: Bool, +b2: Bool,
    +d1: Z.Integer,
    rest1: &e1: Z.Integer ->
      (Navigation.PredExtracts(U, r, displayP, d1) &
       (Navigation.PredExtracts(U, r, serverP, e1) & {Order.compare(e1, d1) == b1 : Bool})),
    h2: CompareVersionsValid(U, r, displayP, serverP, Some{b2})) ->
    {b1 == b2 : Bool}:
  match rest1:
    case (e1, body1):
      unique_some_d2(U, r, displayP, serverP, rv_display, rv_server,
        b1, b2, d1, e1, body1, h2)

def unique_some(-U: Data, +r: R.Code<U>, -displayP: U -> Type, -serverP: U -> Type,
    rv_display: R.Valid(U, r), rv_server: R.Valid(U, r),
    +b1: Bool, +b2: Bool,
    h1: CompareVersionsValid(U, r, displayP, serverP, Some{b1}),
    h2: CompareVersionsValid(U, r, displayP, serverP, Some{b2})) ->
    {b1 == b2 : Bool}:
  match h1:
    case (d1, rest1):
      unique_some_e1(U, r, displayP, serverP, rv_display, rv_server,
        b1, b2, d1, rest1, h2)

# [proof->req~clafer-version-navigation~1]
def compare_versions_unique(-U: Data, +r: R.Code<U>, -displayP: U -> Type, -serverP: U -> Type,
    rv_display: R.Valid(U, r), rv_server: R.Valid(U, r),
    +r1: Maybe<&2, Bool>, +r2: Maybe<&2, Bool>,
    h1: CompareVersionsValid(U, r, displayP, serverP, r1),
    h2: CompareVersionsValid(U, r, displayP, serverP, r2)) ->
    {r1 == r2 : Maybe<&2, Bool>}:
  match r1 r2:
    case None{} None{}: {==}
    case None{} Some{b2}:
      absurd({None{} == Some{b2} : Maybe<&2, Bool>},
        refute_none_some(U, r, displayP, serverP, b2, h1, h2))
    case Some{b1} None{}:
      absurd({Some{b1} == None{} : Maybe<&2, Bool>},
        refute_none_some(U, r, displayP, serverP, b1, h2, h1))
    case Some{b1} Some{b2}:
      Equal.cong(Bool, Maybe<&2, Bool>, b => Some{b}, b1, b2,
        unique_some(U, r, displayP, serverP, rv_display, rv_server, b1, b2, h1, h2))

# Definedness of the Appendix 6 comparison independent of its boolean truth value.
def comparison_defined_e(-U: Data, +r: R.Code<U>, -displayP: U -> Type, -serverP: U -> Type,
    +d: Z.Integer, hd: Navigation.PredExtracts(U, r, displayP, d),
    +e: Z.Integer, he: Navigation.PredExtracts(U, r, serverP, e)) ->
    &res: Bool -> CompareVersionsValid(U, r, displayP, serverP, Some{res}):
  (Order.compare(e, d), compare_versions_encoded(U, r, displayP, serverP, d, e, hd, he))

def comparison_defined_server(-U: Data, +r: R.Code<U>, -displayP: U -> Type, -serverP: U -> Type,
    +d: Z.Integer, hd: Navigation.PredExtracts(U, r, displayP, d),
    wd_s: Navigation.PredWellDefined(U, r, serverP)) ->
    &res: Bool -> CompareVersionsValid(U, r, displayP, serverP, Some{res}):
  match wd_s:
    case (e, he):
      comparison_defined_e(U, r, displayP, serverP, d, hd, e, he)

def comparison_defined_display(-U: Data, +r: R.Code<U>, -displayP: U -> Type, -serverP: U -> Type,
    wd_d: Navigation.PredWellDefined(U, r, displayP),
    wd_s: Navigation.PredWellDefined(U, r, serverP)) ->
    &res: Bool -> CompareVersionsValid(U, r, displayP, serverP, Some{res}):
  match wd_d:
    case (d, hd):
      comparison_defined_server(U, r, displayP, serverP, d, hd, wd_s)

def comparison_defined_from_operands(-U: Data, +r: R.Code<U>,
    -displayP: U -> Type, -serverP: U -> Type,
    ops: Navigation.PredWellDefined(U, r, displayP) & Navigation.PredWellDefined(U, r, serverP)) ->
    &res: Bool -> CompareVersionsValid(U, r, displayP, serverP, Some{res}):
  match ops:
    case (wd_d, wd_s):
      comparison_defined_display(U, r, displayP, serverP, wd_d, wd_s)

# [proof->req~clafer-version-navigation~1]
def comparison_defined(-U: Data, +r: R.Code<U>, +m: Binding.ModelCode<Fragment.support(), U>,
    m_display1: Navigation.Model<U, r, m>, m_display2: Navigation.Model<U, r, m>,
    m_server1: Navigation.Model<U, r, m>, m_server2: Navigation.Model<U, r, m>,
    +d: U,
    hd: Vertex.Contains(U, Binding.obj_at(Fragment.support(), U, m, Fragment.v_display()), d)) ->
    &res: Bool -> CompareVersionsValid(U, r,
      Navigation.display_version_objects(U, m, d),
      Navigation.server_version_objects(U, m, d),
      Some{res}):
  comparison_defined_from_operands(U, r,
    Navigation.display_version_objects(U, m, d),
    Navigation.server_version_objects(U, m, d),
    Navigation.operands_defined(U, r, m, m_display1, m_display2, m_server1, m_server2, d, hd))
