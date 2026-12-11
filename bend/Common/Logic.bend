import Base

# Reusable Data-kinded conjunction and disjunction for Bend 2 proof libraries.
# [impl->req~clafer-finite-checker~1]
def And(-A: Data, -B: Data) -> Data:
  Sigma<&2, &2, A, _ => B>

def OrData(-A: Data, -B: Data) -> Data:
  Either<&2, &2, A, B>

# Decidable boolean equality and its algebraic laws.
# [impl->req~clafer-finite-checker~1]
def bool_eq(+a: Bool, +b: Bool) -> Bool:
  match a b:
    case False{} False{}: True{}
    case False{} True{}: False{}
    case True{} False{}: False{}
    case True{} True{}: True{}

# [proof->req~clafer-finite-checker~1]
def bool_eq_refl(+a: Bool) -> {bool_eq(a, a) == True{} : Bool}:
  match a:
    case False{}: {==}
    case True{}: {==}

def BoolIsTrue(b: Bool) -> Data:
  match b:
    case False{}: Empty
    case True{}: Unit

def true_eq_false_empty(h: {True{} == False{} : Bool}) -> Empty:
  %h : BoolIsTrue(_)
  Unit{}

# [proof->req~clafer-finite-checker~1]
def bool_absurd(h: {True{} == False{} : Bool}, -R: Type) -> R:
  Empty.absurd(R, true_eq_false_empty(h))

# [proof->req~clafer-finite-checker~1]
def false_eq_true_absurd(h: {False{} == True{} : Bool}, -R: Type) -> R:
  bool_absurd(Equal.sym(Bool, False{}, True{}, h), R)

# [proof->req~clafer-finite-checker~1]
def bool_eq_sound(+a: Bool, +b: Bool, h: {bool_eq(a, b) == True{} : Bool}) -> {a == b : Bool}:
  match a b:
    case False{} False{}: {==}
    case False{} True{}: false_eq_true_absurd(h, {False{} == True{} : Bool})
    case True{} False{}: false_eq_true_absurd(h, {True{} == False{} : Bool})
    case True{} True{}: {==}

# [proof->req~clafer-finite-checker~1]
def bool_eq_complete(+a: Bool, +b: Bool, h: {a == b : Bool}) -> {bool_eq(a, b) == True{} : Bool}:
  %h : {bool_eq(a, _) == True{} : Bool}
  bool_eq_refl(a)

# Constructive encode-decode uniqueness of equality certificates on Bool.
def BoolCode(x: Bool, y: Bool) -> Data:
  match x y:
    case False{} False{}: Unit
    case True{} True{}: Unit
    case False{} True{}: Empty
    case True{} False{}: Empty

def bool_code_refl(+x: Bool) -> BoolCode(x, x):
  match x:
    case False{}: Unit{}
    case True{}: Unit{}

def bool_encode(+x: Bool, -y: Bool, path: {x == y : Bool}) -> BoolCode(x, y):
  %path : BoolCode(x, _)
  bool_code_refl(x)

def bool_decode(+x: Bool, +y: Bool, c: BoolCode(x, y)) -> {x == y : Bool}:
  match x y:
    case False{} False{}: {==}
    case True{} True{}: {==}
    case False{} True{}:
      match c:
    case True{} False{}:
      match c:

def bool_roundtrip_refl(+x: Bool) ->
    {bool_decode(x, x, bool_code_refl(x)) == {==} : {x == x : Bool}}:
  match x:
    case False{}: {==}
    case True{}: {==}

def bool_roundtrip(+x: Bool, +y: Bool, +path: {x == y : Bool}) ->
    {bool_decode(x, y, bool_encode(x, y, path)) == path : {x == y : Bool}}:
  %h@path : {bool_decode(x, _, bool_encode(x, _, h)) == h : {x == _ : Bool}}
  bool_roundtrip_refl(x)

def bool_code_unique(+x: Bool, +y: Bool, +c: BoolCode(x, y), +d: BoolCode(x, y)) ->
    {c == d : BoolCode(x, y)}:
  match x y:
    case False{} False{}:
      match c d:
        case Unit{} Unit{}: {==}
    case True{} True{}:
      match c d:
        case Unit{} Unit{}: {==}
    case False{} True{}:
      match c:
    case True{} False{}:
      match c:

def bool_path_unique(+x: Bool, +y: Bool, +p: {x == y : Bool}, +q: {x == y : Bool}) ->
    {p == q : {x == y : Bool}}:
  Equal.trans({x == y : Bool}, p, bool_decode(x, y, bool_encode(x, y, p)), q,
    Equal.sym({x == y : Bool}, bool_decode(x, y, bool_encode(x, y, p)), p, bool_roundtrip(x, y, p)),
    Equal.trans({x == y : Bool},
      bool_decode(x, y, bool_encode(x, y, p)),
      bool_decode(x, y, bool_encode(x, y, q)), q,
      Equal.cong(BoolCode(x, y), {x == y : Bool}, c => bool_decode(x, y, c),
        bool_encode(x, y, p), bool_encode(x, y, q),
        bool_code_unique(x, y, bool_encode(x, y, p), bool_encode(x, y, q))),
      bool_roundtrip(x, y, q)))

# [proof->req~clafer-finite-checker~1]
def true_unique(+b: Bool, +p: {b == True{} : Bool}, +q: {b == True{} : Bool}) ->
    {p == q : {b == True{} : Bool}}:
  bool_path_unique(b, True{}, p, q)

# Boolean connectives: negation, conjunction, disjunction, implication.
# [proof->req~clafer-finite-checker~1]
def not_true_to_false(+b: Bool, h: {Bool.not(b) == True{} : Bool}) -> {b == False{} : Bool}:
  match b:
    case False{}: {==}
    case True{}: false_eq_true_absurd(h, {True{} == False{} : Bool})

# [proof->req~clafer-finite-checker~1]
def not_false_to_true(+b: Bool, h: {Bool.not(b) == False{} : Bool}) -> {b == True{} : Bool}:
  match b:
    case False{}: bool_absurd(h, {False{} == True{} : Bool})
    case True{}: {==}

# [proof->req~clafer-finite-checker~1]
def and_left(+a: Bool, -b: Bool, h: {Bool.and(a, b) == True{} : Bool}) -> {a == True{} : Bool}:
  match a:
    case False{}: false_eq_true_absurd(h, {False{} == True{} : Bool})
    case True{}: {==}

# [proof->req~clafer-finite-checker~1]
def and_right(+a: Bool, -b: Bool, h: {Bool.and(a, b) == True{} : Bool}) -> {b == True{} : Bool}:
  match a:
    case False{}: false_eq_true_absurd(h, {b == True{} : Bool})
    case True{}: h

# [proof->req~clafer-finite-checker~1]
def and_join(-a: Bool, -b: Bool, ha: {a == True{} : Bool}, hb: {b == True{} : Bool}) ->
    {Bool.and(a, b) == True{} : Bool}:
  %Equal.sym(Bool, a, True{}, ha) : {Bool.and(_, b) == True{} : Bool}
  hb

# [proof->req~clafer-finite-checker~1]
def or_split(+a: Bool, +b: Bool, h: {Bool.or(a, b) == True{} : Bool}) ->
    OrData({a == True{} : Bool}, {b == True{} : Bool}):
  match a:
    case False{}: Inr{h}
    case True{}: Inl{{==}}

# [proof->req~clafer-finite-checker~1]
def or_left_true(-a: Bool, -b: Bool, ha: {a == True{} : Bool}) ->
    {Bool.or(a, b) == True{} : Bool}:
  %Equal.sym(Bool, a, True{}, ha) : {Bool.or(_, b) == True{} : Bool}
  {==}

# [proof->req~clafer-finite-checker~1]
def or_right_true(+a: Bool, -b: Bool, hb: {b == True{} : Bool}) ->
    {Bool.or(a, b) == True{} : Bool}:
  match a:
    case False{}: hb
    case True{}: {==}

# [impl->req~clafer-finite-checker~1]
def imp_bool(+a: Bool, +b: Bool) -> Bool:
  match a:
    case False{}: True{}
    case True{}: b

# [proof->req~clafer-finite-checker~1]
def imp_sound(+a: Bool, -b: Bool, h: {imp_bool(a, b) == True{} : Bool},
    ha: {a == True{} : Bool}) -> {b == True{} : Bool}:
  match a:
    case False{}: false_eq_true_absurd(ha, {b == True{} : Bool})
    case True{}: h

# [proof->req~clafer-finite-checker~1]
def imp_complete(+a: Bool, -b: Bool,
    f: {a == True{} : Bool} -> {b == True{} : Bool}) -> {imp_bool(a, b) == True{} : Bool}:
  match a:
    case False{}: {==}
    case True{}: f({==})

# [proof->req~clafer-finite-checker~1]
def imp_refute(+a: Bool, -b: Bool, h: {imp_bool(a, b) == False{} : Bool}) ->
    And({a == True{} : Bool}, {b == False{} : Bool}):
  match a:
    case False{}: bool_absurd(h, And({False{} == True{} : Bool}, {b == False{} : Bool}))
    case True{}: ({==}, h)

# [impl->req~clafer-finite-checker~1]
def bool_to_nat(b: Bool) -> Nat:
  match b:
    case True{}: 1n
    case False{}: 0n
