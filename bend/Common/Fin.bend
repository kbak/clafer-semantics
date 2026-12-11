import Base
import ./Logic.bend as Logic
import ./Nat.bend as NatLib

# Bounded finite indices (At/Fin) and Data-kinded length-indexed vectors (Vec).
# [impl->req~clafer-finite-checker~1]
type Step<-A: Data> is Data:
  ZeroIndex{}
  NextIndex{+pred: A}

# [impl->req~clafer-finite-checker~1]
def At(n: Nat) -> Data:
  match n:
    case 0n: Empty
    case 1n+p: Step<At(p)>

# [impl->req~clafer-finite-checker~1]
def Fin(n: Nat) -> Data:
  At(n)

def zero(-n: Nat) -> At(1n+n):
  ZeroIndex{}

def next(-n: Nat, i: At(n)) -> At(1n+n):
  NextIndex{i}

# [impl->req~clafer-finite-checker~1]
def fin_to_nat(+n: Nat, i: At(n)) -> Nat:
  match n:
    case 0n: Empty.absurd(Nat, i)
    case 1n+p:
      match i:
        case ZeroIndex{}: 0n
        case NextIndex{j}: 1n+fin_to_nat(p, j)

# [impl->req~clafer-finite-checker~1]
def fin_eq(+n: Nat, +i: At(n), +j: At(n)) -> Bool:
  match n:
    case 0n: Empty.absurd(Bool, i)
    case 1n+p:
      match i j:
        case ZeroIndex{} ZeroIndex{}: True{}
        case ZeroIndex{} NextIndex{_}: False{}
        case NextIndex{_} ZeroIndex{}: False{}
        case NextIndex{a} NextIndex{b}: fin_eq(p, a, b)

# [proof->req~clafer-finite-checker~1]
def fin_eq_refl(+n: Nat, +i: At(n)) -> {fin_eq(n, i, i) == True{} : Bool}:
  match n:
    case 0n: Empty.absurd({fin_eq(0n, i, i) == True{} : Bool}, i)
    case 1n+p:
      match i:
        case ZeroIndex{}: {==}
        case NextIndex{a}: fin_eq_refl(p, a)

# [proof->req~clafer-finite-checker~1]
def fin_eq_sound(+n: Nat, +i: At(n), +j: At(n), h: {fin_eq(n, i, j) == True{} : Bool}) ->
    {i == j : At(n)}:
  match n:
    case 0n: Empty.absurd({i == j : At(0n)}, i)
    case 1n+p:
      match i j:
        case ZeroIndex{} ZeroIndex{}: {==}
        case ZeroIndex{} NextIndex{b}:
          Logic.false_eq_true_absurd(h, {ZeroIndex{} == NextIndex{b} : At(1n+p)})
        case NextIndex{a} ZeroIndex{}:
          Logic.false_eq_true_absurd(h, {NextIndex{a} == ZeroIndex{} : At(1n+p)})
        case NextIndex{a} NextIndex{b}:
          Equal.cong(At(p), At(1n+p), x => NextIndex{x}, a, b, fin_eq_sound(p, a, b, h))

# [proof->req~clafer-finite-checker~1]
def fin_eq_complete(+n: Nat, +i: At(n), +j: At(n), h: {i == j : At(n)}) ->
    {fin_eq(n, i, j) == True{} : Bool}:
  %h : {fin_eq(n, i, _) == True{} : Bool}
  fin_eq_refl(n, i)

# Data-kinded length-indexed vectors.
# [impl->req~clafer-finite-checker~1]
type VNil is Data:
  VNil{}

# [impl->req~clafer-finite-checker~1]
type Cell<-A: Data, -Tail: Data> is Data:
  Cell{+head: A, +tail: Tail}

# [impl->req~clafer-finite-checker~1]
def Vec(-A: Data, n: Nat) -> Data:
  match n:
    case 0n: VNil
    case 1n+p: Cell<A, Vec(A, p)>

def vnil(-A: Data) -> Vec(A, 0n):
  VNil{}

def vcons(-A: Data, -n: Nat, head: A, tail: Vec(A, n)) -> Vec(A, 1n+n):
  Cell{head, tail}

# [impl->req~clafer-finite-checker~1]
def get(-A: Data, +n: Nat, +xs: Vec(A, n), i: At(n)) -> A:
  match n:
    case 0n: Empty.absurd(A, i)
    case 1n+p:
      match xs:
        case Cell{hd, tl}:
          match i:
            case ZeroIndex{}: hd
            case NextIndex{j}: get(A, p, tl, j)

# [impl->req~clafer-finite-checker~1]
def set(-A: Data, +n: Nat, xs: Vec(A, n), i: At(n), v: A) -> Vec(A, n):
  match n:
    case 0n: Empty.absurd(Vec(A, 0n), i)
    case 1n+p:
      match xs:
        case Cell{hd, tl}:
          match i:
            case ZeroIndex{}: Cell{v, tl}
            case NextIndex{j}: Cell{hd, set(A, p, tl, j, v)}

def vec_map_next(+n: Nat, +m: Nat, xs: Vec(At(n), m)) -> Vec(At(1n+n), m):
  match m:
    case 0n: VNil{}
    case 1n+q:
      match xs:
        case Cell{hd, tl}: Cell{NextIndex{hd}, vec_map_next(n, q, tl)}

# [impl->req~clafer-finite-checker~1]
def indices(+n: Nat) -> Vec(At(n), n):
  match n:
    case 0n: VNil{}
    case 1n+p: Cell{ZeroIndex{}, vec_map_next(p, p, indices(p))}

# [impl->req~clafer-finite-checker~1]
def vec_all_true(+n: Nat, xs: Vec(Bool, n)) -> Bool:
  match n:
    case 0n: True{}
    case 1n+p:
      match xs:
        case Cell{hd, tl}: Bool.and(hd, vec_all_true(p, tl))

# [impl->req~clafer-finite-checker~1]
def vec_any_true(+n: Nat, xs: Vec(Bool, n)) -> Bool:
  match n:
    case 0n: False{}
    case 1n+p:
      match xs:
        case Cell{hd, tl}: Bool.or(hd, vec_any_true(p, tl))

# [impl->req~clafer-finite-checker~1]
def count_true(+n: Nat, +xs: Vec(Bool, n)) -> Nat:
  match n:
    case 0n: 0n
    case 1n+p:
      match xs:
        case Cell{hd, tl}:
          match hd:
            case True{}: 1n+count_true(p, tl)
            case False{}: count_true(p, tl)

# [impl->req~clafer-finite-checker~1]
def enum_true(+n: Nat, +xs: Vec(Bool, n)) -> Vec(At(n), count_true(n, xs)):
  match n:
    case 0n: VNil{}
    case 1n+p:
      match xs:
        case Cell{hd, tl}:
          match hd:
            case True{}: Cell{ZeroIndex{}, vec_map_next(p, count_true(p, tl), enum_true(p, tl))}
            case False{}: vec_map_next(p, count_true(p, tl), enum_true(p, tl))

# [impl->req~clafer-finite-checker~1]
def pos_of_true(+n: Nat, +xs: Vec(Bool, n), +i: At(n),
    h: {get(Bool, n, xs, i) == True{} : Bool}) -> At(count_true(n, xs)):
  match n:
    case 0n: Empty.absurd(At(0n), i)
    case 1n+p:
      match xs:
        case Cell{hd, tl}:
          match hd:
            case True{}:
              match i:
                case ZeroIndex{}: ZeroIndex{}
                case NextIndex{j}: NextIndex{pos_of_true(p, tl, j, h)}
            case False{}:
              match i:
                case ZeroIndex{}: Logic.false_eq_true_absurd(h, At(count_true(p, tl)))
                case NextIndex{j}: pos_of_true(p, tl, j, h)

def get_vec_map_next(+n: Nat, +m: Nat, +xs: Vec(At(n), m), +i: At(m)) ->
    {get(At(1n+n), m, vec_map_next(n, m, xs), i) == NextIndex{get(At(n), m, xs, i)} : At(1n+n)}:
  match m:
    case 0n:
      Empty.absurd(
        {get(At(1n+n), 0n, vec_map_next(n, 0n, xs), i) == NextIndex{get(At(n), 0n, xs, i)} : At(1n+n)},
        i)
    case 1n+q:
      match xs:
        case Cell{hd, tl}:
          match i:
            case ZeroIndex{}: {==}
            case NextIndex{j}: get_vec_map_next(n, q, tl, j)

# [proof->req~clafer-finite-checker~1]
def get_enum_pos_of_true(+n: Nat, +xs: Vec(Bool, n), +i: At(n),
    +h: {get(Bool, n, xs, i) == True{} : Bool}) ->
    {get(At(n), count_true(n, xs), enum_true(n, xs), pos_of_true(n, xs, i, h)) == i : At(n)}:
  match n:
    case 0n:
      Empty.absurd(
        {get(At(0n), count_true(0n, xs), enum_true(0n, xs), pos_of_true(0n, xs, i, h)) == i : At(0n)},
        i)
    case 1n+p:
      match xs:
        case Cell{hd, tl}:
          match hd:
            case True{}:
              match i:
                case ZeroIndex{}: {==}
                case NextIndex{j}:
                  Equal.trans(At(1n+p),
                    get(At(1n+p), count_true(p, tl), vec_map_next(p, count_true(p, tl), enum_true(p, tl)),
                      pos_of_true(p, tl, j, h)),
                    NextIndex{get(At(p), count_true(p, tl), enum_true(p, tl), pos_of_true(p, tl, j, h))},
                    NextIndex{j},
                    get_vec_map_next(p, count_true(p, tl), enum_true(p, tl), pos_of_true(p, tl, j, h)),
                    Equal.cong(At(p), At(1n+p), x => NextIndex{x},
                      get(At(p), count_true(p, tl), enum_true(p, tl), pos_of_true(p, tl, j, h)),
                      j, get_enum_pos_of_true(p, tl, j, h)))
            case False{}:
              match i:
                case ZeroIndex{}:
                  Logic.false_eq_true_absurd(h,
                    {get(At(1n+p), count_true(p, tl), vec_map_next(p, count_true(p, tl), enum_true(p, tl)),
                       pos_of_true(1n+p, Cell{False{}, tl}, ZeroIndex{}, h)) == ZeroIndex{} : At(1n+p)})
                case NextIndex{j}:
                  Equal.trans(At(1n+p),
                    get(At(1n+p), count_true(p, tl), vec_map_next(p, count_true(p, tl), enum_true(p, tl)),
                      pos_of_true(p, tl, j, h)),
                    NextIndex{get(At(p), count_true(p, tl), enum_true(p, tl), pos_of_true(p, tl, j, h))},
                    NextIndex{j},
                    get_vec_map_next(p, count_true(p, tl), enum_true(p, tl), pos_of_true(p, tl, j, h)),
                    Equal.cong(At(p), At(1n+p), x => NextIndex{x},
                      get(At(p), count_true(p, tl), enum_true(p, tl), pos_of_true(p, tl, j, h)),
                      j, get_enum_pos_of_true(p, tl, j, h)))

# Data-kinded pointwise vector equality and extensionality (zero affine-closure fighting).
# [impl->req~clafer-finite-checker~1]
def VecEq(-A: Data, +n: Nat, +xs: Vec(A, n), +ys: Vec(A, n)) -> Data:
  match n:
    case 0n: Unit
    case 1n+p:
      match xs ys:
        case Cell{hx, tx} Cell{hy, ty}:
          Cell<{hx == hy : A}, VecEq(A, p, tx, ty)>

def cell_congr(-A: Data, -B: Data, +a1: A, +a2: A, +b1: B, +b2: B,
    ea: {a1 == a2 : A}, eb: {b1 == b2 : B}) -> {Cell{a1, b1} == Cell{a2, b2} : Cell<A, B>}:
  Equal.trans(Cell<A, B>, Cell{a1, b1}, Cell{a2, b1}, Cell{a2, b2},
    Equal.cong(A, Cell<A, B>, x => Cell{x, b1}, a1, a2, ea),
    Equal.cong(B, Cell<A, B>, y => Cell{a2, y}, b1, b2, eb))

# [proof->req~clafer-finite-checker~1]
def vec_ext(-A: Data, +n: Nat, +xs: Vec(A, n), +ys: Vec(A, n),
    eqs: VecEq(A, n, xs, ys)) -> {xs == ys : Vec(A, n)}:
  match n:
    case 0n:
      match xs ys:
        case VNil{} VNil{}: {==}
    case 1n+p:
      match xs ys eqs:
        case Cell{hx, tx} Cell{hy, ty} Cell{eh, et}:
          cell_congr(A, Vec(A, p), hx, hy, tx, ty, eh, vec_ext(A, p, tx, ty, et))

def vec_eq_refl(-A: Data, +n: Nat, +xs: Vec(A, n)) -> VecEq(A, n, xs, xs):
  match n:
    case 0n: Unit{}
    case 1n+p:
      match xs:
        case Cell{hx, tx}: Cell{{==}, vec_eq_refl(A, p, tx)}

def vec_eq_of_eq(-A: Data, +n: Nat, +xs: Vec(A, n), +ys: Vec(A, n),
    h: {xs == ys : Vec(A, n)}) -> VecEq(A, n, xs, ys):
  %h : VecEq(A, n, xs, _)
  vec_eq_refl(A, n, xs)

def vec_eq_get(-A: Data, +n: Nat, +xs: Vec(A, n), +ys: Vec(A, n),
    +eqs: VecEq(A, n, xs, ys), +i: At(n)) ->
    {get(A, n, xs, i) == get(A, n, ys, i) : A}:
  match n:
    case 0n: Empty.absurd({get(A, 0n, xs, i) == get(A, 0n, ys, i) : A}, i)
    case 1n+p:
      match xs ys eqs:
        case Cell{hx, tx} Cell{hy, ty} Cell{eh, et}:
          match i:
            case ZeroIndex{}: eh
            case NextIndex{j}: vec_eq_get(A, p, tx, ty, et, j)

# One-shot pointwise closure extensionality for decidable Bool / Nat / Fin vectors
# (queries the affine pointwise hypothesis at most once, on the first differing slot).
type BoolScan<-n: Nat, -xs: Vec(Bool, n), -ys: Vec(Bool, n)> is Data:
  BoolAllSame{+eq: {xs == ys : Vec(Bool, n)}}
  BoolFirstDiff{+idx: At(n), +neq: {Logic.bool_eq(get(Bool, n, xs, idx), get(Bool, n, ys, idx)) == False{} : Bool}}

def lift_bool_scan(+p: Nat, +b: Bool, +tx: Vec(Bool, p), +ty: Vec(Bool, p),
    res: BoolScan<p, tx, ty>) -> BoolScan<1n+p, Cell{b, tx}, Cell{b, ty}>:
  match res:
    case BoolAllSame{eq}:
      BoolAllSame{Equal.cong(Vec(Bool, p), Vec(Bool, 1n+p), t => Cell{b, t}, tx, ty, eq)}
    case BoolFirstDiff{j, neq}:
      BoolFirstDiff{NextIndex{j}, neq}

def scan_bool_vec(+n: Nat, +xs: Vec(Bool, n), +ys: Vec(Bool, n)) -> BoolScan<n, xs, ys>:
  match n:
    case 0n:
      match xs ys:
        case VNil{} VNil{}: BoolAllSame{{==}}
    case 1n+p:
      match xs ys:
        case Cell{False{}, tx} Cell{False{}, ty}: lift_bool_scan(p, False{}, tx, ty, scan_bool_vec(p, tx, ty))
        case Cell{True{}, tx} Cell{True{}, ty}: lift_bool_scan(p, True{}, tx, ty, scan_bool_vec(p, tx, ty))
        case Cell{False{}, _} Cell{True{}, _}: BoolFirstDiff{ZeroIndex{}, {==}}
        case Cell{True{}, _} Cell{False{}, _}: BoolFirstDiff{ZeroIndex{}, {==}}

def vec_bool_ext_use(+n: Nat, +xs: Vec(Bool, n), +ys: Vec(Bool, n),
    same: @+i: At(n) -> {get(Bool, n, xs, i) == get(Bool, n, ys, i) : Bool},
    scan: BoolScan<n, xs, ys>) -> {xs == ys : Vec(Bool, n)}:
  match scan:
    case BoolAllSame{eq}: eq
    case BoolFirstDiff{idx, neq}:
      Logic.bool_absurd(
        Equal.trans(Bool, True{},
          Logic.bool_eq(get(Bool, n, xs, idx), get(Bool, n, ys, idx)), False{},
          Equal.sym(Bool,
            Logic.bool_eq(get(Bool, n, xs, idx), get(Bool, n, ys, idx)), True{},
            Logic.bool_eq_complete(get(Bool, n, xs, idx), get(Bool, n, ys, idx), same(idx))),
          neq),
        {xs == ys : Vec(Bool, n)})

# [proof->req~clafer-finite-checker~1]
def vec_bool_ext(+n: Nat, +xs: Vec(Bool, n), +ys: Vec(Bool, n),
    same: @+i: At(n) -> {get(Bool, n, xs, i) == get(Bool, n, ys, i) : Bool}) ->
    {xs == ys : Vec(Bool, n)}:
  vec_bool_ext_use(n, xs, ys, same, scan_bool_vec(n, xs, ys))

type NatScan<-n: Nat, -xs: Vec(Nat, n), -ys: Vec(Nat, n)> is Data:
  NatAllSame{+eq: {xs == ys : Vec(Nat, n)}}
  NatFirstDiff{+idx: At(n), +neq: {NatLib.nat_eq(get(Nat, n, xs, idx), get(Nat, n, ys, idx)) == False{} : Bool}}

def lift_nat_scan(+p: Nat, +hx: Nat, +hy: Nat, +tx: Vec(Nat, p), +ty: Vec(Nat, p),
    eh: {hx == hy : Nat}, res: NatScan<p, tx, ty>) -> NatScan<1n+p, Cell{hx, tx}, Cell{hy, ty}>:
  match res:
    case NatAllSame{eq}:
      NatAllSame{cell_congr(Nat, Vec(Nat, p), hx, hy, tx, ty, eh, eq)}
    case NatFirstDiff{j, neq}:
      NatFirstDiff{NextIndex{j}, neq}

def scan_nat_step(+p: Nat, +hx: Nat, +hy: Nat, +tx: Vec(Nat, p), +ty: Vec(Nat, p),
    +eqb: Bool, heqb: {NatLib.nat_eq(hx, hy) == eqb : Bool},
    rest: NatScan<p, tx, ty>) -> NatScan<1n+p, Cell{hx, tx}, Cell{hy, ty}>:
  match eqb:
    case True{}:
      lift_nat_scan(p, hx, hy, tx, ty, NatLib.nat_eq_sound(hx, hy, heqb), rest)
    case False{}:
      NatFirstDiff{ZeroIndex{}, heqb}

def scan_nat_vec(+n: Nat, +xs: Vec(Nat, n), +ys: Vec(Nat, n)) -> NatScan<n, xs, ys>:
  match n:
    case 0n:
      match xs ys:
        case VNil{} VNil{}: NatAllSame{{==}}
    case 1n+p:
      match xs ys:
        case Cell{hx, tx} Cell{hy, ty}:
          scan_nat_step(p, hx, hy, tx, ty, NatLib.nat_eq(hx, hy), {==}, scan_nat_vec(p, tx, ty))

def vec_nat_ext_use(+n: Nat, +xs: Vec(Nat, n), +ys: Vec(Nat, n),
    same: @+i: At(n) -> {get(Nat, n, xs, i) == get(Nat, n, ys, i) : Nat},
    scan: NatScan<n, xs, ys>) -> {xs == ys : Vec(Nat, n)}:
  match scan:
    case NatAllSame{eq}: eq
    case NatFirstDiff{idx, neq}:
      Logic.bool_absurd(
        Equal.trans(Bool, True{},
          NatLib.nat_eq(get(Nat, n, xs, idx), get(Nat, n, ys, idx)), False{},
          Equal.sym(Bool,
            NatLib.nat_eq(get(Nat, n, xs, idx), get(Nat, n, ys, idx)), True{},
            NatLib.nat_eq_complete(get(Nat, n, xs, idx), get(Nat, n, ys, idx), same(idx))),
          neq),
        {xs == ys : Vec(Nat, n)})

# [proof->req~clafer-finite-checker~1]
def vec_nat_ext(+n: Nat, +xs: Vec(Nat, n), +ys: Vec(Nat, n),
    same: @+i: At(n) -> {get(Nat, n, xs, i) == get(Nat, n, ys, i) : Nat}) ->
    {xs == ys : Vec(Nat, n)}:
  vec_nat_ext_use(n, xs, ys, same, scan_nat_vec(n, xs, ys))

type FinScan<-k: Nat, -n: Nat, -xs: Vec(At(k), n), -ys: Vec(At(k), n)> is Data:
  FinAllSame{+eq: {xs == ys : Vec(At(k), n)}}
  FinFirstDiff{+idx: At(n), +neq: {fin_eq(k, get(At(k), n, xs, idx), get(At(k), n, ys, idx)) == False{} : Bool}}

def lift_fin_scan(+k: Nat, +p: Nat, +hx: At(k), +hy: At(k), +tx: Vec(At(k), p), +ty: Vec(At(k), p),
    eh: {hx == hy : At(k)}, res: FinScan<k, p, tx, ty>) ->
    FinScan<k, 1n+p, Cell{hx, tx}, Cell{hy, ty}>:
  match res:
    case FinAllSame{eq}:
      FinAllSame{cell_congr(At(k), Vec(At(k), p), hx, hy, tx, ty, eh, eq)}
    case FinFirstDiff{j, neq}:
      FinFirstDiff{NextIndex{j}, neq}

def scan_fin_step(+k: Nat, +p: Nat, +hx: At(k), +hy: At(k), +tx: Vec(At(k), p), +ty: Vec(At(k), p),
    +eqb: Bool, heqb: {fin_eq(k, hx, hy) == eqb : Bool},
    rest: FinScan<k, p, tx, ty>) -> FinScan<k, 1n+p, Cell{hx, tx}, Cell{hy, ty}>:
  match eqb:
    case True{}:
      lift_fin_scan(k, p, hx, hy, tx, ty, fin_eq_sound(k, hx, hy, heqb), rest)
    case False{}:
      FinFirstDiff{ZeroIndex{}, heqb}

def scan_fin_vec(+k: Nat, +n: Nat, +xs: Vec(At(k), n), +ys: Vec(At(k), n)) -> FinScan<k, n, xs, ys>:
  match n:
    case 0n:
      match xs ys:
        case VNil{} VNil{}: FinAllSame{{==}}
    case 1n+p:
      match xs ys:
        case Cell{hx, tx} Cell{hy, ty}:
          scan_fin_step(k, p, hx, hy, tx, ty, fin_eq(k, hx, hy), {==}, scan_fin_vec(k, p, tx, ty))

def vec_fin_ext_use(+k: Nat, +n: Nat, +xs: Vec(At(k), n), +ys: Vec(At(k), n),
    same: @+i: At(n) -> {get(At(k), n, xs, i) == get(At(k), n, ys, i) : At(k)},
    scan: FinScan<k, n, xs, ys>) -> {xs == ys : Vec(At(k), n)}:
  match scan:
    case FinAllSame{eq}: eq
    case FinFirstDiff{idx, neq}:
      Logic.bool_absurd(
        Equal.trans(Bool, True{},
          fin_eq(k, get(At(k), n, xs, idx), get(At(k), n, ys, idx)), False{},
          Equal.sym(Bool,
            fin_eq(k, get(At(k), n, xs, idx), get(At(k), n, ys, idx)), True{},
            fin_eq_complete(k, get(At(k), n, xs, idx), get(At(k), n, ys, idx), same(idx))),
          neq),
        {xs == ys : Vec(At(k), n)})

# [proof->req~clafer-finite-checker~1]
def vec_fin_ext(+k: Nat, +n: Nat, +xs: Vec(At(k), n), +ys: Vec(At(k), n),
    same: @+i: At(n) -> {get(At(k), n, xs, i) == get(At(k), n, ys, i) : At(k)}) ->
    {xs == ys : Vec(At(k), n)}:
  vec_fin_ext_use(k, n, xs, ys, same, scan_fin_vec(k, n, xs, ys))
