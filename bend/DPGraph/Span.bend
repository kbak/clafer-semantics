import Base
import ../Common/Logic.bend as Logic
import ../Common/Nat.bend as NatLib
import ../Common/Fin.bend as FinLib

# Finite link-preserving spans, pullback composition (Q1), leg-swapping
# inversion, relation reduction, and head-isomorphism (SoSyM B.1–B.2).

# ---------------------------------------------------------------------------
# Basic Bool / Nat / Fin helpers reused across Span and Predicates
# ---------------------------------------------------------------------------

def bool_and_comm(+a: Bool, +b: Bool) -> {Bool.and(a, b) == Bool.and(b, a) : Bool}:
  match a b:
    case False{} False{}: {==}
    case False{} True{}: {==}
    case True{} False{}: {==}
    case True{} True{}: {==}

def bool_eq_of_iff(+a: Bool, +b: Bool,
    fwd: {a == True{} : Bool} -> {b == True{} : Bool},
    bwd: {b == True{} : Bool} -> {a == True{} : Bool}) -> {a == b : Bool}:
  match a b:
    case False{} False{}: {==}
    case True{} True{}: {==}
    case True{} False{}: Equal.sym(Bool, False{}, True{}, fwd({==}))
    case False{} True{}: bwd({==})

def or_split_use(+a: Bool, +b: Bool, -R: Type,
    h: {Bool.or(a, b) == True{} : Bool},
    fl: {a == True{} : Bool} -> R,
    fr: {b == True{} : Bool} -> R) -> R:
  match a:
    case False{}: fr(h)
    case True{}: fl({==})

def or_elim(-A: Data, -B: Data, -R: Type,
    x: Logic.OrData(A, B), fl: A -> R, fr: B -> R) -> R:
  match x:
    case Inl{a}: fl(a)
    case Inr{b}: fr(b)

def and_elim(-A: Data, -B: Data, -R: Type,
    p: Logic.And(A, B), f: A -> B -> R) -> R:
  match p:
    case (a, b): f(a)(b)

def nat_eq_comm(+a: Nat, +b: Nat) -> {NatLib.nat_eq(a, b) == NatLib.nat_eq(b, a) : Bool}:
  match a b:
    case 0n 0n: {==}
    case 0n 1n+_: {==}
    case 1n+_ 0n: {==}
    case 1n+ap 1n+bp: nat_eq_comm(ap, bp)

def fin_eq_symm(+n: Nat, +a: FinLib.At(n), +b: FinLib.At(n)) ->
    {FinLib.fin_eq(n, a, b) == FinLib.fin_eq(n, b, a) : Bool}:
  match n:
    case 0n: Empty.absurd({FinLib.fin_eq(0n, a, b) == FinLib.fin_eq(0n, b, a) : Bool}, a)
    case 1n+p:
      match a b:
        case FinLib.ZeroIndex{} FinLib.ZeroIndex{}: {==}
        case FinLib.ZeroIndex{} FinLib.NextIndex{_}: {==}
        case FinLib.NextIndex{_} FinLib.ZeroIndex{}: {==}
        case FinLib.NextIndex{ap} FinLib.NextIndex{bp}: fin_eq_symm(p, ap, bp)

def le_step_r(+a: Nat, +b: Nat, h: NatLib.Le(a, b)) -> NatLib.Le(a, 1n+b):
  match a b:
    case 0n _: {==}
    case 1n+ap 0n: Logic.false_eq_true_absurd(h, NatLib.Le(1n+ap, 1n))
    case 1n+ap 1n+bp: le_step_r(ap, bp, h)

def vec_mem_fin(+k: Nat, +m: Nat, +x: FinLib.At(k),
    +xs: FinLib.Vec(FinLib.At(k), m)) -> Bool:
  match m:
    case 0n: False{}
    case 1n+p:
      match xs:
        case FinLib.Cell{hd, tl}:
          Bool.or(FinLib.fin_eq(k, x, hd), vec_mem_fin(k, p, x, tl))

def vec_mem_map_next(+n: Nat, +m: Nat, +x: FinLib.At(n),
    +xs: FinLib.Vec(FinLib.At(n), m),
    h: {vec_mem_fin(n, m, x, xs) == True{} : Bool}) ->
    {vec_mem_fin(1n+n, m, FinLib.NextIndex{x}, FinLib.vec_map_next(n, m, xs)) == True{} : Bool}:
  match m:
    case 0n:
      Logic.false_eq_true_absurd(h,
        {vec_mem_fin(1n+n, 0n, FinLib.NextIndex{x}, FinLib.vec_map_next(n, 0n, xs)) == True{} : Bool})
    case 1n+p:
      match xs:
        case FinLib.Cell{hd, tl}:
          or_split_use(FinLib.fin_eq(n, x, hd), vec_mem_fin(n, p, x, tl),
            {vec_mem_fin(1n+n, 1n+p, FinLib.NextIndex{x}, FinLib.vec_map_next(n, 1n+p, FinLib.Cell{hd, tl})) == True{} : Bool},
            h,
            eh => Logic.or_left_true(FinLib.fin_eq(1n+n, FinLib.NextIndex{x}, FinLib.NextIndex{hd}),
                    vec_mem_fin(1n+n, p, FinLib.NextIndex{x}, FinLib.vec_map_next(n, p, tl)), eh),
            et => Logic.or_right_true(FinLib.fin_eq(1n+n, FinLib.NextIndex{x}, FinLib.NextIndex{hd}),
                    vec_mem_fin(1n+n, p, FinLib.NextIndex{x}, FinLib.vec_map_next(n, p, tl)),
                    vec_mem_map_next(n, p, x, tl, et)))

def vec_mem_indices(+n: Nat, +i: FinLib.At(n)) ->
    {vec_mem_fin(n, n, i, FinLib.indices(n)) == True{} : Bool}:
  match n:
    case 0n:
      Empty.absurd({vec_mem_fin(0n, 0n, i, FinLib.indices(0n)) == True{} : Bool}, i)
    case 1n+p:
      match i:
        case FinLib.ZeroIndex{}: {==}
        case FinLib.NextIndex{j}:
          Logic.or_right_true(False{},
            vec_mem_fin(1n+p, p, FinLib.NextIndex{j}, FinLib.vec_map_next(p, p, FinLib.indices(p))),
            vec_mem_map_next(p, p, j, FinLib.indices(p), vec_mem_indices(p, j)))

# ---------------------------------------------------------------------------
# Link and Span definitions (SoSyM B.1, Definitions 1–5)
# ---------------------------------------------------------------------------

# [impl->req~span-representation~1]
type Link<-na: Nat, -nb: Nat> is Data:
  Link{+src: FinLib.At(na), +tgt: FinLib.At(nb)}

# [impl->req~span-representation~1]
def Span(-na: Nat, -nb: Nat) -> Data:
  List<&2, Link<na, nb>>

def link_src(-na: Nat, -nb: Nat, l: Link<na, nb>) -> FinLib.At(na):
  match l:
    case Link{s, _}: s

def link_tgt(-na: Nat, -nb: Nat, l: Link<na, nb>) -> FinLib.At(nb):
  match l:
    case Link{_, t}: t

def link_swap(-na: Nat, -nb: Nat, l: Link<na, nb>) -> Link<nb, na>:
  match l:
    case Link{s, t}: Link{t, s}

def link_eq(+na: Nat, +nb: Nat, +l1: Link<na, nb>, +l2: Link<na, nb>) -> Bool:
  match l1 l2:
    case Link{s1, t1} Link{s2, t2}:
      Bool.and(FinLib.fin_eq(na, s1, s2), FinLib.fin_eq(nb, t1, t2))

def identity_go(+n: Nat, +m: Nat, +xs: FinLib.Vec(FinLib.At(n), m)) -> Span(n, n):
  match m:
    case 0n: Nil{}
    case 1n+p:
      match xs:
        case FinLib.Cell{hd, tl}: Link{hd, hd} <> identity_go(n, p, tl)

# [impl->req~span-composition~1]
def identity(+n: Nat) -> Span(n, n):
  identity_go(n, n, FinLib.indices(n))

def of_function_go(+na: Nat, +nb: Nat, +m: Nat,
    +srcs: FinLib.Vec(FinLib.At(na), m),
    +tgts: FinLib.Vec(FinLib.At(nb), m)) -> Span(na, nb):
  match m:
    case 0n: Nil{}
    case 1n+p:
      match srcs tgts:
        case FinLib.Cell{s, ts} FinLib.Cell{t, tt}:
          Link{s, t} <> of_function_go(na, nb, p, ts, tt)

# [impl->req~span-representation~1]
def of_function(+na: Nat, +nb: Nat, +f: FinLib.Vec(FinLib.At(nb), na)) -> Span(na, nb):
  of_function_go(na, nb, na, FinLib.indices(na), f)

# ---------------------------------------------------------------------------
# Inversion (SoSyM B.2.2)
# ---------------------------------------------------------------------------

# [impl->req~span-inversion~1]
def inverse(+na: Nat, +nb: Nat, +sp: Span(na, nb)) -> Span(nb, na):
  match sp:
    case Nil{}: Nil{}
    case l <> rest: link_swap(na, nb, l) <> inverse(na, nb, rest)

# [proof->req~span-inversion~1]
def inverse_inverse(+na: Nat, +nb: Nat, +sp: Span(na, nb)) ->
    {inverse(nb, na, inverse(na, nb, sp)) == sp : Span(na, nb)}:
  match sp:
    case Nil{}: {==}
    case Link{s, t} <> rest:
      Equal.cong(Span(na, nb), Span(na, nb), r => Link{s, t} <> r,
        inverse(nb, na, inverse(na, nb, rest)), rest, inverse_inverse(na, nb, rest))

# ---------------------------------------------------------------------------
# Pullback composition (SoSyM B.2.1, accepted Q1)
# ---------------------------------------------------------------------------

def comp_link_step(-na: Nat, -nc: Nat,
    +a: FinLib.At(na), +c: FinLib.At(nc),
    +matched: Bool, +rest: Span(na, nc)) -> Span(na, nc):
  match matched:
    case True{}: Link{a, c} <> rest
    case False{}: rest

def comp_with_link(+na: Nat, +nb: Nat, +nc: Nat,
    +a: FinLib.At(na), +b1: FinLib.At(nb), +s2: Span(nb, nc)) -> Span(na, nc):
  match s2:
    case Nil{}: Nil{}
    case Link{b2, c} <> rest:
      comp_link_step(na, nc, a, c, FinLib.fin_eq(nb, b1, b2),
        comp_with_link(na, nb, nc, a, b1, rest))

# [impl->req~span-composition~1]
def comp(+na: Nat, +nb: Nat, +nc: Nat,
    +s1: Span(na, nb), +s2: Span(nb, nc)) -> Span(na, nc):
  match s1:
    case Nil{}: Nil{}
    case Link{a, b1} <> rest:
      List.append(&2, Link<na, nc>,
        comp_with_link(na, nb, nc, a, b1, s2),
        comp(na, nb, nc, rest, s2))

# ---------------------------------------------------------------------------
# Existential relation reduction and Q1 relational composition theorem
# ---------------------------------------------------------------------------

# [impl->req~span-representation~1]
def red_bool(+na: Nat, +nb: Nat, +sp: Span(na, nb),
    +a: FinLib.At(na), +b: FinLib.At(nb)) -> Bool:
  match sp:
    case Nil{}: False{}
    case Link{s, t} <> rest:
      Bool.or(
        Bool.and(FinLib.fin_eq(na, s, a), FinLib.fin_eq(nb, t, b)),
        red_bool(na, nb, rest, a, b))

def red_rewrite_src(+na: Nat, +nb: Nat, +sp: Span(na, nb),
    +a1: FinLib.At(na), +a2: FinLib.At(na), +b: FinLib.At(nb),
    e: {a1 == a2 : FinLib.At(na)},
    h: {red_bool(na, nb, sp, a2, b) == True{} : Bool}) ->
    {red_bool(na, nb, sp, a1, b) == True{} : Bool}:
  %Equal.sym(FinLib.At(na), a1, a2, e) : {red_bool(na, nb, sp, _, b) == True{} : Bool}
  h

# [proof->req~span-inversion~1]
def red_inverse(+na: Nat, +nb: Nat, +sp: Span(na, nb),
    +b: FinLib.At(nb), +a: FinLib.At(na)) ->
    {red_bool(nb, na, inverse(na, nb, sp), b, a) == red_bool(na, nb, sp, a, b) : Bool}:
  match sp:
    case Nil{}: {==}
    case Link{s, t} <> rest:
      %bool_and_comm(FinLib.fin_eq(nb, t, b), FinLib.fin_eq(na, s, a)) :
        {Bool.or(Bool.and(FinLib.fin_eq(nb, t, b), FinLib.fin_eq(na, s, a)),
           red_bool(nb, na, inverse(na, nb, rest), b, a)) ==
         Bool.or(_, red_bool(na, nb, rest, a, b)) : Bool}
      %red_inverse(na, nb, rest, b, a) :
        {Bool.or(Bool.and(FinLib.fin_eq(nb, t, b), FinLib.fin_eq(na, s, a)),
           red_bool(nb, na, inverse(na, nb, rest), b, a)) ==
         Bool.or(Bool.and(FinLib.fin_eq(nb, t, b), FinLib.fin_eq(na, s, a)), _) : Bool}
      {==}

def relation_comp_over(+na: Nat, +nb: Nat, +nc: Nat,
    +s1: Span(na, nb), +s2: Span(nb, nc),
    +a: FinLib.At(na), +c: FinLib.At(nc),
    +m: Nat, +bs: FinLib.Vec(FinLib.At(nb), m)) -> Bool:
  match m:
    case 0n: False{}
    case 1n+p:
      match bs:
        case FinLib.Cell{b, rest}:
          Bool.or(
            Bool.and(red_bool(na, nb, s1, a, b), red_bool(nb, nc, s2, b, c)),
            relation_comp_over(na, nb, nc, s1, s2, a, c, p, rest))

# [impl->req~span-relation-composition~1]
def relation_comp_bool(+na: Nat, +nb: Nat, +nc: Nat,
    +s1: Span(na, nb), +s2: Span(nb, nc),
    +a: FinLib.At(na), +c: FinLib.At(nc)) -> Bool:
  relation_comp_over(na, nb, nc, s1, s2, a, c, nb, FinLib.indices(nb))

def red_append_split(+na: Nat, +nb: Nat, +xs: Span(na, nb), +ys: Span(na, nb),
    +a: FinLib.At(na), +b: FinLib.At(nb),
    h: {red_bool(na, nb, List.append(&2, Link<na, nb>, xs, ys), a, b) == True{} : Bool}) ->
    Logic.OrData({red_bool(na, nb, xs, a, b) == True{} : Bool},
                 {red_bool(na, nb, ys, a, b) == True{} : Bool}):
  match xs:
    case Nil{}: Inr{h}
    case Link{s, t} <> rest:
      or_split_use(
        Bool.and(FinLib.fin_eq(na, s, a), FinLib.fin_eq(nb, t, b)),
        red_bool(na, nb, List.append(&2, Link<na, nb>, rest, ys), a, b),
        Logic.OrData({red_bool(na, nb, Link{s, t} <> rest, a, b) == True{} : Bool},
                     {red_bool(na, nb, ys, a, b) == True{} : Bool}),
        h,
        eh => Inl{Logic.or_left_true(
                Bool.and(FinLib.fin_eq(na, s, a), FinLib.fin_eq(nb, t, b)),
                red_bool(na, nb, rest, a, b), eh)},
        et => or_elim(
                {red_bool(na, nb, rest, a, b) == True{} : Bool},
                {red_bool(na, nb, ys, a, b) == True{} : Bool},
                Logic.OrData({red_bool(na, nb, Link{s, t} <> rest, a, b) == True{} : Bool},
                             {red_bool(na, nb, ys, a, b) == True{} : Bool}),
                red_append_split(na, nb, rest, ys, a, b, et),
                el => Inl{Logic.or_right_true(
                        Bool.and(FinLib.fin_eq(na, s, a), FinLib.fin_eq(nb, t, b)),
                        red_bool(na, nb, rest, a, b), el)},
                er => Inr{er}))

def red_append_left(+na: Nat, +nb: Nat, +xs: Span(na, nb), +ys: Span(na, nb),
    +a: FinLib.At(na), +b: FinLib.At(nb),
    h: {red_bool(na, nb, xs, a, b) == True{} : Bool}) ->
    {red_bool(na, nb, List.append(&2, Link<na, nb>, xs, ys), a, b) == True{} : Bool}:
  match xs:
    case Nil{}:
      Logic.false_eq_true_absurd(h,
        {red_bool(na, nb, List.append(&2, Link<na, nb>, Nil{}, ys), a, b) == True{} : Bool})
    case Link{s, t} <> rest:
      or_split_use(
        Bool.and(FinLib.fin_eq(na, s, a), FinLib.fin_eq(nb, t, b)),
        red_bool(na, nb, rest, a, b),
        {red_bool(na, nb, List.append(&2, Link<na, nb>, Link{s, t} <> rest, ys), a, b) == True{} : Bool},
        h,
        eh => Logic.or_left_true(
                Bool.and(FinLib.fin_eq(na, s, a), FinLib.fin_eq(nb, t, b)),
                red_bool(na, nb, List.append(&2, Link<na, nb>, rest, ys), a, b), eh),
        et => Logic.or_right_true(
                Bool.and(FinLib.fin_eq(na, s, a), FinLib.fin_eq(nb, t, b)),
                red_bool(na, nb, List.append(&2, Link<na, nb>, rest, ys), a, b),
                red_append_left(na, nb, rest, ys, a, b, et)))

def red_append_right(+na: Nat, +nb: Nat, +xs: Span(na, nb), +ys: Span(na, nb),
    +a: FinLib.At(na), +b: FinLib.At(nb),
    h: {red_bool(na, nb, ys, a, b) == True{} : Bool}) ->
    {red_bool(na, nb, List.append(&2, Link<na, nb>, xs, ys), a, b) == True{} : Bool}:
  match xs:
    case Nil{}: h
    case Link{s, t} <> rest:
      Logic.or_right_true(
        Bool.and(FinLib.fin_eq(na, s, a), FinLib.fin_eq(nb, t, b)),
        red_bool(na, nb, List.append(&2, Link<na, nb>, rest, ys), a, b),
        red_append_right(na, nb, rest, ys, a, b, h))

def red_comp_with_link_step(+na: Nat, +nb: Nat, +nc: Nat,
    +a0: FinLib.At(na), +b0: FinLib.At(nb),
    +b2: FinLib.At(nb), +c2: FinLib.At(nc), +rest: Span(nb, nc),
    +a: FinLib.At(na), +c: FinLib.At(nc),
    +matched: Bool, hm: {FinLib.fin_eq(nb, b0, b2) == matched : Bool},
    h: {red_bool(na, nc, comp_link_step(na, nc, a0, c2, matched, comp_with_link(na, nb, nc, a0, b0, rest)), a, c) == True{} : Bool},
    ih: {red_bool(na, nc, comp_with_link(na, nb, nc, a0, b0, rest), a, c) == True{} : Bool} ->
        Logic.And({FinLib.fin_eq(na, a0, a) == True{} : Bool}, {red_bool(nb, nc, rest, b0, c) == True{} : Bool})) ->
    Logic.And({FinLib.fin_eq(na, a0, a) == True{} : Bool},
              {red_bool(nb, nc, Link{b2, c2} <> rest, b0, c) == True{} : Bool}):
  match matched:
    case False{}:
      and_elim({FinLib.fin_eq(na, a0, a) == True{} : Bool}, {red_bool(nb, nc, rest, b0, c) == True{} : Bool},
        Logic.And({FinLib.fin_eq(na, a0, a) == True{} : Bool},
                  {red_bool(nb, nc, Link{b2, c2} <> rest, b0, c) == True{} : Bool}),
        ih(h),
        ea => er =>
          (ea, Logic.or_right_true(
                 Bool.and(FinLib.fin_eq(nb, b2, b0), FinLib.fin_eq(nc, c2, c)),
                 red_bool(nb, nc, rest, b0, c), er)))
    case True{}:
      or_split_use(
        Bool.and(FinLib.fin_eq(na, a0, a), FinLib.fin_eq(nc, c2, c)),
        red_bool(na, nc, comp_with_link(na, nb, nc, a0, b0, rest), a, c),
        Logic.And({FinLib.fin_eq(na, a0, a) == True{} : Bool},
                  {red_bool(nb, nc, Link{b2, c2} <> rest, b0, c) == True{} : Bool}),
        h,
        eh =>
          +eh: {Bool.and(FinLib.fin_eq(na, a0, a), FinLib.fin_eq(nc, c2, c)) == True{} : Bool} = eh
          (Logic.and_left(FinLib.fin_eq(na, a0, a), FinLib.fin_eq(nc, c2, c), eh),
           Logic.or_left_true(
             Bool.and(FinLib.fin_eq(nb, b2, b0), FinLib.fin_eq(nc, c2, c)),
             red_bool(nb, nc, rest, b0, c),
             Logic.and_join(FinLib.fin_eq(nb, b2, b0), FinLib.fin_eq(nc, c2, c),
               Equal.trans(Bool, FinLib.fin_eq(nb, b2, b0), FinLib.fin_eq(nb, b0, b2), True{},
                 fin_eq_symm(nb, b2, b0), hm),
               Logic.and_right(FinLib.fin_eq(na, a0, a), FinLib.fin_eq(nc, c2, c), eh)))),
        et =>
          and_elim({FinLib.fin_eq(na, a0, a) == True{} : Bool}, {red_bool(nb, nc, rest, b0, c) == True{} : Bool},
            Logic.And({FinLib.fin_eq(na, a0, a) == True{} : Bool},
                      {red_bool(nb, nc, Link{b2, c2} <> rest, b0, c) == True{} : Bool}),
            ih(et),
            ea => er =>
              (ea, Logic.or_right_true(
                     Bool.and(FinLib.fin_eq(nb, b2, b0), FinLib.fin_eq(nc, c2, c)),
                     red_bool(nb, nc, rest, b0, c), er))))

def red_comp_with_link(+na: Nat, +nb: Nat, +nc: Nat,
    +a0: FinLib.At(na), +b0: FinLib.At(nb), +s2: Span(nb, nc),
    +a: FinLib.At(na), +c: FinLib.At(nc),
    h: {red_bool(na, nc, comp_with_link(na, nb, nc, a0, b0, s2), a, c) == True{} : Bool}) ->
    Logic.And({FinLib.fin_eq(na, a0, a) == True{} : Bool},
              {red_bool(nb, nc, s2, b0, c) == True{} : Bool}):
  match s2:
    case Nil{}:
      Logic.false_eq_true_absurd(h,
        Logic.And({FinLib.fin_eq(na, a0, a) == True{} : Bool},
                  {red_bool(nb, nc, Nil{}, b0, c) == True{} : Bool}))
    case Link{b2, c2} <> rest:
      red_comp_with_link_step(na, nb, nc, a0, b0, b2, c2, rest, a, c,
        FinLib.fin_eq(nb, b0, b2), {==}, h,
        hr => red_comp_with_link(na, nb, nc, a0, b0, rest, a, c, hr))

type MidWitness<-na: Nat, -nb: Nat, -nc: Nat,
    -s1: Span(na, nb), -s2: Span(nb, nc), -a: FinLib.At(na), -c: FinLib.At(nc)> is Data:
  MidWitness{
    +mid: FinLib.At(nb),
    +h1: {red_bool(na, nb, s1, a, mid) == True{} : Bool},
    +h2: {red_bool(nb, nc, s2, mid, c) == True{} : Bool}
  }

def mid_elim(-na: Nat, -nb: Nat, -nc: Nat,
    -s1: Span(na, nb), -s2: Span(nb, nc), -a: FinLib.At(na), -c: FinLib.At(nc),
    -R: Type, w: MidWitness<na, nb, nc, s1, s2, a, c>,
    f: @+b: FinLib.At(nb) -> {red_bool(na, nb, s1, a, b) == True{} : Bool} ->
       {red_bool(nb, nc, s2, b, c) == True{} : Bool} -> R) -> R:
  match w:
    case MidWitness{b, h1, h2}: f(b)(h1)(h2)

def red_comp_exists(+na: Nat, +nb: Nat, +nc: Nat,
    +s1: Span(na, nb), +s2: Span(nb, nc),
    +a: FinLib.At(na), +c: FinLib.At(nc),
    h: {red_bool(na, nc, comp(na, nb, nc, s1, s2), a, c) == True{} : Bool}) ->
    MidWitness<na, nb, nc, s1, s2, a, c>:
  match s1:
    case Nil{}:
      Logic.false_eq_true_absurd(h, MidWitness<na, nb, nc, Nil{}, s2, a, c>)
    case Link{a0, b0} <> rest:
      or_elim(
        {red_bool(na, nc, comp_with_link(na, nb, nc, a0, b0, s2), a, c) == True{} : Bool},
        {red_bool(na, nc, comp(na, nb, nc, rest, s2), a, c) == True{} : Bool},
        MidWitness<na, nb, nc, Link{a0, b0} <> rest, s2, a, c>,
        red_append_split(na, nc,
          comp_with_link(na, nb, nc, a0, b0, s2), comp(na, nb, nc, rest, s2), a, c, h),
        hl =>
          and_elim({FinLib.fin_eq(na, a0, a) == True{} : Bool},
            {red_bool(nb, nc, s2, b0, c) == True{} : Bool},
            MidWitness<na, nb, nc, Link{a0, b0} <> rest, s2, a, c>,
            red_comp_with_link(na, nb, nc, a0, b0, s2, a, c, hl),
            ea => hs2 =>
              MidWitness{b0,
                Logic.or_left_true(
                  Bool.and(FinLib.fin_eq(na, a0, a), FinLib.fin_eq(nb, b0, b0)),
                  red_bool(na, nb, rest, a, b0),
                  Logic.and_join(FinLib.fin_eq(na, a0, a), FinLib.fin_eq(nb, b0, b0),
                    ea, FinLib.fin_eq_refl(nb, b0))),
                hs2}),
        hr =>
          mid_elim(na, nb, nc, rest, s2, a, c,
            MidWitness<na, nb, nc, Link{a0, b0} <> rest, s2, a, c>,
            red_comp_exists(na, nb, nc, rest, s2, a, c, hr),
            +b => hs1 => hs2 =>
              MidWitness{b,
                Logic.or_right_true(
                  Bool.and(FinLib.fin_eq(na, a0, a), FinLib.fin_eq(nb, b0, b)),
                  red_bool(na, nb, rest, a, b), hs1),
                hs2}))

def exists_to_relation_comp_head(+na: Nat, +nb: Nat, +nc: Nat,
    +s1: Span(na, nb), +s2: Span(nb, nc),
    +a: FinLib.At(na), +c: FinLib.At(nc),
    +p: Nat, +hd: FinLib.At(nb), +tl: FinLib.Vec(FinLib.At(nb), p),
    +b: FinLib.At(nb), e: {b == hd : FinLib.At(nb)},
    h1: {red_bool(na, nb, s1, a, b) == True{} : Bool},
    h2: {red_bool(nb, nc, s2, b, c) == True{} : Bool}) ->
    {relation_comp_over(na, nb, nc, s1, s2, a, c, 1n+p, FinLib.Cell{hd, tl}) == True{} : Bool}:
  %e : {Bool.or(Bool.and(red_bool(na, nb, s1, a, _), red_bool(nb, nc, s2, _, c)),
          relation_comp_over(na, nb, nc, s1, s2, a, c, p, tl)) == True{} : Bool}
  Logic.or_left_true(
    Bool.and(red_bool(na, nb, s1, a, b), red_bool(nb, nc, s2, b, c)),
    relation_comp_over(na, nb, nc, s1, s2, a, c, p, tl),
    Logic.and_join(red_bool(na, nb, s1, a, b), red_bool(nb, nc, s2, b, c), h1, h2))

def exists_to_relation_comp_over(+na: Nat, +nb: Nat, +nc: Nat,
    +s1: Span(na, nb), +s2: Span(nb, nc),
    +a: FinLib.At(na), +c: FinLib.At(nc),
    +m: Nat, +bs: FinLib.Vec(FinLib.At(nb), m),
    +b: FinLib.At(nb),
    hb: {vec_mem_fin(nb, m, b, bs) == True{} : Bool},
    +h1: {red_bool(na, nb, s1, a, b) == True{} : Bool},
    +h2: {red_bool(nb, nc, s2, b, c) == True{} : Bool}) ->
    {relation_comp_over(na, nb, nc, s1, s2, a, c, m, bs) == True{} : Bool}:
  match m:
    case 0n:
      Logic.false_eq_true_absurd(hb,
        {relation_comp_over(na, nb, nc, s1, s2, a, c, 0n, bs) == True{} : Bool})
    case 1n+p:
      match bs:
        case FinLib.Cell{hd, tl}:
          or_split_use(FinLib.fin_eq(nb, b, hd), vec_mem_fin(nb, p, b, tl),
            {relation_comp_over(na, nb, nc, s1, s2, a, c, 1n+p, FinLib.Cell{hd, tl}) == True{} : Bool},
            hb,
            eq_b => exists_to_relation_comp_head(na, nb, nc, s1, s2, a, c, p, hd, tl, b,
                      FinLib.fin_eq_sound(nb, b, hd, eq_b), h1, h2),
            in_tl => Logic.or_right_true(
                       Bool.and(red_bool(na, nb, s1, a, hd), red_bool(nb, nc, s2, hd, c)),
                       relation_comp_over(na, nb, nc, s1, s2, a, c, p, tl),
                       exists_to_relation_comp_over(na, nb, nc, s1, s2, a, c, p, tl, b, in_tl, h1, h2)))

def relation_comp_over_exists(+na: Nat, +nb: Nat, +nc: Nat,
    +s1: Span(na, nb), +s2: Span(nb, nc),
    +a: FinLib.At(na), +c: FinLib.At(nc),
    +m: Nat, +bs: FinLib.Vec(FinLib.At(nb), m),
    h: {relation_comp_over(na, nb, nc, s1, s2, a, c, m, bs) == True{} : Bool}) ->
    MidWitness<na, nb, nc, s1, s2, a, c>:
  match m:
    case 0n:
      Logic.false_eq_true_absurd(h, MidWitness<na, nb, nc, s1, s2, a, c>)
    case 1n+p:
      match bs:
        case FinLib.Cell{hd, tl}:
          or_split_use(
            Bool.and(red_bool(na, nb, s1, a, hd), red_bool(nb, nc, s2, hd, c)),
            relation_comp_over(na, nb, nc, s1, s2, a, c, p, tl),
            MidWitness<na, nb, nc, s1, s2, a, c>,
            h,
            eh =>
              +eh: {Bool.and(red_bool(na, nb, s1, a, hd), red_bool(nb, nc, s2, hd, c)) == True{} : Bool} = eh
              MidWitness{hd,
                Logic.and_left(red_bool(na, nb, s1, a, hd), red_bool(nb, nc, s2, hd, c), eh),
                Logic.and_right(red_bool(na, nb, s1, a, hd), red_bool(nb, nc, s2, hd, c), eh)},
            et => relation_comp_over_exists(na, nb, nc, s1, s2, a, c, p, tl, et))

def red_to_comp_with_link_step(+na: Nat, +nb: Nat, +nc: Nat,
    +a0: FinLib.At(na), +b0: FinLib.At(nb),
    +b2: FinLib.At(nb), +c2: FinLib.At(nc), +rest: Span(nb, nc),
    +a: FinLib.At(na), +c: FinLib.At(nc),
    +matched: Bool, +hm: {FinLib.fin_eq(nb, b0, b2) == matched : Bool},
    +ea: {FinLib.fin_eq(na, a0, a) == True{} : Bool},
    h2: {red_bool(nb, nc, Link{b2, c2} <> rest, b0, c) == True{} : Bool},
    ih: {red_bool(nb, nc, rest, b0, c) == True{} : Bool} ->
        {red_bool(na, nc, comp_with_link(na, nb, nc, a0, b0, rest), a, c) == True{} : Bool}) ->
    {red_bool(na, nc, comp_link_step(na, nc, a0, c2, matched, comp_with_link(na, nb, nc, a0, b0, rest)), a, c) == True{} : Bool}:
  match matched:
    case True{}:
      or_split_use(
        Bool.and(FinLib.fin_eq(nb, b2, b0), FinLib.fin_eq(nc, c2, c)),
        red_bool(nb, nc, rest, b0, c),
        {red_bool(na, nc, Link{a0, c2} <> comp_with_link(na, nb, nc, a0, b0, rest), a, c) == True{} : Bool},
        h2,
        eh => Logic.or_left_true(
                Bool.and(FinLib.fin_eq(na, a0, a), FinLib.fin_eq(nc, c2, c)),
                red_bool(na, nc, comp_with_link(na, nb, nc, a0, b0, rest), a, c),
                Logic.and_join(FinLib.fin_eq(na, a0, a), FinLib.fin_eq(nc, c2, c),
                  ea, Logic.and_right(FinLib.fin_eq(nb, b2, b0), FinLib.fin_eq(nc, c2, c), eh))),
        et => Logic.or_right_true(
                Bool.and(FinLib.fin_eq(na, a0, a), FinLib.fin_eq(nc, c2, c)),
                red_bool(na, nc, comp_with_link(na, nb, nc, a0, b0, rest), a, c),
                ih(et)))
    case False{}:
      or_split_use(
        Bool.and(FinLib.fin_eq(nb, b2, b0), FinLib.fin_eq(nc, c2, c)),
        red_bool(nb, nc, rest, b0, c),
        {red_bool(na, nc, comp_with_link(na, nb, nc, a0, b0, rest), a, c) == True{} : Bool},
        h2,
        eh =>
          Logic.bool_absurd(
            Equal.trans(Bool, True{}, FinLib.fin_eq(nb, b0, b2), False{},
              Equal.sym(Bool, FinLib.fin_eq(nb, b0, b2), True{},
                Equal.trans(Bool, FinLib.fin_eq(nb, b0, b2), FinLib.fin_eq(nb, b2, b0), True{},
                  fin_eq_symm(nb, b0, b2),
                  Logic.and_left(FinLib.fin_eq(nb, b2, b0), FinLib.fin_eq(nc, c2, c), eh))), hm),
            {red_bool(na, nc, comp_with_link(na, nb, nc, a0, b0, rest), a, c) == True{} : Bool}),
        et => ih(et))

def red_to_comp_with_link(+na: Nat, +nb: Nat, +nc: Nat,
    +a0: FinLib.At(na), +b0: FinLib.At(nb), +s2: Span(nb, nc),
    +a: FinLib.At(na), +c: FinLib.At(nc),
    +ea: {FinLib.fin_eq(na, a0, a) == True{} : Bool},
    h2: {red_bool(nb, nc, s2, b0, c) == True{} : Bool}) ->
    {red_bool(na, nc, comp_with_link(na, nb, nc, a0, b0, s2), a, c) == True{} : Bool}:
  match s2:
    case Nil{}:
      Logic.false_eq_true_absurd(h2, {red_bool(na, nc, Nil{}, a, c) == True{} : Bool})
    case Link{b2, c2} <> rest:
      red_to_comp_with_link_step(na, nb, nc, a0, b0, b2, c2, rest, a, c,
        FinLib.fin_eq(nb, b0, b2), {==}, ea, h2,
        hr => red_to_comp_with_link(na, nb, nc, a0, b0, rest, a, c, ea, hr))

def exists_to_red_comp(+na: Nat, +nb: Nat, +nc: Nat,
    +s1: Span(na, nb), +s2: Span(nb, nc),
    +a: FinLib.At(na), +b: FinLib.At(nb), +c: FinLib.At(nc),
    h1: {red_bool(na, nb, s1, a, b) == True{} : Bool},
    +h2: {red_bool(nb, nc, s2, b, c) == True{} : Bool}) ->
    {red_bool(na, nc, comp(na, nb, nc, s1, s2), a, c) == True{} : Bool}:
  match s1:
    case Nil{}:
      Logic.false_eq_true_absurd(h1,
        {red_bool(na, nc, comp(na, nb, nc, Nil{}, s2), a, c) == True{} : Bool})
    case Link{a0, b0} <> rest:
      or_split_use(
        Bool.and(FinLib.fin_eq(na, a0, a), FinLib.fin_eq(nb, b0, b)),
        red_bool(na, nb, rest, a, b),
        {red_bool(na, nc, comp(na, nb, nc, Link{a0, b0} <> rest, s2), a, c) == True{} : Bool},
        h1,
        eh =>
          +eh: {Bool.and(FinLib.fin_eq(na, a0, a), FinLib.fin_eq(nb, b0, b)) == True{} : Bool} = eh
          red_append_left(na, nc,
            comp_with_link(na, nb, nc, a0, b0, s2), comp(na, nb, nc, rest, s2), a, c,
            red_to_comp_with_link(na, nb, nc, a0, b0, s2, a, c,
              Logic.and_left(FinLib.fin_eq(na, a0, a), FinLib.fin_eq(nb, b0, b), eh),
              red_rewrite_src(nb, nc, s2, b0, b, c,
                FinLib.fin_eq_sound(nb, b0, b,
                  Logic.and_right(FinLib.fin_eq(na, a0, a), FinLib.fin_eq(nb, b0, b), eh)), h2))),
        et =>
          red_append_right(na, nc,
            comp_with_link(na, nb, nc, a0, b0, s2), comp(na, nb, nc, rest, s2), a, c,
            exists_to_red_comp(na, nb, nc, rest, s2, a, b, c, et, h2)))

def red_comp_fwd(+na: Nat, +nb: Nat, +nc: Nat,
    +s1: Span(na, nb), +s2: Span(nb, nc),
    +a: FinLib.At(na), +c: FinLib.At(nc),
    h: {red_bool(na, nc, comp(na, nb, nc, s1, s2), a, c) == True{} : Bool}) ->
    {relation_comp_bool(na, nb, nc, s1, s2, a, c) == True{} : Bool}:
  mid_elim(na, nb, nc, s1, s2, a, c,
    {relation_comp_bool(na, nb, nc, s1, s2, a, c) == True{} : Bool},
    red_comp_exists(na, nb, nc, s1, s2, a, c, h),
    +b => h1 => h2 =>
      exists_to_relation_comp_over(na, nb, nc, s1, s2, a, c, nb, FinLib.indices(nb),
        b, vec_mem_indices(nb, b), h1, h2))

def red_comp_bwd(+na: Nat, +nb: Nat, +nc: Nat,
    +s1: Span(na, nb), +s2: Span(nb, nc),
    +a: FinLib.At(na), +c: FinLib.At(nc),
    h: {relation_comp_bool(na, nb, nc, s1, s2, a, c) == True{} : Bool}) ->
    {red_bool(na, nc, comp(na, nb, nc, s1, s2), a, c) == True{} : Bool}:
  mid_elim(na, nb, nc, s1, s2, a, c,
    {red_bool(na, nc, comp(na, nb, nc, s1, s2), a, c) == True{} : Bool},
    relation_comp_over_exists(na, nb, nc, s1, s2, a, c, nb, FinLib.indices(nb), h),
    +b => h1 => h2 => exists_to_red_comp(na, nb, nc, s1, s2, a, b, c, h1, h2))

# [proof->req~span-relation-composition~1]
# [proof->req~span-composition~1]
def red_comp(+na: Nat, +nb: Nat, +nc: Nat,
    +s1: Span(na, nb), +s2: Span(nb, nc),
    +a: FinLib.At(na), +c: FinLib.At(nc)) ->
    {red_bool(na, nc, comp(na, nb, nc, s1, s2), a, c) ==
     relation_comp_bool(na, nb, nc, s1, s2, a, c) : Bool}:
  bool_eq_of_iff(
    red_bool(na, nc, comp(na, nb, nc, s1, s2), a, c),
    relation_comp_bool(na, nb, nc, s1, s2, a, c),
    h => red_comp_fwd(na, nb, nc, s1, s2, a, c, h),
    h => red_comp_bwd(na, nb, nc, s1, s2, a, c, h))

# ---------------------------------------------------------------------------
# Link counts, head-isomorphism, set-valuedness, and single-valuedness
# ---------------------------------------------------------------------------

def count_step(hit: Bool, rest: Nat) -> Nat:
  match hit:
    case True{}: 1n+rest
    case False{}: rest

# [impl->req~span-representation~1]
def pair_count(+na: Nat, +nb: Nat, +sp: Span(na, nb),
    +a: FinLib.At(na), +b: FinLib.At(nb)) -> Nat:
  match sp:
    case Nil{}: 0n
    case Link{s, t} <> rest:
      count_step(Bool.and(FinLib.fin_eq(na, s, a), FinLib.fin_eq(nb, t, b)),
        pair_count(na, nb, rest, a, b))

# [impl->req~span-representation~1]
def out_count(+na: Nat, +nb: Nat, +sp: Span(na, nb), +a: FinLib.At(na)) -> Nat:
  match sp:
    case Nil{}: 0n
    case Link{s, _} <> rest:
      count_step(FinLib.fin_eq(na, s, a), out_count(na, nb, rest, a))

# [impl->req~span-representation~1]
def in_count(+na: Nat, +nb: Nat, +sp: Span(na, nb), +b: FinLib.At(nb)) -> Nat:
  match sp:
    case Nil{}: 0n
    case Link{_, t} <> rest:
      count_step(FinLib.fin_eq(nb, t, b), in_count(na, nb, rest, b))

# [proof->req~span-representation~1]
def pair_count_inverse(+na: Nat, +nb: Nat, +sp: Span(na, nb),
    +b: FinLib.At(nb), +a: FinLib.At(na)) ->
    {pair_count(nb, na, inverse(na, nb, sp), b, a) == pair_count(na, nb, sp, a, b) : Nat}:
  match sp:
    case Nil{}: {==}
    case Link{s, t} <> rest:
      %bool_and_comm(FinLib.fin_eq(nb, t, b), FinLib.fin_eq(na, s, a)) :
        {count_step(Bool.and(FinLib.fin_eq(nb, t, b), FinLib.fin_eq(na, s, a)),
           pair_count(nb, na, inverse(na, nb, rest), b, a)) ==
         count_step(_, pair_count(na, nb, rest, a, b)) : Nat}
      %pair_count_inverse(na, nb, rest, b, a) :
        {count_step(Bool.and(FinLib.fin_eq(nb, t, b), FinLib.fin_eq(na, s, a)),
           pair_count(nb, na, inverse(na, nb, rest), b, a)) ==
         count_step(Bool.and(FinLib.fin_eq(nb, t, b), FinLib.fin_eq(na, s, a)), _) : Nat}
      {==}

# [proof->req~span-inversion~1]
def in_count_eq_out_count_inverse(+na: Nat, +nb: Nat, +sp: Span(na, nb), +b: FinLib.At(nb)) ->
    {in_count(na, nb, sp, b) == out_count(nb, na, inverse(na, nb, sp), b) : Nat}:
  match sp:
    case Nil{}: {==}
    case Link{_, t} <> rest:
      %in_count_eq_out_count_inverse(na, nb, rest, b) :
        {count_step(FinLib.fin_eq(nb, t, b), in_count(na, nb, rest, b)) ==
         count_step(FinLib.fin_eq(nb, t, b), _) : Nat}
      {==}

def count_step_and_le(+p: Bool, +q: Bool, +m: Nat, +n: Nat, h: NatLib.Le(m, n)) ->
    NatLib.Le(count_step(Bool.and(p, q), m), count_step(p, n)):
  match p q:
    case False{} _: h
    case True{} False{}: le_step_r(m, n, h)
    case True{} True{}: h

def pair_count_le_out_count(+na: Nat, +nb: Nat, +sp: Span(na, nb),
    +a: FinLib.At(na), +b: FinLib.At(nb)) ->
    NatLib.Le(pair_count(na, nb, sp, a, b), out_count(na, nb, sp, a)):
  match sp:
    case Nil{}: {==}
    case Link{s, t} <> rest:
      count_step_and_le(FinLib.fin_eq(na, s, a), FinLib.fin_eq(nb, t, b),
        pair_count(na, nb, rest, a, b), out_count(na, nb, rest, a),
        pair_count_le_out_count(na, nb, rest, a, b))

def same_pair_counts_row(+na: Nat, +nb: Nat, +s1: Span(na, nb), +s2: Span(na, nb),
    +a: FinLib.At(na), +mb: Nat, +bs: FinLib.Vec(FinLib.At(nb), mb)) -> Bool:
  match mb:
    case 0n: True{}
    case 1n+p:
      match bs:
        case FinLib.Cell{b, rest}:
          Bool.and(
            NatLib.nat_eq(pair_count(na, nb, s1, a, b), pair_count(na, nb, s2, a, b)),
            same_pair_counts_row(na, nb, s1, s2, a, p, rest))

def same_pair_counts_over(+na: Nat, +nb: Nat, +s1: Span(na, nb), +s2: Span(na, nb),
    +ma: Nat, +as: FinLib.Vec(FinLib.At(na), ma)) -> Bool:
  match ma:
    case 0n: True{}
    case 1n+p:
      match as:
        case FinLib.Cell{a, rest}:
          Bool.and(
            same_pair_counts_row(na, nb, s1, s2, a, nb, FinLib.indices(nb)),
            same_pair_counts_over(na, nb, s1, s2, p, rest))

# Exact decidable finite span head-isomorphism (equal multiplicity per endpoint pair).
# [impl->req~span-representation~1]
def same_pair_counts_bool(+na: Nat, +nb: Nat, +s1: Span(na, nb), +s2: Span(na, nb)) -> Bool:
  same_pair_counts_over(na, nb, s1, s2, na, FinLib.indices(na))

def rw_pair_counts_b(+na: Nat, +nb: Nat, +s1: Span(na, nb), +s2: Span(na, nb),
    +a: FinLib.At(na), +b1: FinLib.At(nb), +b2: FinLib.At(nb),
    e: {b1 == b2 : FinLib.At(nb)},
    h: {NatLib.nat_eq(pair_count(na, nb, s1, a, b2), pair_count(na, nb, s2, a, b2)) == True{} : Bool}) ->
    {NatLib.nat_eq(pair_count(na, nb, s1, a, b1), pair_count(na, nb, s2, a, b1)) == True{} : Bool}:
  %Equal.sym(FinLib.At(nb), b1, b2, e) :
    {NatLib.nat_eq(pair_count(na, nb, s1, a, _), pair_count(na, nb, s2, a, _)) == True{} : Bool}
  h

def rw_pair_counts_a(+na: Nat, +nb: Nat, +s1: Span(na, nb), +s2: Span(na, nb),
    +a1: FinLib.At(na), +a2: FinLib.At(na), +b: FinLib.At(nb),
    e: {a1 == a2 : FinLib.At(na)},
    h: {NatLib.nat_eq(pair_count(na, nb, s1, a2, b), pair_count(na, nb, s2, a2, b)) == True{} : Bool}) ->
    {NatLib.nat_eq(pair_count(na, nb, s1, a1, b), pair_count(na, nb, s2, a1, b)) == True{} : Bool}:
  %Equal.sym(FinLib.At(na), a1, a2, e) :
    {NatLib.nat_eq(pair_count(na, nb, s1, _, b), pair_count(na, nb, s2, _, b)) == True{} : Bool}
  h

def same_pair_counts_row_at(+na: Nat, +nb: Nat, +s1: Span(na, nb), +s2: Span(na, nb),
    +a: FinLib.At(na), +mb: Nat, +bs: FinLib.Vec(FinLib.At(nb), mb), +b: FinLib.At(nb),
    hb: {vec_mem_fin(nb, mb, b, bs) == True{} : Bool},
    +h: {same_pair_counts_row(na, nb, s1, s2, a, mb, bs) == True{} : Bool}) ->
    {NatLib.nat_eq(pair_count(na, nb, s1, a, b), pair_count(na, nb, s2, a, b)) == True{} : Bool}:
  match mb:
    case 0n:
      Logic.false_eq_true_absurd(hb,
        {NatLib.nat_eq(pair_count(na, nb, s1, a, b), pair_count(na, nb, s2, a, b)) == True{} : Bool})
    case 1n+p:
      match bs:
        case FinLib.Cell{hd, tl}:
          or_split_use(FinLib.fin_eq(nb, b, hd), vec_mem_fin(nb, p, b, tl),
            {NatLib.nat_eq(pair_count(na, nb, s1, a, b), pair_count(na, nb, s2, a, b)) == True{} : Bool},
            hb,
            eq_b => rw_pair_counts_b(na, nb, s1, s2, a, b, hd, FinLib.fin_eq_sound(nb, b, hd, eq_b),
                      Logic.and_left(
                        NatLib.nat_eq(pair_count(na, nb, s1, a, hd), pair_count(na, nb, s2, a, hd)),
                        same_pair_counts_row(na, nb, s1, s2, a, p, tl), h)),
            in_tl => same_pair_counts_row_at(na, nb, s1, s2, a, p, tl, b, in_tl,
                       Logic.and_right(
                         NatLib.nat_eq(pair_count(na, nb, s1, a, hd), pair_count(na, nb, s2, a, hd)),
                         same_pair_counts_row(na, nb, s1, s2, a, p, tl), h)))

def same_pair_counts_over_at(+na: Nat, +nb: Nat, +s1: Span(na, nb), +s2: Span(na, nb),
    +ma: Nat, +as: FinLib.Vec(FinLib.At(na), ma), +a: FinLib.At(na), +b: FinLib.At(nb),
    ha: {vec_mem_fin(na, ma, a, as) == True{} : Bool},
    +h: {same_pair_counts_over(na, nb, s1, s2, ma, as) == True{} : Bool}) ->
    {NatLib.nat_eq(pair_count(na, nb, s1, a, b), pair_count(na, nb, s2, a, b)) == True{} : Bool}:
  match ma:
    case 0n:
      Logic.false_eq_true_absurd(ha,
        {NatLib.nat_eq(pair_count(na, nb, s1, a, b), pair_count(na, nb, s2, a, b)) == True{} : Bool})
    case 1n+p:
      match as:
        case FinLib.Cell{hd, tl}:
          or_split_use(FinLib.fin_eq(na, a, hd), vec_mem_fin(na, p, a, tl),
            {NatLib.nat_eq(pair_count(na, nb, s1, a, b), pair_count(na, nb, s2, a, b)) == True{} : Bool},
            ha,
            eq_a => rw_pair_counts_a(na, nb, s1, s2, a, hd, b, FinLib.fin_eq_sound(na, a, hd, eq_a),
                      same_pair_counts_row_at(na, nb, s1, s2, hd, nb, FinLib.indices(nb), b,
                        vec_mem_indices(nb, b),
                        Logic.and_left(
                          same_pair_counts_row(na, nb, s1, s2, hd, nb, FinLib.indices(nb)),
                          same_pair_counts_over(na, nb, s1, s2, p, tl), h))),
            in_tl => same_pair_counts_over_at(na, nb, s1, s2, p, tl, a, b, in_tl,
                       Logic.and_right(
                         same_pair_counts_row(na, nb, s1, s2, hd, nb, FinLib.indices(nb)),
                         same_pair_counts_over(na, nb, s1, s2, p, tl), h)))

def same_pair_counts_at(+na: Nat, +nb: Nat, +s1: Span(na, nb), +s2: Span(na, nb),
    +a: FinLib.At(na), +b: FinLib.At(nb),
    h: {same_pair_counts_bool(na, nb, s1, s2) == True{} : Bool}) ->
    {NatLib.nat_eq(pair_count(na, nb, s1, a, b), pair_count(na, nb, s2, a, b)) == True{} : Bool}:
  same_pair_counts_over_at(na, nb, s1, s2, na, FinLib.indices(na), a, b, vec_mem_indices(na, a), h)

def same_pair_counts_inv_head(+na: Nat, +nb: Nat, +s1: Span(na, nb), +s2: Span(nb, na),
    +a: FinLib.At(na), +b: FinLib.At(nb),
    hb: {NatLib.nat_eq(pair_count(nb, na, inverse(na, nb, s1), b, a), pair_count(nb, na, s2, b, a)) == True{} : Bool}) ->
    {NatLib.nat_eq(pair_count(na, nb, inverse(nb, na, s2), a, b), pair_count(na, nb, s1, a, b)) == True{} : Bool}:
  %Equal.sym(Nat, pair_count(na, nb, inverse(nb, na, s2), a, b), pair_count(nb, na, s2, b, a),
     pair_count_inverse(nb, na, s2, a, b)) :
    {NatLib.nat_eq(_, pair_count(na, nb, s1, a, b)) == True{} : Bool}
  %pair_count_inverse(na, nb, s1, b, a) :
    {NatLib.nat_eq(pair_count(nb, na, s2, b, a), _) == True{} : Bool}
  %Equal.sym(Bool,
     NatLib.nat_eq(pair_count(nb, na, s2, b, a), pair_count(nb, na, inverse(na, nb, s1), b, a)),
     NatLib.nat_eq(pair_count(nb, na, inverse(na, nb, s1), b, a), pair_count(nb, na, s2, b, a)),
     nat_eq_comm(pair_count(nb, na, s2, b, a), pair_count(nb, na, inverse(na, nb, s1), b, a))) :
    {_ == True{} : Bool}
  hb

def same_pair_counts_inv_row(+na: Nat, +nb: Nat, +s1: Span(na, nb), +s2: Span(nb, na),
    +a: FinLib.At(na), +mb: Nat, +bs: FinLib.Vec(FinLib.At(nb), mb),
    +h: {same_pair_counts_bool(nb, na, inverse(na, nb, s1), s2) == True{} : Bool}) ->
    {same_pair_counts_row(na, nb, inverse(nb, na, s2), s1, a, mb, bs) == True{} : Bool}:
  match mb:
    case 0n: {==}
    case 1n+p:
      match bs:
        case FinLib.Cell{b, tl}:
          Logic.and_join(
            NatLib.nat_eq(pair_count(na, nb, inverse(nb, na, s2), a, b), pair_count(na, nb, s1, a, b)),
            same_pair_counts_row(na, nb, inverse(nb, na, s2), s1, a, p, tl),
            same_pair_counts_inv_head(na, nb, s1, s2, a, b,
              same_pair_counts_at(nb, na, inverse(na, nb, s1), s2, b, a, h)),
            same_pair_counts_inv_row(na, nb, s1, s2, a, p, tl, h))

def same_pair_counts_inv_over(+na: Nat, +nb: Nat, +s1: Span(na, nb), +s2: Span(nb, na),
    +ma: Nat, +as: FinLib.Vec(FinLib.At(na), ma),
    +h: {same_pair_counts_bool(nb, na, inverse(na, nb, s1), s2) == True{} : Bool}) ->
    {same_pair_counts_over(na, nb, inverse(nb, na, s2), s1, ma, as) == True{} : Bool}:
  match ma:
    case 0n: {==}
    case 1n+p:
      match as:
        case FinLib.Cell{a, tl}:
          Logic.and_join(
            same_pair_counts_row(na, nb, inverse(nb, na, s2), s1, a, nb, FinLib.indices(nb)),
            same_pair_counts_over(na, nb, inverse(nb, na, s2), s1, p, tl),
            same_pair_counts_inv_row(na, nb, s1, s2, a, nb, FinLib.indices(nb), h),
            same_pair_counts_inv_over(na, nb, s1, s2, p, tl, h))

# [proof->req~span-inversion~1]
def same_pair_counts_inverse(+na: Nat, +nb: Nat, +s1: Span(na, nb), +s2: Span(nb, na)) ->
    {same_pair_counts_bool(nb, na, inverse(na, nb, s1), s2) ==
     same_pair_counts_bool(na, nb, inverse(nb, na, s2), s1) : Bool}:
  bool_eq_of_iff(
    same_pair_counts_bool(nb, na, inverse(na, nb, s1), s2),
    same_pair_counts_bool(na, nb, inverse(nb, na, s2), s1),
    h => same_pair_counts_inv_over(na, nb, s1, s2, na, FinLib.indices(na), h),
    h => same_pair_counts_inv_over(nb, na, s2, s1, nb, FinLib.indices(nb), h))

# Set-valuedness (joint injectivity) and single-valuedness.
def set_valued_row(+na: Nat, +nb: Nat, +sp: Span(na, nb), +a: FinLib.At(na),
    +mb: Nat, +bs: FinLib.Vec(FinLib.At(nb), mb)) -> Bool:
  match mb:
    case 0n: True{}
    case 1n+p:
      match bs:
        case FinLib.Cell{b, tl}:
          Bool.and(NatLib.is_le(pair_count(na, nb, sp, a, b), 1n),
            set_valued_row(na, nb, sp, a, p, tl))

def set_valued_over(+na: Nat, +nb: Nat, +sp: Span(na, nb),
    +ma: Nat, +as: FinLib.Vec(FinLib.At(na), ma)) -> Bool:
  match ma:
    case 0n: True{}
    case 1n+p:
      match as:
        case FinLib.Cell{a, tl}:
          Bool.and(set_valued_row(na, nb, sp, a, nb, FinLib.indices(nb)),
            set_valued_over(na, nb, sp, p, tl))

# [impl->req~span-set-valuedness~1]
def set_valued_bool(+na: Nat, +nb: Nat, +sp: Span(na, nb)) -> Bool:
  set_valued_over(na, nb, sp, na, FinLib.indices(na))

def single_valued_over(+na: Nat, +nb: Nat, +sp: Span(na, nb),
    +ma: Nat, +as: FinLib.Vec(FinLib.At(na), ma)) -> Bool:
  match ma:
    case 0n: True{}
    case 1n+p:
      match as:
        case FinLib.Cell{a, tl}:
          Bool.and(NatLib.is_le(out_count(na, nb, sp, a), 1n),
            single_valued_over(na, nb, sp, p, tl))

# [impl->req~span-set-valuedness~1]
def single_valued_bool(+na: Nat, +nb: Nat, +sp: Span(na, nb)) -> Bool:
  single_valued_over(na, nb, sp, na, FinLib.indices(na))

def rw_pair_le_b(+na: Nat, +nb: Nat, +sp: Span(na, nb), +a: FinLib.At(na),
    +b1: FinLib.At(nb), +b2: FinLib.At(nb),
    e: {b1 == b2 : FinLib.At(nb)}, h: NatLib.Le(pair_count(na, nb, sp, a, b2), 1n)) ->
    NatLib.Le(pair_count(na, nb, sp, a, b1), 1n):
  %Equal.sym(FinLib.At(nb), b1, b2, e) : NatLib.Le(pair_count(na, nb, sp, a, _), 1n)
  h

def rw_pair_le_a(+na: Nat, +nb: Nat, +sp: Span(na, nb),
    +a1: FinLib.At(na), +a2: FinLib.At(na), +b: FinLib.At(nb),
    e: {a1 == a2 : FinLib.At(na)}, h: NatLib.Le(pair_count(na, nb, sp, a2, b), 1n)) ->
    NatLib.Le(pair_count(na, nb, sp, a1, b), 1n):
  %Equal.sym(FinLib.At(na), a1, a2, e) : NatLib.Le(pair_count(na, nb, sp, _, b), 1n)
  h

def set_valued_row_at(+na: Nat, +nb: Nat, +sp: Span(na, nb), +a: FinLib.At(na),
    +mb: Nat, +bs: FinLib.Vec(FinLib.At(nb), mb), +b: FinLib.At(nb),
    hb: {vec_mem_fin(nb, mb, b, bs) == True{} : Bool},
    +h: {set_valued_row(na, nb, sp, a, mb, bs) == True{} : Bool}) ->
    NatLib.Le(pair_count(na, nb, sp, a, b), 1n):
  match mb:
    case 0n: Logic.false_eq_true_absurd(hb, NatLib.Le(pair_count(na, nb, sp, a, b), 1n))
    case 1n+p:
      match bs:
        case FinLib.Cell{hd, tl}:
          or_split_use(FinLib.fin_eq(nb, b, hd), vec_mem_fin(nb, p, b, tl),
            NatLib.Le(pair_count(na, nb, sp, a, b), 1n), hb,
            eq_b => rw_pair_le_b(na, nb, sp, a, b, hd, FinLib.fin_eq_sound(nb, b, hd, eq_b),
                      Logic.and_left(NatLib.is_le(pair_count(na, nb, sp, a, hd), 1n),
                        set_valued_row(na, nb, sp, a, p, tl), h)),
            in_tl => set_valued_row_at(na, nb, sp, a, p, tl, b, in_tl,
                       Logic.and_right(NatLib.is_le(pair_count(na, nb, sp, a, hd), 1n),
                         set_valued_row(na, nb, sp, a, p, tl), h)))

def set_valued_over_at(+na: Nat, +nb: Nat, +sp: Span(na, nb),
    +ma: Nat, +as: FinLib.Vec(FinLib.At(na), ma), +a: FinLib.At(na), +b: FinLib.At(nb),
    ha: {vec_mem_fin(na, ma, a, as) == True{} : Bool},
    +h: {set_valued_over(na, nb, sp, ma, as) == True{} : Bool}) ->
    NatLib.Le(pair_count(na, nb, sp, a, b), 1n):
  match ma:
    case 0n: Logic.false_eq_true_absurd(ha, NatLib.Le(pair_count(na, nb, sp, a, b), 1n))
    case 1n+p:
      match as:
        case FinLib.Cell{hd, tl}:
          or_split_use(FinLib.fin_eq(na, a, hd), vec_mem_fin(na, p, a, tl),
            NatLib.Le(pair_count(na, nb, sp, a, b), 1n), ha,
            eq_a => rw_pair_le_a(na, nb, sp, a, hd, b, FinLib.fin_eq_sound(na, a, hd, eq_a),
                      set_valued_row_at(na, nb, sp, hd, nb, FinLib.indices(nb), b, vec_mem_indices(nb, b),
                        Logic.and_left(set_valued_row(na, nb, sp, hd, nb, FinLib.indices(nb)),
                          set_valued_over(na, nb, sp, p, tl), h))),
            in_tl => set_valued_over_at(na, nb, sp, p, tl, a, b, in_tl,
                       Logic.and_right(set_valued_row(na, nb, sp, hd, nb, FinLib.indices(nb)),
                         set_valued_over(na, nb, sp, p, tl), h)))

def rw_le_inv_pair(+na: Nat, +nb: Nat, +sp: Span(na, nb), +a: FinLib.At(na), +b: FinLib.At(nb),
    h: NatLib.Le(pair_count(na, nb, sp, a, b), 1n)) ->
    NatLib.Le(pair_count(nb, na, inverse(na, nb, sp), b, a), 1n):
  %Equal.sym(Nat, pair_count(nb, na, inverse(na, nb, sp), b, a), pair_count(na, nb, sp, a, b),
     pair_count_inverse(na, nb, sp, b, a)) : NatLib.Le(_, 1n)
  h

def set_valued_inv_row(+na: Nat, +nb: Nat, +sp: Span(na, nb), +b: FinLib.At(nb),
    +ma: Nat, +as: FinLib.Vec(FinLib.At(na), ma),
    +h: {set_valued_bool(na, nb, sp) == True{} : Bool}) ->
    {set_valued_row(nb, na, inverse(na, nb, sp), b, ma, as) == True{} : Bool}:
  match ma:
    case 0n: {==}
    case 1n+p:
      match as:
        case FinLib.Cell{a, tl}:
          Logic.and_join(
            NatLib.is_le(pair_count(nb, na, inverse(na, nb, sp), b, a), 1n),
            set_valued_row(nb, na, inverse(na, nb, sp), b, p, tl),
            rw_le_inv_pair(na, nb, sp, a, b,
              set_valued_over_at(na, nb, sp, na, FinLib.indices(na), a, b, vec_mem_indices(na, a), h)),
            set_valued_inv_row(na, nb, sp, b, p, tl, h))

def set_valued_inv_over(+na: Nat, +nb: Nat, +sp: Span(na, nb),
    +mb: Nat, +bs: FinLib.Vec(FinLib.At(nb), mb),
    +h: {set_valued_bool(na, nb, sp) == True{} : Bool}) ->
    {set_valued_over(nb, na, inverse(na, nb, sp), mb, bs) == True{} : Bool}:
  match mb:
    case 0n: {==}
    case 1n+p:
      match bs:
        case FinLib.Cell{b, tl}:
          Logic.and_join(
            set_valued_row(nb, na, inverse(na, nb, sp), b, na, FinLib.indices(na)),
            set_valued_over(nb, na, inverse(na, nb, sp), p, tl),
            set_valued_inv_row(na, nb, sp, b, na, FinLib.indices(na), h),
            set_valued_inv_over(na, nb, sp, p, tl, h))

def set_valued_of_inverse(+na: Nat, +nb: Nat, +sp: Span(na, nb),
    h: {set_valued_bool(nb, na, inverse(na, nb, sp)) == True{} : Bool}) ->
    {set_valued_bool(na, nb, sp) == True{} : Bool}:
  %inverse_inverse(na, nb, sp) : {set_valued_bool(na, nb, _) == True{} : Bool}
  set_valued_inv_over(nb, na, inverse(na, nb, sp), na, FinLib.indices(na), h)

# [proof->req~span-set-valuedness~1]
def set_valued_inverse(+na: Nat, +nb: Nat, +sp: Span(na, nb)) ->
    {set_valued_bool(nb, na, inverse(na, nb, sp)) == set_valued_bool(na, nb, sp) : Bool}:
  bool_eq_of_iff(
    set_valued_bool(nb, na, inverse(na, nb, sp)),
    set_valued_bool(na, nb, sp),
    h => set_valued_of_inverse(na, nb, sp, h),
    h => set_valued_inv_over(na, nb, sp, nb, FinLib.indices(nb), h))

def single_to_set_row(+na: Nat, +nb: Nat, +sp: Span(na, nb), +a: FinLib.At(na),
    +mb: Nat, +bs: FinLib.Vec(FinLib.At(nb), mb),
    +ha: NatLib.Le(out_count(na, nb, sp, a), 1n)) ->
    {set_valued_row(na, nb, sp, a, mb, bs) == True{} : Bool}:
  match mb:
    case 0n: {==}
    case 1n+p:
      match bs:
        case FinLib.Cell{b, tl}:
          Logic.and_join(
            NatLib.is_le(pair_count(na, nb, sp, a, b), 1n),
            set_valued_row(na, nb, sp, a, p, tl),
            NatLib.le_trans(pair_count(na, nb, sp, a, b), out_count(na, nb, sp, a), 1n,
              pair_count_le_out_count(na, nb, sp, a, b), ha),
            single_to_set_row(na, nb, sp, a, p, tl, ha))

def single_to_set_over(+na: Nat, +nb: Nat, +sp: Span(na, nb),
    +ma: Nat, +as: FinLib.Vec(FinLib.At(na), ma),
    +h: {single_valued_over(na, nb, sp, ma, as) == True{} : Bool}) ->
    {set_valued_over(na, nb, sp, ma, as) == True{} : Bool}:
  match ma:
    case 0n: {==}
    case 1n+p:
      match as:
        case FinLib.Cell{a, tl}:
          Logic.and_join(
            set_valued_row(na, nb, sp, a, nb, FinLib.indices(nb)),
            set_valued_over(na, nb, sp, p, tl),
            single_to_set_row(na, nb, sp, a, nb, FinLib.indices(nb),
              Logic.and_left(NatLib.is_le(out_count(na, nb, sp, a), 1n),
                single_valued_over(na, nb, sp, p, tl), h)),
            single_to_set_over(na, nb, sp, p, tl,
              Logic.and_right(NatLib.is_le(out_count(na, nb, sp, a), 1n),
                single_valued_over(na, nb, sp, p, tl), h)))

# [proof->req~span-set-valuedness~1]
def single_valued_implies_set_valued(+na: Nat, +nb: Nat, +sp: Span(na, nb),
    h: {single_valued_bool(na, nb, sp) == True{} : Bool}) ->
    {set_valued_bool(na, nb, sp) == True{} : Bool}:
  single_to_set_over(na, nb, sp, na, FinLib.indices(na), h)
