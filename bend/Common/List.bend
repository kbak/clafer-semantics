import Base
import ./Logic.bend as Logic
import ./Nat.bend as NatLib

# Decidable String equality (via Word/Char) and Data-first List helpers.
# [impl->req~clafer-finite-checker~1]
def word_eq(+n: Nat, a: Word(n), b: Word(n)) -> Bool:
  match n:
    case 0n:
      match a b:
        case WNil{} WNil{}: True{}
    case 1n+p:
      match a b:
        case WCon{ha, ta} WCon{hb, tb}: Bool.and(Logic.bool_eq(ha, hb), word_eq(p, ta, tb))

def word_eq_refl(+n: Nat, +a: Word(n)) -> {word_eq(n, a, a) == True{} : Bool}:
  match n:
    case 0n:
      match a:
        case WNil{}: {==}
    case 1n+p:
      match a:
        case WCon{ha, ta}:
          Logic.and_join(Logic.bool_eq(ha, ha), word_eq(p, ta, ta),
            Logic.bool_eq_refl(ha), word_eq_refl(p, ta))

def word_con_congr(-p: Nat, +h1: Bool, +h2: Bool, +t1: Word(p), +t2: Word(p),
    eh: {h1 == h2 : Bool}, et: {t1 == t2 : Word(p)}) ->
    {WCon{h1, t1} == WCon{h2, t2} : Word.Con<p>}:
  Equal.trans(Word.Con<p>, WCon{h1, t1}, WCon{h2, t1}, WCon{h2, t2},
    Equal.cong(Bool, Word.Con<p>, x => WCon{x, t1}, h1, h2, eh),
    Equal.cong(Word(p), Word.Con<p>, y => WCon{h2, y}, t1, t2, et))

def word_eq_sound(+n: Nat, +a: Word(n), +b: Word(n), h: {word_eq(n, a, b) == True{} : Bool}) ->
    {a == b : Word(n)}:
  match n:
    case 0n:
      match a b:
        case WNil{} WNil{}: {==}
    case 1n+p:
      match a b:
        case WCon{ha, ta} WCon{hb, tb}:
          +h: {Bool.and(Logic.bool_eq(ha, hb), word_eq(p, ta, tb)) == True{} : Bool} = h
          word_con_congr(p, ha, hb, ta, tb,
            Logic.bool_eq_sound(ha, hb, Logic.and_left(Logic.bool_eq(ha, hb), word_eq(p, ta, tb), h)),
            word_eq_sound(p, ta, tb, Logic.and_right(Logic.bool_eq(ha, hb), word_eq(p, ta, tb), h)))

def char_eq(+a: Char, +b: Char) -> Bool:
  match a b:
    case Chr{U32{wa}} Chr{U32{wb}}: word_eq(32n, wa, wb)

def char_eq_refl(+c: Char) -> {char_eq(c, c) == True{} : Bool}:
  match c:
    case Chr{U32{w}}: word_eq_refl(32n, w)

def char_eq_sound(+a: Char, +b: Char, h: {char_eq(a, b) == True{} : Bool}) -> {a == b : Char}:
  match a b:
    case Chr{U32{wa}} Chr{U32{wb}}:
      Equal.cong(Word(32n), Char, w => Chr{U32{w}}, wa, wb, word_eq_sound(32n, wa, wb, h))

# [impl->req~clafer-finite-checker~1]
def str_eq(+a: String, +b: String) -> Bool:
  match a b:
    case SNil{} SNil{}: True{}
    case SNil{} SCon{_, _}: False{}
    case SCon{_, _} SNil{}: False{}
    case SCon{ca, ta} SCon{cb, tb}: Bool.and(char_eq(ca, cb), str_eq(ta, tb))

# [proof->req~clafer-finite-checker~1]
def str_eq_refl(+a: String) -> {str_eq(a, a) == True{} : Bool}:
  match a:
    case SNil{}: {==}
    case SCon{c, t}:
      Logic.and_join(char_eq(c, c), str_eq(t, t), char_eq_refl(c), str_eq_refl(t))

def scon_congr(+c1: Char, +c2: Char, +t1: String, +t2: String,
    ec: {c1 == c2 : Char}, et: {t1 == t2 : String}) ->
    {SCon{c1, t1} == SCon{c2, t2} : String}:
  Equal.trans(String, SCon{c1, t1}, SCon{c2, t1}, SCon{c2, t2},
    Equal.cong(Char, String, x => SCon{x, t1}, c1, c2, ec),
    Equal.cong(String, String, y => SCon{c2, y}, t1, t2, et))

# [proof->req~clafer-finite-checker~1]
def str_eq_sound(+a: String, +b: String, +h: {str_eq(a, b) == True{} : Bool}) ->
    {a == b : String}:
  match a b:
    case SNil{} SNil{}: {==}
    case SNil{} SCon{cb, tb}: Logic.false_eq_true_absurd(h, {SNil{} == SCon{cb, tb} : String})
    case SCon{ca, ta} SNil{}: Logic.false_eq_true_absurd(h, {SCon{ca, ta} == SNil{} : String})
    case SCon{ca, ta} SCon{cb, tb}:
      scon_congr(ca, cb, ta, tb,
        char_eq_sound(ca, cb, Logic.and_left(char_eq(ca, cb), str_eq(ta, tb), h)),
        str_eq_sound(ta, tb, Logic.and_right(char_eq(ca, cb), str_eq(ta, tb), h)))

# [proof->req~clafer-finite-checker~1]
def str_eq_complete(+a: String, +b: String, h: {a == b : String}) ->
    {str_eq(a, b) == True{} : Bool}:
  %h : {str_eq(a, _) == True{} : Bool}
  str_eq_refl(a)

# Specialized Data-first list predicates and lookup helpers for Nat and String.
# [impl->req~clafer-finite-checker~1]
def mem_nat(+x: Nat, +xs: List<&2, Nat>) -> Bool:
  match xs:
    case Nil{}: False{}
    case h <> t: Bool.or(NatLib.nat_eq(x, h), mem_nat(x, t))

# [impl->req~clafer-finite-checker~1]
def nodup_nat(+xs: List<&2, Nat>) -> Bool:
  match xs:
    case Nil{}: True{}
    case h <> t: Bool.and(Bool.not(mem_nat(h, t)), nodup_nat(t))

def idx_of_nat_step(+found: Bool, +acc: Nat, +rest: Maybe<&2, Nat>) -> Maybe<&2, Nat>:
  match found:
    case True{}: Some{acc}
    case False{}: rest

def idx_of_nat_go(+x: Nat, +xs: List<&2, Nat>, +acc: Nat) -> Maybe<&2, Nat>:
  match xs:
    case Nil{}: None{}
    case h <> t: idx_of_nat_step(NatLib.nat_eq(x, h), acc, idx_of_nat_go(x, t, 1n+acc))

# [impl->req~clafer-finite-checker~1]
def idx_of_nat(+x: Nat, +xs: List<&2, Nat>) -> Maybe<&2, Nat>:
  idx_of_nat_go(x, xs, 0n)

# [impl->req~clafer-finite-checker~1]
def nth_nat(+xs: List<&2, Nat>, +n: Nat) -> Maybe<&2, Nat>:
  match xs n:
    case Nil{} _: None{}
    case h <> t 0n: Some{h}
    case h <> t 1n+p: nth_nat(t, p)

# [impl->req~clafer-finite-checker~1]
def mem_str(+x: String, +xs: List<&2, String>) -> Bool:
  match xs:
    case Nil{}: False{}
    case h <> t: Bool.or(str_eq(x, h), mem_str(x, t))

# [impl->req~clafer-finite-checker~1]
def nodup_str(+xs: List<&2, String>) -> Bool:
  match xs:
    case Nil{}: True{}
    case h <> t: Bool.and(Bool.not(mem_str(h, t)), nodup_str(t))

# Data-kinded pointwise list relation Forall2.
# [impl->req~clafer-finite-checker~1]
def Forall2(-A: Data, -B: Data, -R: A -> B -> Data,
    xs: List<&2, A>, ys: List<&2, B>) -> Data:
  match xs ys:
    case Nil{} Nil{}: Unit
    case Nil{} _ <> _: Empty
    case _ <> _ Nil{}: Empty
    case hx <> tx hy <> ty: Logic.And(R(hx, hy), Forall2(A, B, R, tx, ty))

# [proof->req~clafer-finite-checker~1]
def forall2_length(-A: Data, -B: Data, -R: A -> B -> Data,
    +xs: List<&2, A>, +ys: List<&2, B>, h: Forall2(A, B, R, xs, ys)) ->
    {List.length(&2, A, xs) == List.length(&2, B, ys) : Nat}:
  match xs ys:
    case Nil{} Nil{}: {==}
    case Nil{} hy <> ty: Empty.absurd({0n == 1n+List.length(&2, B, ty) : Nat}, h)
    case hx <> tx Nil{}: Empty.absurd({1n+List.length(&2, A, tx) == 0n : Nat}, h)
    case hx <> tx hy <> ty:
      match h:
        case (_, rest):
          Equal.cong(Nat, Nat, n => 1n+n,
            List.length(&2, A, tx), List.length(&2, B, ty),
            forall2_length(A, B, R, tx, ty, rest))

# List append/length identities.
# [proof->req~clafer-finite-checker~1]
def append_nil_r(-A: Data, +xs: List<&2, A>) ->
    {List.append(&2, A, xs, Nil{}) == xs : List<&2, A>}:
  match xs:
    case Nil{}: {==}
    case h <> t:
      Equal.cong(List<&2, A>, List<&2, A>, rest => h <> rest,
        List.append(&2, A, t, Nil{}), t, append_nil_r(A, t))

# [proof->req~clafer-finite-checker~1]
def length_append(-A: Data, +xs: List<&2, A>, +ys: List<&2, A>) ->
    {List.length(&2, A, List.append(&2, A, xs, ys)) ==
     Nat.add(List.length(&2, A, xs), List.length(&2, A, ys)) : Nat}:
  match xs:
    case Nil{}: {==}
    case h <> t:
      Equal.cong(Nat, Nat, n => 1n+n,
        List.length(&2, A, List.append(&2, A, t, ys)),
        Nat.add(List.length(&2, A, t), List.length(&2, A, ys)),
        length_append(A, t, ys))
