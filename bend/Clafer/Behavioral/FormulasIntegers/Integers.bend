import Base
import ../../../Common/Logic.bend as Logic
import ../../../Common/Nat.bend as NatLib
import ../../../Common/Int.bend as IntLib
import ../../../Common/Fin.bend as FinLib

# Mathematical integer-set coercion, strict extraction, unbounded partial
# arithmetic (with truncated-toward-zero division/remainder), occurrence-indexed
# aggregates, and finite extrema over unbounded IntLib.Integer.
# Canonical Lean references:
#   Clafer/Behavioral/{IntegerObservation,Arithmetic,Aggregate}.lean
#   Clafer/Behavioral/{IntegerObservation,Arithmetic,Aggregate}Examples.lean
#   docs/behavioral-structure.md

# ---------------------------------------------------------------------------
# Data-first types, integer constants, and finite mask helpers
# ---------------------------------------------------------------------------

# [impl->req~behavioral-integer-coercion~1]
type IntTag is Data:
  TNone{}
  TInt{+z: IntLib.Integer}

# [impl->req~behavioral-integer-arithmetic~1]
type BinOp is Data:
  BAdd{}
  BSub{}
  BMul{}
  BDiv{}
  BRem{}

# [impl->req~behavioral-integer-aggregates~1]
type FoldOp is Data:
  FSum{}
  FProd{}

# [impl->req~behavioral-integer-aggregates~1]
type ExtremeOp is Data:
  EMin{}
  EMax{}

# [impl->req~behavioral-integer-arithmetic~1]
def int_zero() -> IntLib.Integer:
  IntLib.Nonnegative{0n}

# [impl->req~behavioral-integer-arithmetic~1]
def int_one() -> IntLib.Integer:
  IntLib.Nonnegative{1n}

# [impl->req~behavioral-integer-arithmetic~1]
def int_is_zero(+z: IntLib.Integer) -> Bool:
  IntLib.int_eq(z, int_zero())

# [impl->req~behavioral-integer-coercion~1]
def vec_false(+nu: Nat) -> FinLib.Vec(Bool, nu):
  match nu:
    case 0n: FinLib.VNil{}
    case 1n+p: FinLib.Cell{False{}, vec_false(p)}

# [impl->req~behavioral-integer-coercion~1]
def singleton_mask(+nu: Nat, +u: FinLib.At(nu)) -> FinLib.Vec(Bool, nu):
  match nu:
    case 0n: Empty.absurd(FinLib.Vec(Bool, 0n), u)
    case 1n+p:
      match u:
        case FinLib.ZeroIndex{}: FinLib.Cell{True{}, vec_false(p)}
        case FinLib.NextIndex{j}: FinLib.Cell{False{}, singleton_mask(p, j)}

# ---------------------------------------------------------------------------
# Basic Maybe / Integer algebraic helpers
# ---------------------------------------------------------------------------

def MaybeIsNone(-A: Data, m: Maybe<&2, A>) -> Data:
  match m:
    case None{}: Unit
    case Some{_}: Empty

def none_eq_some_empty(-A: Data, -x: A, h: {None{} == Some{x} : Maybe<&2, A>}) -> Empty:
  %h : MaybeIsNone(A, _)
  Unit{}

def none_eq_some_absurd(-A: Data, -x: A, h: {None{} == Some{x} : Maybe<&2, A>}, -R: Type) -> R:
  Empty.absurd(R, none_eq_some_empty(A, x, h))

def maybe_int_or_zero(m: Maybe<&2, IntLib.Integer>) -> IntLib.Integer:
  match m:
    case None{}: int_zero()
    case Some{z}: z

def some_int_inj(-x: IntLib.Integer, -y: IntLib.Integer,
    h: {Some{x} == Some{y} : Maybe<&2, IntLib.Integer>}) -> {x == y : IntLib.Integer}:
  Equal.cong(Maybe<&2, IntLib.Integer>, IntLib.Integer, maybe_int_or_zero, Some{x}, Some{y}, h)

# [proof->req~behavioral-integer-arithmetic~1]
def int_add_zero_r(+z: IntLib.Integer) -> {IntLib.int_add(z, int_zero()) == z : IntLib.Integer}:
  match z:
    case IntLib.Nonnegative{m}:
      Equal.cong(Nat, IntLib.Integer, x => IntLib.Nonnegative{x},
        Nat.add(m, 0n), m, NatLib.add_zero_r(m))
    case IntLib.Negative{_}: {==}

# [proof->req~behavioral-integer-arithmetic~1]
def int_add_zero_l(+z: IntLib.Integer) -> {IntLib.int_add(int_zero(), z) == z : IntLib.Integer}:
  match z:
    case IntLib.Nonnegative{_}: {==}
    case IntLib.Negative{_}: {==}

# ---------------------------------------------------------------------------
# Distinct integer collection, coercion, and strict singleton extraction
# (Clafer/Behavioral/IntegerObservation.lean)
# ---------------------------------------------------------------------------

# [impl->req~behavioral-integer-coercion~1]
def mem_int(+z: IntLib.Integer, +xs: List<&2, IntLib.Integer>) -> Bool:
  match xs:
    case Nil{}: False{}
    case h <> t: Bool.or(IntLib.int_eq(z, h), mem_int(z, t))

def insert_distinct_if(+present: Bool, +z: IntLib.Integer,
    +xs: List<&2, IntLib.Integer>) -> List<&2, IntLib.Integer>:
  match present:
    case True{}: xs
    case False{}: z <> xs

# [impl->req~behavioral-integer-coercion~1]
def insert_distinct_int(+z: IntLib.Integer, +xs: List<&2, IntLib.Integer>) ->
    List<&2, IntLib.Integer>:
  insert_distinct_if(mem_int(z, xs), z, xs)

def collect_distinct_step(+hd_in: Bool, +hd_tag: IntTag,
    +rest: Maybe<&2, List<&2, IntLib.Integer>>) -> Maybe<&2, List<&2, IntLib.Integer>>:
  match hd_in:
    case False{}: rest
    case True{}:
      match hd_tag:
        case TNone{}: None{}
        case TInt{z}:
          match rest:
            case None{}: None{}
            case Some{zs}: Some{insert_distinct_int(z, zs)}

# Collects the deduplicated list of distinct integer values in `mask`.
# Returns `None{}` if any selected member `u` has `tags[u] == TNone{}`.
# [impl->req~behavioral-integer-coercion~1]
def collect_distinct_ints(+nu: Nat, +tags: FinLib.Vec(IntTag, nu),
    +mask: FinLib.Vec(Bool, nu)) -> Maybe<&2, List<&2, IntLib.Integer>>:
  match nu:
    case 0n: Some{Nil{}}
    case 1n+p:
      match tags mask:
        case FinLib.Cell{ht, tt} FinLib.Cell{hm, tm}:
          collect_distinct_step(hm, ht, collect_distinct_ints(p, tt, tm))

# [impl->req~behavioral-integer-coercion~1]
def sum_int_list(+xs: List<&2, IntLib.Integer>) -> IntLib.Integer:
  match xs:
    case Nil{}: int_zero()
    case h <> t: IntLib.int_add(h, sum_int_list(t))

def maybe_sum_ints(mzs: Maybe<&2, List<&2, IntLib.Integer>>) -> Maybe<&2, IntLib.Integer>:
  match mzs:
    case None{}: None{}
    case Some{zs}: Some{sum_int_list(zs)}

# Reviewed D3 arithmetic conversion: empty set -> Some{0}, off-domain -> None{},
# finite integer set -> Some{sum of distinct integer values}.
# [impl->req~behavioral-integer-coercion~1]
def coerce_int_set(+nu: Nat, +tags: FinLib.Vec(IntTag, nu),
    +mask: FinLib.Vec(Bool, nu)) -> Maybe<&2, IntLib.Integer>:
  maybe_sum_ints(collect_distinct_ints(nu, tags, mask))

# Propagates a missing expression observation without confusing None{} with Some{empty}.
# [impl->req~behavioral-integer-coercion~1]
def coerce_operand(+nu: Nat, +tags: FinLib.Vec(IntTag, nu),
    +mmask: Maybe<&2, FinLib.Vec(Bool, nu)>) -> Maybe<&2, IntLib.Integer>:
  match mmask:
    case None{}: None{}
    case Some{mask}: coerce_int_set(nu, tags, mask)

def extract_head_if(+any_tl: Bool, +ht: IntTag) -> Maybe<&2, IntLib.Integer>:
  match any_tl:
    case True{}: None{}
    case False{}:
      match ht:
        case TNone{}: None{}
        case TInt{z}: Some{z}

# Historical exact-singleton extraction: empty -> None{}, singleton integer -> Some{z},
# >= 2 members or non-integer member -> None{}.
# [impl->req~behavioral-integer-coercion~1]
def extract_int_strict(+nu: Nat, +tags: FinLib.Vec(IntTag, nu),
    +mask: FinLib.Vec(Bool, nu)) -> Maybe<&2, IntLib.Integer>:
  match nu:
    case 0n: None{}
    case 1n+p:
      match tags mask:
        case FinLib.Cell{ht, tt} FinLib.Cell{hm, tm}:
          match hm:
            case False{}: extract_int_strict(p, tt, tm)
            case True{}: extract_head_if(FinLib.vec_any_true(p, tm), ht)

# ---------------------------------------------------------------------------
# Proofs for coercion and strict extraction
# ---------------------------------------------------------------------------

def collect_distinct_empty(+nu: Nat, +tags: FinLib.Vec(IntTag, nu)) ->
    {collect_distinct_ints(nu, tags, vec_false(nu)) == Some{Nil{}} :
     Maybe<&2, List<&2, IntLib.Integer>>}:
  match nu:
    case 0n: {==}
    case 1n+p:
      match tags:
        case FinLib.Cell{_, tt}: collect_distinct_empty(p, tt)

# [proof->req~behavioral-integer-coercion~1]
def coerce_empty_zero(+nu: Nat, +tags: FinLib.Vec(IntTag, nu)) ->
    {coerce_int_set(nu, tags, vec_false(nu)) == Some{int_zero()} :
     Maybe<&2, IntLib.Integer>}:
  Equal.cong(Maybe<&2, List<&2, IntLib.Integer>>, Maybe<&2, IntLib.Integer>,
    maybe_sum_ints, collect_distinct_ints(nu, tags, vec_false(nu)),
    Some{Nil{}}, collect_distinct_empty(nu, tags))

def collect_distinct_singleton_head(+p: Nat, +ht: IntTag, +tt: FinLib.Vec(IntTag, p),
    +z: IntLib.Integer, eht: {ht == TInt{z} : IntTag}) ->
    {collect_distinct_step(True{}, ht, collect_distinct_ints(p, tt, vec_false(p))) ==
     Some{z <> Nil{}} : Maybe<&2, List<&2, IntLib.Integer>>}:
  %Equal.sym(IntTag, ht, TInt{z}, eht) :
    {collect_distinct_step(True{}, _, collect_distinct_ints(p, tt, vec_false(p))) ==
     Some{z <> Nil{}} : Maybe<&2, List<&2, IntLib.Integer>>}
  Equal.cong(Maybe<&2, List<&2, IntLib.Integer>>, Maybe<&2, List<&2, IntLib.Integer>>,
    rest => collect_distinct_step(True{}, TInt{z}, rest),
    collect_distinct_ints(p, tt, vec_false(p)), Some{Nil{}}, collect_distinct_empty(p, tt))

def collect_distinct_singleton(+nu: Nat, +tags: FinLib.Vec(IntTag, nu),
    +u: FinLib.At(nu), +z: IntLib.Integer,
    ht: {FinLib.get(IntTag, nu, tags, u) == TInt{z} : IntTag}) ->
    {collect_distinct_ints(nu, tags, singleton_mask(nu, u)) == Some{z <> Nil{}} :
     Maybe<&2, List<&2, IntLib.Integer>>}:
  match nu:
    case 0n:
      Empty.absurd(
        {collect_distinct_ints(0n, tags, singleton_mask(0n, u)) == Some{z <> Nil{}} :
         Maybe<&2, List<&2, IntLib.Integer>>}, u)
    case 1n+p:
      match tags:
        case FinLib.Cell{hd_t, tl_t}:
          match u:
            case FinLib.ZeroIndex{}: collect_distinct_singleton_head(p, hd_t, tl_t, z, ht)
            case FinLib.NextIndex{j}: collect_distinct_singleton(p, tl_t, j, z, ht)

# [proof->req~behavioral-integer-coercion~1]
def coerce_singleton(+nu: Nat, +tags: FinLib.Vec(IntTag, nu),
    +u: FinLib.At(nu), +z: IntLib.Integer,
    ht: {FinLib.get(IntTag, nu, tags, u) == TInt{z} : IntTag}) ->
    {coerce_int_set(nu, tags, singleton_mask(nu, u)) == Some{z} :
     Maybe<&2, IntLib.Integer>}:
  %int_add_zero_r(z) :
    {coerce_int_set(nu, tags, singleton_mask(nu, u)) == Some{_} : Maybe<&2, IntLib.Integer>}
  Equal.cong(Maybe<&2, List<&2, IntLib.Integer>>, Maybe<&2, IntLib.Integer>,
    maybe_sum_ints, collect_distinct_ints(nu, tags, singleton_mask(nu, u)),
    Some{z <> Nil{}}, collect_distinct_singleton(nu, tags, u, z, ht))

def collect_distinct_step_none(+hd_in: Bool, +hd_tag: IntTag) ->
    {collect_distinct_step(hd_in, hd_tag, None{}) == None{} :
     Maybe<&2, List<&2, IntLib.Integer>>}:
  match hd_in:
    case False{}: {==}
    case True{}:
      match hd_tag:
        case TNone{}: {==}
        case TInt{_}: {==}

def collect_distinct_wrong_head(+hd_in: Bool, +hd_tag: IntTag,
    +rest: Maybe<&2, List<&2, IntLib.Integer>>,
    hm: {hd_in == True{} : Bool}, ht: {hd_tag == TNone{} : IntTag}) ->
    {collect_distinct_step(hd_in, hd_tag, rest) == None{} :
     Maybe<&2, List<&2, IntLib.Integer>>}:
  %Equal.sym(Bool, hd_in, True{}, hm) :
    {collect_distinct_step(_, hd_tag, rest) == None{} : Maybe<&2, List<&2, IntLib.Integer>>}
  %Equal.sym(IntTag, hd_tag, TNone{}, ht) :
    {collect_distinct_step(True{}, _, rest) == None{} : Maybe<&2, List<&2, IntLib.Integer>>}
  {==}

def collect_distinct_wrong_domain(+nu: Nat, +tags: FinLib.Vec(IntTag, nu),
    +mask: FinLib.Vec(Bool, nu), +u: FinLib.At(nu),
    hm: {FinLib.get(Bool, nu, mask, u) == True{} : Bool},
    ht: {FinLib.get(IntTag, nu, tags, u) == TNone{} : IntTag}) ->
    {collect_distinct_ints(nu, tags, mask) == None{} :
     Maybe<&2, List<&2, IntLib.Integer>>}:
  match nu:
    case 0n:
      Empty.absurd(
        {collect_distinct_ints(0n, tags, mask) == None{} :
         Maybe<&2, List<&2, IntLib.Integer>>}, u)
    case 1n+p:
      match tags mask:
        case FinLib.Cell{hd_t, tl_t} FinLib.Cell{hd_m, tl_m}:
          match u:
            case FinLib.ZeroIndex{}:
              collect_distinct_wrong_head(hd_m, hd_t, collect_distinct_ints(p, tl_t, tl_m), hm, ht)
            case FinLib.NextIndex{j}:
              %Equal.sym(Maybe<&2, List<&2, IntLib.Integer>>,
                 collect_distinct_ints(p, tl_t, tl_m), None{},
                 collect_distinct_wrong_domain(p, tl_t, tl_m, j, hm, ht)) :
                {collect_distinct_step(hd_m, hd_t, _) == None{} :
                 Maybe<&2, List<&2, IntLib.Integer>>}
              collect_distinct_step_none(hd_m, hd_t)

# [proof->req~behavioral-integer-coercion~1]
def coerce_wrong_domain(+nu: Nat, +tags: FinLib.Vec(IntTag, nu),
    +mask: FinLib.Vec(Bool, nu), +u: FinLib.At(nu),
    hm: {FinLib.get(Bool, nu, mask, u) == True{} : Bool},
    ht: {FinLib.get(IntTag, nu, tags, u) == TNone{} : IntTag}) ->
    {coerce_int_set(nu, tags, mask) == None{} : Maybe<&2, IntLib.Integer>}:
  Equal.cong(Maybe<&2, List<&2, IntLib.Integer>>, Maybe<&2, IntLib.Integer>,
    maybe_sum_ints, collect_distinct_ints(nu, tags, mask), None{},
    collect_distinct_wrong_domain(nu, tags, mask, u, hm, ht))

# [proof->req~behavioral-integer-coercion~1]
def extract_empty_none(+nu: Nat, +tags: FinLib.Vec(IntTag, nu)) ->
    {extract_int_strict(nu, tags, vec_false(nu)) == None{} : Maybe<&2, IntLib.Integer>}:
  match nu:
    case 0n: {==}
    case 1n+p:
      match tags:
        case FinLib.Cell{_, tt}: extract_empty_none(p, tt)

def vec_any_true_vec_false(+nu: Nat) ->
    {FinLib.vec_any_true(nu, vec_false(nu)) == False{} : Bool}:
  match nu:
    case 0n: {==}
    case 1n+p: vec_any_true_vec_false(p)

def extract_singleton_head(+p: Nat, +ht: IntTag, +z: IntLib.Integer,
    eht: {ht == TInt{z} : IntTag}) ->
    {extract_head_if(FinLib.vec_any_true(p, vec_false(p)), ht) == Some{z} :
     Maybe<&2, IntLib.Integer>}:
  %Equal.sym(Bool, FinLib.vec_any_true(p, vec_false(p)), False{}, vec_any_true_vec_false(p)) :
    {extract_head_if(_, ht) == Some{z} : Maybe<&2, IntLib.Integer>}
  %Equal.sym(IntTag, ht, TInt{z}, eht) :
    {extract_head_if(False{}, _) == Some{z} : Maybe<&2, IntLib.Integer>}
  {==}

# [proof->req~behavioral-integer-coercion~1]
def extract_singleton(+nu: Nat, +tags: FinLib.Vec(IntTag, nu),
    +u: FinLib.At(nu), +z: IntLib.Integer,
    ht: {FinLib.get(IntTag, nu, tags, u) == TInt{z} : IntTag}) ->
    {extract_int_strict(nu, tags, singleton_mask(nu, u)) == Some{z} :
     Maybe<&2, IntLib.Integer>}:
  match nu:
    case 0n:
      Empty.absurd(
        {extract_int_strict(0n, tags, singleton_mask(0n, u)) == Some{z} :
         Maybe<&2, IntLib.Integer>}, u)
    case 1n+p:
      match tags:
        case FinLib.Cell{hd_t, tl_t}:
          match u:
            case FinLib.ZeroIndex{}: extract_singleton_head(p, hd_t, z, ht)
            case FinLib.NextIndex{j}: extract_singleton(p, tl_t, j, z, ht)

def vec_any_true_false_eq(+nu: Nat, +mask: FinLib.Vec(Bool, nu),
    h: {FinLib.vec_any_true(nu, mask) == False{} : Bool}) ->
    {mask == vec_false(nu) : FinLib.Vec(Bool, nu)}:
  match nu:
    case 0n:
      match mask:
        case FinLib.VNil{}: {==}
    case 1n+p:
      match mask:
        case FinLib.Cell{False{}, tm}:
          Equal.cong(FinLib.Vec(Bool, p), FinLib.Vec(Bool, 1n+p),
            t => FinLib.Cell{False{}, t}, tm, vec_false(p), vec_any_true_false_eq(p, tm, h))
        case FinLib.Cell{True{}, tm}:
          Logic.bool_absurd(h,
            {FinLib.Cell{True{}, tm} == FinLib.Cell{False{}, vec_false(p)} :
             FinLib.Vec(Bool, 1n+p)})

def coerce_agrees_head_empty(+p: Nat, +ht: IntTag, +tt: FinLib.Vec(IntTag, p),
    +z: IntLib.Integer,
    h: {extract_head_if(False{}, ht) == Some{z} : Maybe<&2, IntLib.Integer>}) ->
    {maybe_sum_ints(collect_distinct_step(True{}, ht, collect_distinct_ints(p, tt, vec_false(p)))) ==
     Some{z} : Maybe<&2, IntLib.Integer>}:
  match ht:
    case TNone{}:
      none_eq_some_absurd(IntLib.Integer, z, h,
        {maybe_sum_ints(collect_distinct_step(True{}, TNone{},
           collect_distinct_ints(p, tt, vec_false(p)))) == Some{z} : Maybe<&2, IntLib.Integer>})
    case TInt{w}:
      %some_int_inj(w, z, h) :
        {maybe_sum_ints(collect_distinct_step(True{}, TInt{w},
           collect_distinct_ints(p, tt, vec_false(p)))) == Some{_} : Maybe<&2, IntLib.Integer>}
      %int_add_zero_r(w) :
        {maybe_sum_ints(collect_distinct_step(True{}, TInt{w},
           collect_distinct_ints(p, tt, vec_false(p)))) == Some{_} : Maybe<&2, IntLib.Integer>}
      Equal.cong(Maybe<&2, List<&2, IntLib.Integer>>, Maybe<&2, IntLib.Integer>,
        r => maybe_sum_ints(collect_distinct_step(True{}, TInt{w}, r)),
        collect_distinct_ints(p, tt, vec_false(p)), Some{Nil{}}, collect_distinct_empty(p, tt))

def coerce_agrees_head(+any_tl: Bool, +p: Nat, +ht: IntTag, +tt: FinLib.Vec(IntTag, p),
    +tm: FinLib.Vec(Bool, p), +z: IntLib.Integer,
    hany: {FinLib.vec_any_true(p, tm) == any_tl : Bool},
    h: {extract_head_if(any_tl, ht) == Some{z} : Maybe<&2, IntLib.Integer>}) ->
    {maybe_sum_ints(collect_distinct_step(True{}, ht, collect_distinct_ints(p, tt, tm))) ==
     Some{z} : Maybe<&2, IntLib.Integer>}:
  match any_tl:
    case True{}:
      none_eq_some_absurd(IntLib.Integer, z, h,
        {maybe_sum_ints(collect_distinct_step(True{}, ht, collect_distinct_ints(p, tt, tm))) ==
         Some{z} : Maybe<&2, IntLib.Integer>})
    case False{}:
      %Equal.sym(FinLib.Vec(Bool, p), tm, vec_false(p), vec_any_true_false_eq(p, tm, hany)) :
        {maybe_sum_ints(collect_distinct_step(True{}, ht, collect_distinct_ints(p, tt, _))) ==
         Some{z} : Maybe<&2, IntLib.Integer>}
      coerce_agrees_head_empty(p, ht, tt, z, h)

def coerce_agrees_head_wrap(+p: Nat, +ht: IntTag, +tt: FinLib.Vec(IntTag, p),
    +tm: FinLib.Vec(Bool, p), +z: IntLib.Integer, +any_tl: Bool,
    +hany: {FinLib.vec_any_true(p, tm) == any_tl : Bool},
    h: {extract_head_if(FinLib.vec_any_true(p, tm), ht) == Some{z} :
        Maybe<&2, IntLib.Integer>}) ->
    {maybe_sum_ints(collect_distinct_step(True{}, ht, collect_distinct_ints(p, tt, tm))) ==
     Some{z} : Maybe<&2, IntLib.Integer>}:
  +h2: {extract_head_if(any_tl, ht) == Some{z} : Maybe<&2, IntLib.Integer>} =
    %hany : {extract_head_if(_, ht) == Some{z} : Maybe<&2, IntLib.Integer>}
    h
  coerce_agrees_head(any_tl, p, ht, tt, tm, z, hany, h2)

# Coercion agrees with strict singleton extraction on its entire defined domain.
# [proof->req~behavioral-integer-coercion~1]
def coerce_agrees_with_extract(+nu: Nat, +tags: FinLib.Vec(IntTag, nu),
    +mask: FinLib.Vec(Bool, nu), +z: IntLib.Integer,
    h: {extract_int_strict(nu, tags, mask) == Some{z} : Maybe<&2, IntLib.Integer>}) ->
    {coerce_int_set(nu, tags, mask) == Some{z} : Maybe<&2, IntLib.Integer>}:
  match nu:
    case 0n:
      none_eq_some_absurd(IntLib.Integer, z, h,
        {coerce_int_set(0n, tags, mask) == Some{z} : Maybe<&2, IntLib.Integer>})
    case 1n+p:
      match tags mask:
        case FinLib.Cell{ht, tt} FinLib.Cell{hm, tm}:
          match hm:
            case False{}: coerce_agrees_with_extract(p, tt, tm, z, h)
            case True{}:
              coerce_agrees_head_wrap(p, ht, tt, tm, z, FinLib.vec_any_true(p, tm), {==}, h)

# ---------------------------------------------------------------------------
# Unbounded partial arithmetic (Clafer/Behavioral/Arithmetic.lean)
# ---------------------------------------------------------------------------

# [impl->req~behavioral-integer-arithmetic~1]
def apply_bin(+op: BinOp, +a: IntLib.Integer, +b: IntLib.Integer) -> Maybe<&2, IntLib.Integer>:
  match op:
    case BAdd{}: Some{IntLib.int_add(a, b)}
    case BSub{}: Some{IntLib.int_sub(a, b)}
    case BMul{}: Some{IntLib.int_mul(a, b)}
    case BDiv{}: IntLib.int_tdiv(a, b)
    case BRem{}: IntLib.int_tmod(a, b)

# [impl->req~behavioral-integer-arithmetic~1]
def eval_bin(+op: BinOp, +ma: Maybe<&2, IntLib.Integer>,
    +mb: Maybe<&2, IntLib.Integer>) -> Maybe<&2, IntLib.Integer>:
  match ma:
    case None{}: None{}
    case Some{a}:
      match mb:
        case None{}: None{}
        case Some{b}: apply_bin(op, a, b)

# [impl->req~behavioral-integer-arithmetic~1]
def eval_neg(+ma: Maybe<&2, IntLib.Integer>) -> Maybe<&2, IntLib.Integer>:
  match ma:
    case None{}: None{}
    case Some{a}: Some{IntLib.int_neg(a)}

# [proof->req~behavioral-integer-arithmetic~1]
def divide_zero_none(+a: IntLib.Integer) ->
    {apply_bin(BDiv{}, a, int_zero()) == None{} : Maybe<&2, IntLib.Integer>}:
  IntLib.int_tdiv_zero(a)

# [proof->req~behavioral-integer-arithmetic~1]
def rem_zero_none(+a: IntLib.Integer) ->
    {apply_bin(BRem{}, a, int_zero()) == None{} : Maybe<&2, IntLib.Integer>}:
  IntLib.int_tmod_zero(a)

# [proof->req~behavioral-integer-arithmetic~1]
def add_unbounded_defined(+a: IntLib.Integer, +b: IntLib.Integer) ->
    {apply_bin(BAdd{}, a, b) == Some{IntLib.int_add(a, b)} : Maybe<&2, IntLib.Integer>}:
  {==}

# [proof->req~behavioral-integer-arithmetic~1]
def mul_unbounded_defined(+a: IntLib.Integer, +b: IntLib.Integer) ->
    {apply_bin(BMul{}, a, b) == Some{IntLib.int_mul(a, b)} : Maybe<&2, IntLib.Integer>}:
  {==}

# [proof->req~behavioral-integer-arithmetic~1]
def eval_bin_missing_left(+op: BinOp, +mb: Maybe<&2, IntLib.Integer>) ->
    {eval_bin(op, None{}, mb) == None{} : Maybe<&2, IntLib.Integer>}:
  {==}

# [proof->req~behavioral-integer-arithmetic~1]
def eval_bin_missing_right(+op: BinOp, +ma: Maybe<&2, IntLib.Integer>) ->
    {eval_bin(op, ma, None{}) == None{} : Maybe<&2, IntLib.Integer>}:
  match ma:
    case None{}: {==}
    case Some{_}: {==}

# ---------------------------------------------------------------------------
# Universal Euclidean identity for Nat.divmod and signed Int.tdiv / Int.tmod
# ---------------------------------------------------------------------------

def divmod_go_step_zero(+np: Nat, +d: Nat, +r: Nat,
    ih: {Nat.add(
           Nat.mul(Nat.div.go(Nat.divmod.go(np, r, 1n+d, 0n)), 1n+Nat.add(r, 0n)),
           Nat.mod.go(Nat.divmod.go(np, r, 1n+d, 0n))) ==
         Nat.add(Nat.add(Nat.mul(1n+d, 1n+Nat.add(r, 0n)), 0n), np) : Nat}) ->
    {Nat.add(
       Nat.mul(Nat.div.go(Nat.divmod.go(np, r, 1n+d, 0n)), 1n+r),
       Nat.mod.go(Nat.divmod.go(np, r, 1n+d, 0n))) ==
     Nat.add(Nat.add(Nat.mul(d, 1n+r), r), 1n+np) : Nat}:
  +q: Nat = Nat.div.go(Nat.divmod.go(np, r, 1n+d, 0n))
  +rem: Nat = Nat.mod.go(Nat.divmod.go(np, r, 1n+d, 0n))
  %Equal.sym(Nat, Nat.add(Nat.add(Nat.mul(d, 1n+r), r), 1n+np),
     1n+Nat.add(Nat.add(Nat.mul(d, 1n+r), r), np),
     NatLib.add_succ_r(Nat.add(Nat.mul(d, 1n+r), r), np)) :
    {Nat.add(Nat.mul(q, 1n+r), rem) == _ : Nat}
  %NatLib.add_comm(r, Nat.mul(d, 1n+r)) :
    {Nat.add(Nat.mul(q, 1n+r), rem) == 1n+Nat.add(_, np) : Nat}
  %NatLib.add_zero_r(Nat.add(1n+r, Nat.mul(d, 1n+r))) :
    {Nat.add(Nat.mul(q, 1n+r), rem) == Nat.add(_, np) : Nat}
  %NatLib.add_zero_r(r) :
    {Nat.add(Nat.mul(q, 1n+_), rem) ==
     Nat.add(Nat.add(Nat.mul(1n+d, 1n+_), 0n), np) : Nat}
  ih

def divmod_go_step_succ(+np: Nat, +mp: Nat, +d: Nat, +r: Nat,
    ih: {Nat.add(
           Nat.mul(Nat.div.go(Nat.divmod.go(np, mp, d, 1n+r)), 1n+Nat.add(mp, 1n+r)),
           Nat.mod.go(Nat.divmod.go(np, mp, d, 1n+r))) ==
         Nat.add(Nat.add(Nat.mul(d, 1n+Nat.add(mp, 1n+r)), 1n+r), np) : Nat}) ->
    {Nat.add(
       Nat.mul(Nat.div.go(Nat.divmod.go(np, mp, d, 1n+r)), 1n+(1n+Nat.add(mp, r))),
       Nat.mod.go(Nat.divmod.go(np, mp, d, 1n+r))) ==
     Nat.add(Nat.add(Nat.mul(d, 1n+(1n+Nat.add(mp, r))), r), 1n+np) : Nat}:
  +q: Nat = Nat.div.go(Nat.divmod.go(np, mp, d, 1n+r))
  +rem: Nat = Nat.mod.go(Nat.divmod.go(np, mp, d, 1n+r))
  +b: Nat = 1n+(1n+Nat.add(mp, r))
  %Equal.sym(Nat, Nat.add(Nat.add(Nat.mul(d, b), r), 1n+np),
     1n+Nat.add(Nat.add(Nat.mul(d, b), r), np),
     NatLib.add_succ_r(Nat.add(Nat.mul(d, b), r), np)) :
    {Nat.add(Nat.mul(q, b), rem) == _ : Nat}
  %NatLib.add_succ_r(Nat.mul(d, b), r) :
    {Nat.add(Nat.mul(q, b), rem) == Nat.add(_, np) : Nat}
  %NatLib.add_succ_r(mp, r) :
    {Nat.add(Nat.mul(q, 1n+_), rem) ==
     Nat.add(Nat.add(Nat.mul(d, 1n+_), 1n+r), np) : Nat}
  ih

def nat_divmod_go_spec(+n: Nat, +m: Nat, +d: Nat, +r: Nat) ->
    {Nat.add(
       Nat.mul(Nat.div.go(Nat.divmod.go(n, m, d, r)), 1n+Nat.add(m, r)),
       Nat.mod.go(Nat.divmod.go(n, m, d, r))) ==
     Nat.add(Nat.add(Nat.mul(d, 1n+Nat.add(m, r)), r), n) : Nat}:
  match n:
    case 0n:
      Equal.sym(Nat,
        Nat.add(Nat.add(Nat.mul(d, 1n+Nat.add(m, r)), r), 0n),
        Nat.add(Nat.mul(d, 1n+Nat.add(m, r)), r),
        NatLib.add_zero_r(Nat.add(Nat.mul(d, 1n+Nat.add(m, r)), r)))
    case 1n+np:
      match m:
        case 0n: divmod_go_step_zero(np, d, r, nat_divmod_go_spec(np, r, 1n+d, 0n))
        case 1n+mp: divmod_go_step_succ(np, mp, d, r, nat_divmod_go_spec(np, mp, d, 1n+r))

# [proof->req~behavioral-integer-arithmetic~1]
def nat_div_mod_identity(+a: Nat, +bp: Nat) ->
    {Nat.add(Nat.mul(Nat.div(a, 1n+bp), 1n+bp), Nat.mod(a, 1n+bp)) == a : Nat}:
  %NatLib.add_zero_r(bp) :
    {Nat.add(Nat.mul(Nat.div(a, 1n+bp), 1n+_), Nat.mod(a, 1n+bp)) == a : Nat}
  nat_divmod_go_spec(a, bp, 0n, 0n)

def mul_from_neg_neg(+q: Nat, +bp: Nat) ->
    {IntLib.int_mul(IntLib.from_neg(q), IntLib.Negative{bp}) ==
     IntLib.Nonnegative{Nat.mul(q, 1n+bp)} : IntLib.Integer}:
  match q:
    case 0n: {==}
    case 1n+_: {==}

def mul_from_neg_pos(+q: Nat, +k: Nat) ->
    {IntLib.int_mul(IntLib.from_neg(q), IntLib.Nonnegative{k}) ==
     IntLib.from_neg(Nat.mul(q, k)) : IntLib.Integer}:
  match q:
    case 0n: {==}
    case 1n+_: {==}

def add_from_neg(+x: Nat, +y: Nat) ->
    {IntLib.int_add(IntLib.from_neg(x), IntLib.from_neg(y)) ==
     IntLib.from_neg(Nat.add(x, y)) : IntLib.Integer}:
  match x y:
    case 0n 0n: {==}
    case 0n 1n+_: {==}
    case 1n+xp 0n:
      Equal.cong(Nat, IntLib.Integer, k => IntLib.Negative{k},
        xp, Nat.add(xp, 0n), Equal.sym(Nat, Nat.add(xp, 0n), xp, NatLib.add_zero_r(xp)))
    case 1n+xp 1n+yp:
      Equal.cong(Nat, IntLib.Integer, k => IntLib.Negative{k},
        1n+Nat.add(xp, yp), Nat.add(xp, 1n+yp),
        Equal.sym(Nat, Nat.add(xp, 1n+yp), 1n+Nat.add(xp, yp), NatLib.add_succ_r(xp, yp)))

def tdiv_tmod_pos_neg(+m: Nat, +bp: Nat) ->
    {IntLib.int_add(
       IntLib.int_mul(IntLib.from_neg(Nat.div(m, 1n+bp)), IntLib.Negative{bp}),
       IntLib.Nonnegative{Nat.mod(m, 1n+bp)}) == IntLib.Nonnegative{m} : IntLib.Integer}:
  +q: Nat = Nat.div(m, 1n+bp)
  +r: Nat = Nat.mod(m, 1n+bp)
  %Equal.sym(IntLib.Integer,
     IntLib.int_mul(IntLib.from_neg(q), IntLib.Negative{bp}),
     IntLib.Nonnegative{Nat.mul(q, 1n+bp)}, mul_from_neg_neg(q, bp)) :
    {IntLib.int_add(_, IntLib.Nonnegative{r}) == IntLib.Nonnegative{m} : IntLib.Integer}
  Equal.cong(Nat, IntLib.Integer, x => IntLib.Nonnegative{x},
    Nat.add(Nat.mul(q, 1n+bp), r), m, nat_div_mod_identity(m, bp))

def tdiv_tmod_neg_pos(+mp: Nat, +bp: Nat) ->
    {IntLib.int_add(
       IntLib.int_mul(IntLib.from_neg(Nat.div(1n+mp, 1n+bp)), IntLib.Nonnegative{1n+bp}),
       IntLib.from_neg(Nat.mod(1n+mp, 1n+bp))) == IntLib.Negative{mp} : IntLib.Integer}:
  +q: Nat = Nat.div(1n+mp, 1n+bp)
  +r: Nat = Nat.mod(1n+mp, 1n+bp)
  %Equal.sym(IntLib.Integer,
     IntLib.int_mul(IntLib.from_neg(q), IntLib.Nonnegative{1n+bp}),
     IntLib.from_neg(Nat.mul(q, 1n+bp)), mul_from_neg_pos(q, 1n+bp)) :
    {IntLib.int_add(_, IntLib.from_neg(r)) == IntLib.Negative{mp} : IntLib.Integer}
  %Equal.sym(IntLib.Integer,
     IntLib.int_add(IntLib.from_neg(Nat.mul(q, 1n+bp)), IntLib.from_neg(r)),
     IntLib.from_neg(Nat.add(Nat.mul(q, 1n+bp), r)),
     add_from_neg(Nat.mul(q, 1n+bp), r)) :
    {_ == IntLib.Negative{mp} : IntLib.Integer}
  Equal.cong(Nat, IntLib.Integer, x => IntLib.from_neg(x),
    Nat.add(Nat.mul(q, 1n+bp), r), 1n+mp, nat_div_mod_identity(1n+mp, bp))

def tdiv_tmod_neg_neg(+mp: Nat, +bp: Nat) ->
    {IntLib.int_add(
       IntLib.from_neg(Nat.mul(Nat.div(1n+mp, 1n+bp), 1n+bp)),
       IntLib.from_neg(Nat.mod(1n+mp, 1n+bp))) == IntLib.Negative{mp} : IntLib.Integer}:
  +q: Nat = Nat.div(1n+mp, 1n+bp)
  +r: Nat = Nat.mod(1n+mp, 1n+bp)
  %Equal.sym(IntLib.Integer,
     IntLib.int_add(IntLib.from_neg(Nat.mul(q, 1n+bp)), IntLib.from_neg(r)),
     IntLib.from_neg(Nat.add(Nat.mul(q, 1n+bp), r)),
     add_from_neg(Nat.mul(q, 1n+bp), r)) :
    {_ == IntLib.Negative{mp} : IntLib.Integer}
  Equal.cong(Nat, IntLib.Integer, x => IntLib.from_neg(x),
    Nat.add(Nat.mul(q, 1n+bp), r), 1n+mp, nat_div_mod_identity(1n+mp, bp))

# Universal signed division/remainder identity for every nonzero divisor b:
# (a / b) * b + (a % b) = Some{a} under truncated-toward-zero semantics.
# [proof->req~behavioral-integer-arithmetic~1]
def signed_tdiv_tmod_identity(+a: IntLib.Integer, +b: IntLib.Integer,
    hnz: {int_is_zero(b) == False{} : Bool}) ->
    {eval_bin(BAdd{},
       eval_bin(BMul{}, apply_bin(BDiv{}, a, b), Some{b}),
       apply_bin(BRem{}, a, b)) == Some{a} : Maybe<&2, IntLib.Integer>}:
  match a b:
    case IntLib.Nonnegative{m} IntLib.Nonnegative{0n}:
      Logic.bool_absurd(hnz,
        {None{} == Some{IntLib.Nonnegative{m}} : Maybe<&2, IntLib.Integer>})
    case IntLib.Nonnegative{m} IntLib.Nonnegative{1n+bp}:
      Equal.cong(Nat, Maybe<&2, IntLib.Integer>, x => Some{IntLib.Nonnegative{x}},
        Nat.add(Nat.mul(Nat.div(m, 1n+bp), 1n+bp), Nat.mod(m, 1n+bp)),
        m, nat_div_mod_identity(m, bp))
    case IntLib.Nonnegative{m} IntLib.Negative{bp}:
      Equal.cong(IntLib.Integer, Maybe<&2, IntLib.Integer>, x => Some{x},
        IntLib.int_add(
          IntLib.int_mul(IntLib.from_neg(Nat.div(m, 1n+bp)), IntLib.Negative{bp}),
          IntLib.Nonnegative{Nat.mod(m, 1n+bp)}),
        IntLib.Nonnegative{m}, tdiv_tmod_pos_neg(m, bp))
    case IntLib.Negative{mp} IntLib.Nonnegative{0n}:
      Logic.bool_absurd(hnz,
        {None{} == Some{IntLib.Negative{mp}} : Maybe<&2, IntLib.Integer>})
    case IntLib.Negative{mp} IntLib.Nonnegative{1n+bp}:
      Equal.cong(IntLib.Integer, Maybe<&2, IntLib.Integer>, x => Some{x},
        IntLib.int_add(
          IntLib.int_mul(IntLib.from_neg(Nat.div(1n+mp, 1n+bp)), IntLib.Nonnegative{1n+bp}),
          IntLib.from_neg(Nat.mod(1n+mp, 1n+bp))),
        IntLib.Negative{mp}, tdiv_tmod_neg_pos(mp, bp))
    case IntLib.Negative{mp} IntLib.Negative{bp}:
      Equal.cong(IntLib.Integer, Maybe<&2, IntLib.Integer>, x => Some{x},
        IntLib.int_add(
          IntLib.from_neg(Nat.mul(Nat.div(1n+mp, 1n+bp), 1n+bp)),
          IntLib.from_neg(Nat.mod(1n+mp, 1n+bp))),
        IntLib.Negative{mp}, tdiv_tmod_neg_neg(mp, bp))

def div_some_nonzero(+a: IntLib.Integer, +b: IntLib.Integer, +q: IntLib.Integer,
    hq: {apply_bin(BDiv{}, a, b) == Some{q} : Maybe<&2, IntLib.Integer>}) ->
    {int_is_zero(b) == False{} : Bool}:
  match a b:
    case IntLib.Nonnegative{_} IntLib.Nonnegative{0n}:
      none_eq_some_absurd(IntLib.Integer, q, hq, {True{} == False{} : Bool})
    case IntLib.Nonnegative{_} IntLib.Nonnegative{1n+_}: {==}
    case IntLib.Nonnegative{_} IntLib.Negative{_}: {==}
    case IntLib.Negative{_} IntLib.Nonnegative{0n}:
      none_eq_some_absurd(IntLib.Integer, q, hq, {True{} == False{} : Bool})
    case IntLib.Negative{_} IntLib.Nonnegative{1n+_}: {==}
    case IntLib.Negative{_} IntLib.Negative{_}: {==}

# Direct Lean Arithmetic.division_remainder counterpart: q * b + r = a whenever
# apply_bin(BDiv{}, a, b) == Some{q} and apply_bin(BRem{}, a, b) == Some{r}.
# [proof->req~behavioral-integer-arithmetic~1]
def division_remainder(+a: IntLib.Integer, +b: IntLib.Integer,
    +q: IntLib.Integer, +r: IntLib.Integer,
    +hq: {apply_bin(BDiv{}, a, b) == Some{q} : Maybe<&2, IntLib.Integer>},
    hr: {apply_bin(BRem{}, a, b) == Some{r} : Maybe<&2, IntLib.Integer>}) ->
    {IntLib.int_add(IntLib.int_mul(q, b), r) == a : IntLib.Integer}:
  +hid: {eval_bin(BAdd{},
           eval_bin(BMul{}, apply_bin(BDiv{}, a, b), Some{b}),
           apply_bin(BRem{}, a, b)) == Some{a} : Maybe<&2, IntLib.Integer>} =
    signed_tdiv_tmod_identity(a, b, div_some_nonzero(a, b, q, hq))
  +step1: {eval_bin(BAdd{}, eval_bin(BMul{}, Some{q}, Some{b}),
             apply_bin(BRem{}, a, b)) == Some{a} : Maybe<&2, IntLib.Integer>} =
    %hq : {eval_bin(BAdd{}, eval_bin(BMul{}, _, Some{b}),
             apply_bin(BRem{}, a, b)) == Some{a} : Maybe<&2, IntLib.Integer>}
    hid
  +step2: {Some{IntLib.int_add(IntLib.int_mul(q, b), r)} == Some{a} :
           Maybe<&2, IntLib.Integer>} =
    %hr : {eval_bin(BAdd{}, eval_bin(BMul{}, Some{q}, Some{b}), _) ==
           Some{a} : Maybe<&2, IntLib.Integer>}
    step1
  some_int_inj(IntLib.int_add(IntLib.int_mul(q, b), r), a, step2)

# ---------------------------------------------------------------------------
# Occurrence-indexed aggregates and finite extrema (Clafer/Behavioral/Aggregate.lean)
# ---------------------------------------------------------------------------

def fold_identity(+op: FoldOp) -> IntLib.Integer:
  match op:
    case FSum{}: int_zero()
    case FProd{}: int_one()

def fold_combine(+op: FoldOp, +a: IntLib.Integer, +b: IntLib.Integer) -> IntLib.Integer:
  match op:
    case FSum{}: IntLib.int_add(a, b)
    case FProd{}: IntLib.int_mul(a, b)

def eval_fold_step(+op: FoldOp, +hd: Maybe<&2, IntLib.Integer>,
    +rest: Maybe<&2, IntLib.Integer>) -> Maybe<&2, IntLib.Integer>:
  match hd:
    case None{}: None{}
    case Some{x}:
      match rest:
        case None{}: None{}
        case Some{y}: Some{fold_combine(op, x, y)}

# Explicit sum/product over occurrence-indexed observations: repeated values
# contribute once per occurrence; any missing occurrence invalidates the fold.
# [impl->req~behavioral-integer-aggregates~1]
def eval_fold(+op: FoldOp, +occs: List<&2, Maybe<&2, IntLib.Integer>>) ->
    Maybe<&2, IntLib.Integer>:
  match occs:
    case Nil{}: Some{fold_identity(op)}
    case hd <> tl: eval_fold_step(op, hd, eval_fold(op, tl))

def pick_int(+cond: Bool, +t_val: IntLib.Integer, +f_val: IntLib.Integer) -> IntLib.Integer:
  match cond:
    case True{}: t_val
    case False{}: f_val

# [impl->req~behavioral-integer-aggregates~1]
def extreme_pair(+op: ExtremeOp, +a: IntLib.Integer, +b: IntLib.Integer) -> IntLib.Integer:
  match op:
    case EMin{}: pick_int(IntLib.int_le_bool(a, b), a, b)
    case EMax{}: pick_int(IntLib.int_le_bool(a, b), b, a)

def extreme_int_list_go(+op: ExtremeOp, +xs: List<&2, IntLib.Integer>,
    +acc: IntLib.Integer) -> IntLib.Integer:
  match xs:
    case Nil{}: acc
    case h <> t: extreme_int_list_go(op, t, extreme_pair(op, acc, h))

# [impl->req~behavioral-integer-aggregates~1]
def extreme_int_list(+op: ExtremeOp, +xs: List<&2, IntLib.Integer>) ->
    Maybe<&2, IntLib.Integer>:
  match xs:
    case Nil{}: None{}
    case h <> t: Some{extreme_int_list_go(op, t, h)}

def maybe_extreme_ints(+op: ExtremeOp, mzs: Maybe<&2, List<&2, IntLib.Integer>>) ->
    Maybe<&2, IntLib.Integer>:
  match mzs:
    case None{}: None{}
    case Some{zs}: extreme_int_list(op, zs)

# Scalar extremum value: empty -> None{}, any off-domain member -> None{},
# nonempty finite integer set -> Some{min/max}.
# [impl->req~behavioral-integer-aggregates~1]
def eval_extreme(+op: ExtremeOp, +nu: Nat, +tags: FinLib.Vec(IntTag, nu),
    +mask: FinLib.Vec(Bool, nu)) -> Maybe<&2, IntLib.Integer>:
  maybe_extreme_ints(op, collect_distinct_ints(nu, tags, mask))

def filter_int_head(+hm: Bool, +ht: IntTag, +target: IntLib.Integer) -> Bool:
  match hm:
    case False{}: False{}
    case True{}:
      match ht:
        case TNone{}: False{}
        case TInt{z}: IntLib.int_eq(z, target)

def filter_int_mask(+nu: Nat, +tags: FinLib.Vec(IntTag, nu),
    +mask: FinLib.Vec(Bool, nu), +target: IntLib.Integer) -> FinLib.Vec(Bool, nu):
  match nu:
    case 0n: FinLib.VNil{}
    case 1n+p:
      match tags mask:
        case FinLib.Cell{ht, tt} FinLib.Cell{hm, tm}:
          FinLib.Cell{filter_int_head(hm, ht, target), filter_int_mask(p, tt, tm, target)}

def select_extreme_opt(+nu: Nat, +tags: FinLib.Vec(IntTag, nu),
    +mask: FinLib.Vec(Bool, nu), +mbest: Maybe<&2, IntLib.Integer>) ->
    Maybe<&2, FinLib.Vec(Bool, nu)>:
  match mbest:
    case None{}: Some{vec_false(nu)}
    case Some{best}: Some{filter_int_mask(nu, tags, mask, best)}

def select_extreme_from_list(+op: ExtremeOp, +nu: Nat, +tags: FinLib.Vec(IntTag, nu),
    +mask: FinLib.Vec(Bool, nu), mzs: Maybe<&2, List<&2, IntLib.Integer>>) ->
    Maybe<&2, FinLib.Vec(Bool, nu)>:
  match mzs:
    case None{}: None{}
    case Some{zs}: select_extreme_opt(nu, tags, mask, extreme_int_list(op, zs))

# Collection-level extremum selector matching Lean Aggregate.Extreme.select:
# empty integer set -> Some{empty mask} (distinct from {0}, coerces to Some{0});
# off-domain member -> None{}; nonempty integer set -> Some{extremal mask}.
# [impl->req~behavioral-integer-aggregates~1]
def select_extreme_mask(+op: ExtremeOp, +nu: Nat, +tags: FinLib.Vec(IntTag, nu),
    +mask: FinLib.Vec(Bool, nu)) -> Maybe<&2, FinLib.Vec(Bool, nu)>:
  select_extreme_from_list(op, nu, tags, mask, collect_distinct_ints(nu, tags, mask))

# ---------------------------------------------------------------------------
# Proofs for aggregates and extrema
# ---------------------------------------------------------------------------

# [proof->req~behavioral-integer-aggregates~1]
def fold_empty_sum_zero() ->
    {eval_fold(FSum{}, []) == Some{int_zero()} : Maybe<&2, IntLib.Integer>}:
  {==}

# [proof->req~behavioral-integer-aggregates~1]
def fold_empty_prod_one() ->
    {eval_fold(FProd{}, []) == Some{int_one()} : Maybe<&2, IntLib.Integer>}:
  {==}

# [proof->req~behavioral-integer-aggregates~1]
def extreme_empty_none(+op: ExtremeOp, +nu: Nat, +tags: FinLib.Vec(IntTag, nu)) ->
    {eval_extreme(op, nu, tags, vec_false(nu)) == None{} : Maybe<&2, IntLib.Integer>}:
  Equal.cong(Maybe<&2, List<&2, IntLib.Integer>>, Maybe<&2, IntLib.Integer>,
    mzs => maybe_extreme_ints(op, mzs),
    collect_distinct_ints(nu, tags, vec_false(nu)),
    Some{Nil{}}, collect_distinct_empty(nu, tags))

# [proof->req~behavioral-integer-aggregates~1]
def select_extreme_empty(+op: ExtremeOp, +nu: Nat, +tags: FinLib.Vec(IntTag, nu)) ->
    {select_extreme_mask(op, nu, tags, vec_false(nu)) == Some{vec_false(nu)} :
     Maybe<&2, FinLib.Vec(Bool, nu)>}:
  Equal.cong(Maybe<&2, List<&2, IntLib.Integer>>, Maybe<&2, FinLib.Vec(Bool, nu)>,
    mzs => select_extreme_from_list(op, nu, tags, vec_false(nu), mzs),
    collect_distinct_ints(nu, tags, vec_false(nu)),
    Some{Nil{}}, collect_distinct_empty(nu, tags))

# [proof->req~behavioral-integer-aggregates~1]
def empty_extreme_operand(+op: ExtremeOp, +nu: Nat, +tags: FinLib.Vec(IntTag, nu)) ->
    {coerce_operand(nu, tags, select_extreme_mask(op, nu, tags, vec_false(nu))) ==
     Some{int_zero()} : Maybe<&2, IntLib.Integer>}:
  %Equal.sym(Maybe<&2, FinLib.Vec(Bool, nu)>,
     select_extreme_mask(op, nu, tags, vec_false(nu)), Some{vec_false(nu)},
     select_extreme_empty(op, nu, tags)) :
    {coerce_operand(nu, tags, _) == Some{int_zero()} : Maybe<&2, IntLib.Integer>}
  coerce_empty_zero(nu, tags)
