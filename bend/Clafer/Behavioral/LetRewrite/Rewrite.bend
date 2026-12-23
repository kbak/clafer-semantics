import Base
import ../../../Common/Logic.bend as Logic
import ../../../Common/Nat.bend as NatLib
import ../../../Common/Int.bend as IntLib
import ../../../Common/Fin.bend as FinLib
import ../FormulasIntegers/Integers.bend as Integers

# Data-first formalization of equality-guarded primitive quantifier rewrites
# (`all v : integer | x = v => body(v)` vs. `let` capture) across:
#   - Mode 1: relational set equality (`EqRel{}`)
#   - Mode 2: coerced integer equality (`EqCoerce{}`, `coerce empty = 0`, multi-valued sums)
#   - Mode 3: strict singleton extraction (`EqExtract{}`, empty / multi-valued = undefined)
#   - Guarded conjunction & immediate/eventual transition sugar
#   - Strict D3 `Defined` and signed `Satisfies` in both polarities.
# Canonical Lean reference: Clafer/Behavioral/LetCapture.lean (#434).

# ---------------------------------------------------------------------------
# 1. Core Data types: equality modes, 3-valued strict result, and body forms
# ---------------------------------------------------------------------------

# [impl->req~behavioral-environments~1]
# [impl->req~behavioral-reference-atoms~1]
type EqMode is Data:
  EqRel{}
  EqCoerce{}
  EqExtract{}

# Strict 3-valued evaluation result separating Undefined from Defined False/True.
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

# [impl->req~behavioral-reference-atoms~1]
def res_truth(+r: EvalRes) -> Bool:
  match r:
    case Undefined{}: False{}
    case DefFalse{}: False{}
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

def maybe_bool_to_res(+mb: Maybe<&2, Bool>) -> EvalRes:
  match mb:
    case None{}: Undefined{}
    case Some{b}: bool_to_res(b)

# Strict D3 conjunction: BOTH operands must be defined.
# [impl->req~behavioral-reference-atoms~1]
def res_and(+a: EvalRes, +b: EvalRes) -> EvalRes:
  match a b:
    case Undefined{} _: Undefined{}
    case _ Undefined{}: Undefined{}
    case DefFalse{} _: DefFalse{}
    case DefTrue{} DefFalse{}: DefFalse{}
    case DefTrue{} DefTrue{}: DefTrue{}

# Strict D3 implication: BOTH antecedent and consequent must be defined.
# [impl->req~behavioral-reference-atoms~1]
def res_imp(+a: EvalRes, +b: EvalRes) -> EvalRes:
  match a b:
    case Undefined{} _: Undefined{}
    case _ Undefined{}: Undefined{}
    case DefFalse{} _: DefTrue{}
    case DefTrue{} DefFalse{}: DefFalse{}
    case DefTrue{} DefTrue{}: DefTrue{}

# ---------------------------------------------------------------------------
# 2. Finite set equality and three resolved equality-guard modes
# ---------------------------------------------------------------------------

def mask_eq(+nu: Nat, +a: FinLib.Vec(Bool, nu), +b: FinLib.Vec(Bool, nu)) -> Bool:
  match nu:
    case 0n: True{}
    case 1n+p:
      match a b:
        case FinLib.Cell{ha, ta} FinLib.Cell{hb, tb}:
          Bool.and(Logic.bool_eq(ha, hb), mask_eq(p, ta, tb))

def maybe_int_eq_opt(+a: Maybe<&2, IntLib.Integer>, +b: Maybe<&2, IntLib.Integer>) ->
    Maybe<&2, Bool>:
  match a b:
    case Some{x} Some{y}: Some{IntLib.int_eq(x, y)}
    case _ _: None{}

# Singleton mask matching integer z in `tags`, or empty mask if not present.
def int_singleton_mask(+nu: Nat, +tags: FinLib.Vec(Integers.IntTag, nu),
    +z: IntLib.Integer) -> FinLib.Vec(Bool, nu):
  match nu:
    case 0n: FinLib.VNil{}
    case 1n+p:
      match tags:
        case FinLib.Cell{ht, tt}:
          match ht:
            case Integers.TNone{}: FinLib.Cell{False{}, int_singleton_mask(p, tt, z)}
            case Integers.TInt{tz}:
              FinLib.Cell{IntLib.int_eq(tz, z), int_singleton_mask(p, tt, z)}

def maybe_int_to_mask(+nu: Nat, +tags: FinLib.Vec(Integers.IntTag, nu),
    +mz: Maybe<&2, IntLib.Integer>) -> Maybe<&2, FinLib.Vec(Bool, nu)>:
  match mz:
    case None{}: None{}
    case Some{z}: Some{int_singleton_mask(nu, tags, z)}

# Evaluates the equality guard `x = v` at captured singleton `v_mask`.
# [impl->req~behavioral-environments~1]
# [impl->req~behavioral-reference-atoms~1]
def eval_eq_guard(+mode: EqMode, +nu: Nat, +tags: FinLib.Vec(Integers.IntTag, nu),
    +lhs: FinLib.Vec(Bool, nu), +v_mask: FinLib.Vec(Bool, nu)) -> Maybe<&2, Bool>:
  match mode:
    case EqRel{}: Some{mask_eq(nu, lhs, v_mask)}
    case EqCoerce{}:
      maybe_int_eq_opt(
        Integers.coerce_int_set(nu, tags, lhs),
        Integers.coerce_int_set(nu, tags, v_mask))
    case EqExtract{}:
      maybe_int_eq_opt(
        Integers.extract_int_strict(nu, tags, lhs),
        Integers.extract_int_strict(nu, tags, v_mask))

# ---------------------------------------------------------------------------
# 3. Concrete Data-first body AST and evaluation
# ---------------------------------------------------------------------------

# [impl->req~behavioral-environments~1]
# [impl->req~behavioral-reference-atoms~1]
type BodyForm<-nu: Nat> is Data:
  BTruth{}
  BRelEqLit{+z: IntLib.Integer}
  BNextInc{+parent_ok: Bool, +next_lhs: FinLib.Vec(Bool, nu)}
  BGuardedNextInc{+parent_ok: Bool, +next_lhs: FinLib.Vec(Bool, nu)}
  BEventualPlusTwo{+keep_eq: Bool, +lhs1: FinLib.Vec(Bool, nu), +lhs2: FinLib.Vec(Bool, nu)}
  BDivPos{+num: IntLib.Integer}
  BExtractSelf{}

def eval_next_inc_opt(+next_val: Maybe<&2, IntLib.Integer>,
    +v_val: Maybe<&2, IntLib.Integer>) -> Maybe<&2, Bool>:
  match next_val v_val:
    case Some{nv} Some{vv}:
      Some{IntLib.int_eq(nv, IntLib.int_add(vv, IntLib.one()))}
    case _ _: None{}

def eval_gt_zero_opt(+v_val: Maybe<&2, IntLib.Integer>) -> Maybe<&2, Bool>:
  match v_val:
    case None{}: None{}
    case Some{vv}: Some{IntLib.int_lt_bool(IntLib.zero(), vv)}

def eval_div_pos_quot(+mq: Maybe<&2, IntLib.Integer>) -> Maybe<&2, Bool>:
  match mq:
    case None{}: None{}
    case Some{q}: Some{IntLib.int_lt_bool(IntLib.zero(), q)}

def eval_div_pos_opt(+num: IntLib.Integer, +v_val: Maybe<&2, IntLib.Integer>) ->
    Maybe<&2, Bool>:
  match v_val:
    case None{}: None{}
    case Some{vv}: eval_div_pos_quot(IntLib.int_tdiv(num, vv))

def eval_next_inc_res(+parent_ok: Bool, +nu: Nat, +tags: FinLib.Vec(Integers.IntTag, nu),
    +next_lhs: FinLib.Vec(Bool, nu), +v_mask: FinLib.Vec(Bool, nu)) -> EvalRes:
  match parent_ok:
    case False{}: DefTrue{}
    case True{}:
      maybe_bool_to_res(eval_next_inc_opt(
        Integers.coerce_int_set(nu, tags, next_lhs),
        Integers.coerce_int_set(nu, tags, v_mask)))

def eval_plus_two_bool(+val: Maybe<&2, IntLib.Integer>,
    +v_val: Maybe<&2, IntLib.Integer>) -> Bool:
  match val v_val:
    case Some{nv} Some{vv}:
      IntLib.int_eq(nv, IntLib.int_add(vv, IntLib.of_nat(2n)))
    case _ _: False{}

def stay_cond(+keep_eq: Bool, +nu: Nat, +lhs1: FinLib.Vec(Bool, nu),
    +v_mask: FinLib.Vec(Bool, nu)) -> Bool:
  match keep_eq:
    case False{}: True{}
    case True{}: mask_eq(nu, lhs1, v_mask)

def eval_eventual_plus_two(+nu: Nat, +tags: FinLib.Vec(Integers.IntTag, nu),
    +keep_eq: Bool, +lhs1: FinLib.Vec(Bool, nu), +lhs2: FinLib.Vec(Bool, nu),
    +v_mask: FinLib.Vec(Bool, nu)) -> EvalRes:
  +vv: Maybe<&2, IntLib.Integer> = Integers.coerce_int_set(nu, tags, v_mask)
  +hit1: Bool = eval_plus_two_bool(Integers.coerce_int_set(nu, tags, lhs1), vv)
  +hit2: Bool = eval_plus_two_bool(Integers.coerce_int_set(nu, tags, lhs2), vv)
  +stay1: Bool = stay_cond(keep_eq, nu, lhs1, v_mask)
  bool_to_res(Bool.or(hit1, Bool.and(stay1, hit2)))

# Evaluates a body form under captured set `v_mask`.
# [impl->req~behavioral-environments~1]
# [impl->req~behavioral-reference-atoms~1]
def eval_body(+nu: Nat, +tags: FinLib.Vec(Integers.IntTag, nu),
    +body: BodyForm<nu>, +v_mask: FinLib.Vec(Bool, nu)) -> EvalRes:
  match body:
    case BTruth{}: DefTrue{}
    case BRelEqLit{z}:
      bool_to_res(mask_eq(nu, v_mask, int_singleton_mask(nu, tags, z)))
    case BNextInc{parent_ok, next_lhs}:
      eval_next_inc_res(parent_ok, nu, tags, next_lhs, v_mask)
    case BGuardedNextInc{parent_ok, next_lhs}:
      res_imp(
        maybe_bool_to_res(eval_gt_zero_opt(Integers.coerce_int_set(nu, tags, v_mask))),
        eval_next_inc_res(parent_ok, nu, tags, next_lhs, v_mask))
    case BEventualPlusTwo{keep_eq, lhs1, lhs2}:
      eval_eventual_plus_two(nu, tags, keep_eq, lhs1, lhs2, v_mask)
    case BDivPos{num}:
      maybe_bool_to_res(eval_div_pos_opt(num, Integers.coerce_int_set(nu, tags, v_mask)))
    case BExtractSelf{}:
      +ex: Maybe<&2, IntLib.Integer> = Integers.extract_int_strict(nu, tags, v_mask)
      maybe_bool_to_res(maybe_int_eq_opt(ex, ex))

# ---------------------------------------------------------------------------
# 4. Quantifier (`all v : dom | eq => body`) vs. `let` evaluators
# ---------------------------------------------------------------------------

def eval_quant_member(+mode: EqMode, +nu: Nat, +tags: FinLib.Vec(Integers.IntTag, nu),
    +lhs: FinLib.Vec(Bool, nu), +body: BodyForm<nu>,
    +u: FinLib.At(nu)) -> EvalRes:
  +vm: FinLib.Vec(Bool, nu) = Integers.singleton_mask(nu, u)
  res_imp(maybe_bool_to_res(eval_eq_guard(mode, nu, tags, lhs, vm)),
          eval_body(nu, tags, body, vm))

# Strict D3 universal quantifier over a list of domain objects `objs`.
# [impl->req~behavioral-environments~1]
# [impl->req~behavioral-reference-atoms~1]
def eval_quant_list(+mode: EqMode, +nu: Nat, +tags: FinLib.Vec(Integers.IntTag, nu),
    +lhs: FinLib.Vec(Bool, nu), +body: BodyForm<nu>,
    +objs: List<&2, FinLib.At(nu)>) -> EvalRes:
  match objs:
    case Nil{}: DefTrue{}
    case u <> rest:
      res_and(
        eval_quant_member(mode, nu, tags, lhs, body, u),
        eval_quant_list(mode, nu, tags, lhs, body, rest))

# Bare `let v = lhs in body(v)`.
# [impl->req~behavioral-environments~1]
def eval_let_bare(+nu: Nat, +tags: FinLib.Vec(Integers.IntTag, nu),
    +lhs: FinLib.Vec(Bool, nu), +body: BodyForm<nu>) -> EvalRes:
  eval_body(nu, tags, body, lhs)

# Inhabited-guarded `some lhs => let v = lhs in body(v)` (strict D3 implication).
# [impl->req~behavioral-environments~1]
# [impl->req~behavioral-reference-atoms~1]
def eval_some_let(+nu: Nat, +tags: FinLib.Vec(Integers.IntTag, nu),
    +lhs: FinLib.Vec(Bool, nu), +body: BodyForm<nu>) -> EvalRes:
  res_imp(bool_to_res(FinLib.vec_any_true(nu, lhs)), eval_body(nu, tags, body, lhs))

def eval_maybe_body(+nu: Nat, +tags: FinLib.Vec(Integers.IntTag, nu),
    +body: BodyForm<nu>, +mm: Maybe<&2, FinLib.Vec(Bool, nu)>) -> EvalRes:
  match mm:
    case None{}: Undefined{}
    case Some{m}: eval_body(nu, tags, body, m)

# Coerced capture `let v = .integer (.coerce lhs) in body(v)`.
# [impl->req~behavioral-integer-coercion~1]
def eval_let_coerce(+nu: Nat, +tags: FinLib.Vec(Integers.IntTag, nu),
    +lhs: FinLib.Vec(Bool, nu), +body: BodyForm<nu>) -> EvalRes:
  eval_maybe_body(nu, tags, body,
    maybe_int_to_mask(nu, tags, Integers.coerce_int_set(nu, tags, lhs)))

# Strict-extraction capture `let v = .integer (.extract lhs) in body(v)`.
# [impl->req~behavioral-reference-atoms~1]
def eval_let_extract(+nu: Nat, +tags: FinLib.Vec(Integers.IntTag, nu),
    +lhs: FinLib.Vec(Bool, nu), +body: BodyForm<nu>) -> EvalRes:
  eval_maybe_body(nu, tags, body,
    maybe_int_to_mask(nu, tags, Integers.extract_int_strict(nu, tags, lhs)))

# Inhabited-guarded strict extraction `some lhs => let v = .integer (.extract lhs) in body(v)`.
def eval_some_let_extract(+nu: Nat, +tags: FinLib.Vec(Integers.IntTag, nu),
    +lhs: FinLib.Vec(Bool, nu), +body: BodyForm<nu>) -> EvalRes:
  res_imp(bool_to_res(FinLib.vec_any_true(nu, lhs)),
          eval_let_extract(nu, tags, lhs, body))

# ---------------------------------------------------------------------------
# 5. Soundness precondition predicates for safe compiler rewriting
# ---------------------------------------------------------------------------

def all_body_defined_list(+nu: Nat, +tags: FinLib.Vec(Integers.IntTag, nu),
    +body: BodyForm<nu>, +objs: List<&2, FinLib.At(nu)>) -> Bool:
  match objs:
    case Nil{}: True{}
    case u <> rest:
      Bool.and(
        res_defined(eval_body(nu, tags, body, Integers.singleton_mask(nu, u))),
        all_body_defined_list(nu, tags, body, rest))

def is_some_int(m: Maybe<&2, IntLib.Integer>) -> Bool:
  match m:
    case None{}: False{}
    case Some{_}: True{}

def is_singleton_int(+nu: Nat, +tags: FinLib.Vec(Integers.IntTag, nu),
    +m: FinLib.Vec(Bool, nu)) -> Bool:
  is_some_int(Integers.extract_int_strict(nu, tags, m))

def mask_in_objs(+nu: Nat, +m: FinLib.Vec(Bool, nu),
    +objs: List<&2, FinLib.At(nu)>) -> Bool:
  match objs:
    case Nil{}: False{}
    case u <> rest:
      Bool.or(mask_eq(nu, m, Integers.singleton_mask(nu, u)), mask_in_objs(nu, m, rest))

# Sufficient safe rewrite check for bare `let v = lhs in body(v)` under `EqRel{}`:
# requires `lhs` to be a singleton integer in `objs` AND universal definedness
# of `body` across `objs`.
# [impl->req~behavioral-environments~1]
# [impl->req~behavioral-reference-atoms~1]
def can_rewrite_rel_to_let(+nu: Nat, +tags: FinLib.Vec(Integers.IntTag, nu),
    +objs: List<&2, FinLib.At(nu)>, +lhs: FinLib.Vec(Bool, nu),
    +body: BodyForm<nu>) -> Bool:
  Bool.and(is_singleton_int(nu, tags, lhs),
    Bool.and(mask_in_objs(nu, lhs, objs), all_body_defined_list(nu, tags, body, objs)))

# ---------------------------------------------------------------------------
# 6. Kernel-checked BendTT algebraic laws
# ---------------------------------------------------------------------------

# [proof->req~behavioral-reference-atoms~1]
def undefined_satisfies_neither(+sign: Bool) ->
    {res_satisfies(sign, Undefined{}) == False{} : Bool}:
  {==}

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
def res_and_deftrue_l(+r: EvalRes) -> {res_and(DefTrue{}, r) == r : EvalRes}:
  match r:
    case Undefined{}: {==}
    case DefFalse{}: {==}
    case DefTrue{}: {==}

# [proof->req~behavioral-reference-atoms~1]
def res_and_deftrue_r(+r: EvalRes) -> {res_and(r, DefTrue{}) == r : EvalRes}:
  match r:
    case Undefined{}: {==}
    case DefFalse{}: {==}
    case DefTrue{}: {==}

# [proof->req~behavioral-environments~1]
def mask_eq_refl(+nu: Nat, +a: FinLib.Vec(Bool, nu)) ->
    {mask_eq(nu, a, a) == True{} : Bool}:
  match nu:
    case 0n: {==}
    case 1n+p:
      match a:
        case FinLib.Cell{ha, ta}:
          %Equal.sym(Bool, Logic.bool_eq(ha, ha), True{}, Logic.bool_eq_refl(ha)) :
            {Bool.and(_, mask_eq(p, ta, ta)) == True{} : Bool}
          mask_eq_refl(p, ta)

# [proof->req~behavioral-environments~1]
def mask_eq_sound(+nu: Nat, +a: FinLib.Vec(Bool, nu), +b: FinLib.Vec(Bool, nu),
    +h: {mask_eq(nu, a, b) == True{} : Bool}) -> {a == b : FinLib.Vec(Bool, nu)}:
  match nu:
    case 0n:
      match a b:
        case FinLib.VNil{} FinLib.VNil{}: {==}
    case 1n+p:
      match a b:
        case FinLib.Cell{ha, ta} FinLib.Cell{hb, tb}:
          +h1: {Logic.bool_eq(ha, hb) == True{} : Bool} =
            Logic.and_left(Logic.bool_eq(ha, hb), mask_eq(p, ta, tb), h)
          +h2: {mask_eq(p, ta, tb) == True{} : Bool} =
            Logic.and_right(Logic.bool_eq(ha, hb), mask_eq(p, ta, tb), h)
          +eh: {ha == hb : Bool} = Logic.bool_eq_sound(ha, hb, h1)
          +et: {ta == tb : FinLib.Vec(Bool, p)} = mask_eq_sound(p, ta, tb, h2)
          %eh :
            {FinLib.Cell{ha, ta} == FinLib.Cell{_, tb} : FinLib.Vec(Bool, 1n+p)}
          Equal.cong(FinLib.Vec(Bool, p), FinLib.Vec(Bool, 1n+p),
            t => FinLib.Cell{ha, t}, ta, tb, et)

# [proof->req~behavioral-reference-atoms~1]
def parent_cancel_next_deftrue(+nu: Nat, +tags: FinLib.Vec(Integers.IntTag, nu),
    +next_lhs: FinLib.Vec(Bool, nu), +v_mask: FinLib.Vec(Bool, nu)) ->
    {eval_body(nu, tags, BNextInc{False{}, next_lhs}, v_mask) == DefTrue{} : EvalRes}:
  {==}

def extract_empty_none_vec(+nu: Nat, +tags: FinLib.Vec(Integers.IntTag, nu)) ->
    {Integers.extract_int_strict(nu, tags, Integers.vec_false(nu)) == None{} :
     Maybe<&2, IntLib.Integer>}:
  match nu:
    case 0n: {==}
    case 1n+p:
      match tags:
        case FinLib.Cell{_, tt}: extract_empty_none_vec(p, tt)

# [proof->req~behavioral-reference-atoms~1]
def extract_empty_eq_none(+nu: Nat, +tags: FinLib.Vec(Integers.IntTag, nu),
    +v_mask: FinLib.Vec(Bool, nu)) ->
    {eval_eq_guard(EqExtract{}, nu, tags, Integers.vec_false(nu), v_mask) == None{} :
     Maybe<&2, Bool>}:
  Equal.cong(Maybe<&2, IntLib.Integer>, Maybe<&2, Bool>,
    m => maybe_int_eq_opt(m, Integers.extract_int_strict(nu, tags, v_mask)),
    Integers.extract_int_strict(nu, tags, Integers.vec_false(nu)),
    None{},
    extract_empty_none_vec(nu, tags))

# [proof->req~behavioral-integer-coercion~1]
def coerce_empty_eq_zero(+nu: Nat, +tags: FinLib.Vec(Integers.IntTag, nu),
    +u: FinLib.At(nu),
    ht: {FinLib.get(Integers.IntTag, nu, tags, u) == Integers.TInt{IntLib.zero()} :
         Integers.IntTag}) ->
    {eval_eq_guard(EqCoerce{}, nu, tags, Integers.vec_false(nu),
       Integers.singleton_mask(nu, u)) == Some{True{}} : Maybe<&2, Bool>}:
  +h0: {Integers.coerce_int_set(nu, tags, Integers.vec_false(nu)) ==
        Some{IntLib.zero()} : Maybe<&2, IntLib.Integer>} =
    Integers.coerce_empty_zero(nu, tags)
  +h1: {Integers.coerce_int_set(nu, tags, Integers.singleton_mask(nu, u)) ==
        Some{IntLib.zero()} : Maybe<&2, IntLib.Integer>} =
    Integers.coerce_singleton(nu, tags, u, IntLib.zero(), ht)
  %Equal.sym(Maybe<&2, IntLib.Integer>,
     Integers.coerce_int_set(nu, tags, Integers.vec_false(nu)), Some{IntLib.zero()}, h0) :
    {maybe_int_eq_opt(_, Integers.coerce_int_set(nu, tags, Integers.singleton_mask(nu, u))) ==
     Some{True{}} : Maybe<&2, Bool>}
  %Equal.sym(Maybe<&2, IntLib.Integer>,
     Integers.coerce_int_set(nu, tags, Integers.singleton_mask(nu, u)), Some{IntLib.zero()}, h1) :
    {maybe_int_eq_opt(Some{IntLib.zero()}, _) == Some{True{}} : Maybe<&2, Bool>}
  {==}

def res_imp_true_id(+b: EvalRes) -> {res_imp(DefTrue{}, b) == b : EvalRes}:
  match b:
    case Undefined{}: {==}
    case DefFalse{}: {==}
    case DefTrue{}: {==}

def res_imp_false_def(+b: EvalRes, hdef: {res_defined(b) == True{} : Bool}) ->
    {res_imp(DefFalse{}, b) == DefTrue{} : EvalRes}:
  match b:
    case Undefined{}: Logic.false_eq_true_absurd(hdef, {Undefined{} == DefTrue{} : EvalRes})
    case DefFalse{}: {==}
    case DefTrue{}: {==}

# Helper for `quant_member` when `eval_eq_guard` returns `Some{True{}}`.
def member_of_eq_true(+mode: EqMode, +nu: Nat, +tags: FinLib.Vec(Integers.IntTag, nu),
    +lhs: FinLib.Vec(Bool, nu), +body: BodyForm<nu>, +u: FinLib.At(nu),
    heq: {eval_eq_guard(mode, nu, tags, lhs, Integers.singleton_mask(nu, u)) ==
          Some{True{}} : Maybe<&2, Bool>}) ->
    {eval_quant_member(mode, nu, tags, lhs, body, u) ==
     eval_body(nu, tags, body, Integers.singleton_mask(nu, u)) : EvalRes}:
  +b: EvalRes = eval_body(nu, tags, body, Integers.singleton_mask(nu, u))
  %Equal.sym(Maybe<&2, Bool>,
     eval_eq_guard(mode, nu, tags, lhs, Integers.singleton_mask(nu, u)), Some{True{}}, heq) :
    {res_imp(maybe_bool_to_res(_), b) == b : EvalRes}
  res_imp_true_id(b)

# Helper for `quant_member` when `eval_eq_guard` returns `Some{False{}}` and body is defined.
def member_of_eq_false_defined(+mode: EqMode, +nu: Nat, +tags: FinLib.Vec(Integers.IntTag, nu),
    +lhs: FinLib.Vec(Bool, nu), +body: BodyForm<nu>, +u: FinLib.At(nu),
    heq: {eval_eq_guard(mode, nu, tags, lhs, Integers.singleton_mask(nu, u)) ==
          Some{False{}} : Maybe<&2, Bool>},
    hdef: {res_defined(eval_body(nu, tags, body, Integers.singleton_mask(nu, u))) ==
           True{} : Bool}) ->
    {eval_quant_member(mode, nu, tags, lhs, body, u) == DefTrue{} : EvalRes}:
  +b: EvalRes = eval_body(nu, tags, body, Integers.singleton_mask(nu, u))
  %Equal.sym(Maybe<&2, Bool>,
     eval_eq_guard(mode, nu, tags, lhs, Integers.singleton_mask(nu, u)), Some{False{}}, heq) :
    {res_imp(maybe_bool_to_res(_), b) == DefTrue{} : EvalRes}
  res_imp_false_def(b, hdef)

# [proof->req~behavioral-reference-atoms~1]
def quant_defined_implies_head_body_defined(+mode: EqMode, +nu: Nat,
    +tags: FinLib.Vec(Integers.IntTag, nu), +lhs: FinLib.Vec(Bool, nu),
    +body: BodyForm<nu>, +u: FinLib.At(nu), +rest: List<&2, FinLib.At(nu)>,
    hqdef: {res_defined(eval_quant_list(mode, nu, tags, lhs, body, u <> rest)) ==
            True{} : Bool}) ->
    {res_defined(eval_body(nu, tags, body, Integers.singleton_mask(nu, u))) == True{} : Bool}:
  +m: EvalRes = eval_quant_member(mode, nu, tags, lhs, body, u)
  +r: EvalRes = eval_quant_list(mode, nu, tags, lhs, body, rest)
  +hmr: {Bool.and(res_defined(m), res_defined(r)) == True{} : Bool} =
    Equal.trans(Bool,
      Bool.and(res_defined(m), res_defined(r)),
      res_defined(res_and(m, r)),
      True{},
      Equal.sym(Bool, res_defined(res_and(m, r)),
        Bool.and(res_defined(m), res_defined(r)),
        res_and_defined_iff(m, r)),
      hqdef)
  +hm: {res_defined(m) == True{} : Bool} =
    Logic.and_left(res_defined(m), res_defined(r), hmr)
  +eqr: EvalRes = maybe_bool_to_res(eval_eq_guard(mode, nu, tags, lhs, Integers.singleton_mask(nu, u)))
  +br: EvalRes = eval_body(nu, tags, body, Integers.singleton_mask(nu, u))
  +heqb: {Bool.and(res_defined(eqr), res_defined(br)) == True{} : Bool} =
    Equal.trans(Bool,
      Bool.and(res_defined(eqr), res_defined(br)),
      res_defined(res_imp(eqr, br)),
      True{},
      Equal.sym(Bool, res_defined(res_imp(eqr, br)),
        Bool.and(res_defined(eqr), res_defined(br)),
        res_imp_defined_iff(eqr, br)),
      hm)
  Logic.and_right(res_defined(eqr), res_defined(br), heqb)

# [proof->req~behavioral-environments~1]
# [proof->req~behavioral-reference-atoms~1]
def quant_head_match_tail_vacuous(+mode: EqMode, +nu: Nat,
    +tags: FinLib.Vec(Integers.IntTag, nu), +lhs: FinLib.Vec(Bool, nu),
    +body: BodyForm<nu>, +u: FinLib.At(nu), +rest: List<&2, FinLib.At(nu)>,
    heq: {eval_eq_guard(mode, nu, tags, lhs, Integers.singleton_mask(nu, u)) ==
          Some{True{}} : Maybe<&2, Bool>},
    htail: {eval_quant_list(mode, nu, tags, lhs, body, rest) == DefTrue{} : EvalRes}) ->
    {eval_quant_list(mode, nu, tags, lhs, body, u <> rest) ==
     eval_body(nu, tags, body, Integers.singleton_mask(nu, u)) : EvalRes}:
  +hm: {eval_quant_member(mode, nu, tags, lhs, body, u) ==
        eval_body(nu, tags, body, Integers.singleton_mask(nu, u)) : EvalRes} =
    member_of_eq_true(mode, nu, tags, lhs, body, u, heq)
  +b: EvalRes = eval_body(nu, tags, body, Integers.singleton_mask(nu, u))
  %Equal.sym(EvalRes, eval_quant_member(mode, nu, tags, lhs, body, u), b, hm) :
    {res_and(_, eval_quant_list(mode, nu, tags, lhs, body, rest)) == b : EvalRes}
  %Equal.sym(EvalRes, eval_quant_list(mode, nu, tags, lhs, body, rest), DefTrue{}, htail) :
    {res_and(b, _) == b : EvalRes}
  res_and_deftrue_r(b)

def extract_nonint_singleton_head(+p: Nat, +ht: Integers.IntTag,
    eht: {ht == Integers.TNone{} : Integers.IntTag}) ->
    {Integers.extract_head_if(FinLib.vec_any_true(p, Integers.vec_false(p)), ht) == None{} :
     Maybe<&2, IntLib.Integer>}:
  %Equal.sym(Bool, FinLib.vec_any_true(p, Integers.vec_false(p)), False{},
     Integers.vec_any_true_vec_false(p)) :
    {Integers.extract_head_if(_, ht) == None{} : Maybe<&2, IntLib.Integer>}
  %Equal.sym(Integers.IntTag, ht, Integers.TNone{}, eht) :
    {Integers.extract_head_if(False{}, _) == None{} : Maybe<&2, IntLib.Integer>}
  {==}

def extract_nonint_singleton(+nu: Nat, +tags: FinLib.Vec(Integers.IntTag, nu),
    +u: FinLib.At(nu),
    ht: {FinLib.get(Integers.IntTag, nu, tags, u) == Integers.TNone{} : Integers.IntTag}) ->
    {Integers.extract_int_strict(nu, tags, Integers.singleton_mask(nu, u)) == None{} :
     Maybe<&2, IntLib.Integer>}:
  match nu:
    case 0n:
      Empty.absurd(
        {Integers.extract_int_strict(0n, tags, Integers.singleton_mask(0n, u)) == None{} :
         Maybe<&2, IntLib.Integer>}, u)
    case 1n+p:
      match tags:
        case FinLib.Cell{hd_t, tl_t}:
          match u:
            case FinLib.ZeroIndex{}: extract_nonint_singleton_head(p, hd_t, ht)
            case FinLib.NextIndex{j}: extract_nonint_singleton(p, tl_t, j, ht)

# [proof->req~behavioral-environments~1]
def can_rewrite_rejects_nonint(+nu: Nat, +tags: FinLib.Vec(Integers.IntTag, nu),
    +objs: List<&2, FinLib.At(nu)>, +u: FinLib.At(nu), +body: BodyForm<nu>,
    ht: {FinLib.get(Integers.IntTag, nu, tags, u) == Integers.TNone{} : Integers.IntTag}) ->
    {can_rewrite_rel_to_let(nu, tags, objs, Integers.singleton_mask(nu, u), body) == False{} :
     Bool}:
  +hex: {Integers.extract_int_strict(nu, tags, Integers.singleton_mask(nu, u)) == None{} :
         Maybe<&2, IntLib.Integer>} =
    extract_nonint_singleton(nu, tags, u, ht)
  +his: {is_singleton_int(nu, tags, Integers.singleton_mask(nu, u)) == False{} : Bool} =
    Equal.cong(Maybe<&2, IntLib.Integer>, Bool, is_some_int,
      Integers.extract_int_strict(nu, tags, Integers.singleton_mask(nu, u)),
      None{}, hex)
  %Equal.sym(Bool, is_singleton_int(nu, tags, Integers.singleton_mask(nu, u)), False{}, his) :
    {Bool.and(_, Bool.and(mask_in_objs(nu, Integers.singleton_mask(nu, u), objs),
       all_body_defined_list(nu, tags, body, objs))) == False{} : Bool}
  {==}
