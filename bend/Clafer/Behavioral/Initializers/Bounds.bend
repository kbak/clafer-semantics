import Base
import ../../../Common/Logic.bend as Logic
import ../../../Common/Nat.bend as NatLib
import ../../../Common/Fin.bend as FinLib
import ../TracesLifetime/Lifetime.bend as Lifetime
import ../TracesLifetime/Past.bend as Past
import ../FormulasIntegers/Environment.bend as Environment
import ../Observation/Primitives.bend as Primitives
import ./Transport.bend as Transport

# Legacy strict initializer rejection, presence-guarded equations, past-based
# birth tests, conservative scalar admission, aggregate-vs-singleton agreement,
# conditional scalarity preservation, and finalref birth-vs-every-live agreement
# (Juodisius et al. §5 Definitions 3–5 / §6.1, T7/T9, #169/#170/#171/#187).
# Canonical Lean references:
#   Clafer/Behavioral/{InitializerLegacy,InitializerCandidate,InitializerPast,
#                      InitializerBounds,InitializerCompatibility,InitializerFinality}.lean.
#
# All types, expressions, and proofs are 100% Data-first (zero closures).

# ---------------------------------------------------------------------------
# 1. Core bitmask, legacy, guarded, singleton, and target-image definitions
# ---------------------------------------------------------------------------

# [impl->req~behavioral-structural-compatibility~1]
type LegacyForm is Data:
  LegacyConst{}
  LegacyDefault{}

# [impl->req~behavioral-structural-compatibility~1]
def legacy_form_eq(+a: LegacyForm, +b: LegacyForm) -> Bool:
  match a b:
    case LegacyConst{} LegacyConst{}: True{}
    case LegacyDefault{} LegacyDefault{}: True{}
    case _ _: False{}

# Historical profile: constant `=` elaborates; `:=` is rejected (None).
# Matches Clafer/Behavioral/InitializerLegacy.lean::elaborate.
# [impl->req~behavioral-structural-compatibility~1]
def legacy_elaborate(+form: LegacyForm) -> Maybe<&2, Bool>:
  match form:
    case LegacyConst{}: Some{True{}}
    case LegacyDefault{}: None{}

# Canonical all-False bitmask (definitionally compatible with Environment.singleton_mask).
# [impl->req~behavioral-reference-atoms~1]
def vec_false(+nu: Nat) -> FinLib.Vec(Bool, nu):
  Lifetime.vec_const(nu, False{})

# [impl->req~behavioral-reference-atoms~1]
def is_empty_mask(+nu: Nat, +m: FinLib.Vec(Bool, nu)) -> Bool:
  Bool.not(FinLib.vec_any_true(nu, m))

# [impl->req~behavioral-reference-atoms~1]
def maybe_mask_eq(+nu: Nat, +rhs: Maybe<&2, FinLib.Vec(Bool, nu)>, +m: FinLib.Vec(Bool, nu)) -> Bool:
  match rhs:
    case None{}: False{}
    case Some{r}: Primitives.mask_eq(nu, m, r)

# Historical strict Boolean guard: None rejects even when heads is empty.
# Matches Clafer/Behavioral/InitializerCandidate.lean::old_constant_rejects_undefined.
# [impl->req~behavioral-structural-compatibility~1]
def legacy_strict_bool(+nu: Nat, +heads: FinLib.Vec(Bool, nu),
    +targets: FinLib.Vec(Bool, nu), +rhs: Maybe<&2, FinLib.Vec(Bool, nu)>) -> Bool:
  match rhs:
    case None{}: False{}
    case Some{r}: Logic.imp_bool(FinLib.vec_any_true(nu, heads), Primitives.mask_eq(nu, targets, r))

# Declaration-level presence guard over head prefix length `m` and codomain `nu`.
# Matches Clafer/Behavioral/InitializerCandidate.lean::Guarded.
# [impl->req~behavioral-structural-compatibility~1]
# [impl->req~behavioral-reference-atoms~1]
def guarded_from(+nu: Nat, +empty: Bool, +targets: FinLib.Vec(Bool, nu),
    +rhs: Maybe<&2, FinLib.Vec(Bool, nu)>) -> Bool:
  match empty:
    case True{}: True{}
    case False{}: maybe_mask_eq(nu, rhs, targets)

def guarded_go(+nu: Nat, +m: Nat, +heads: FinLib.Vec(Bool, m),
    +targets: FinLib.Vec(Bool, nu), +rhs: Maybe<&2, FinLib.Vec(Bool, nu)>) -> Bool:
  guarded_from(nu, is_empty_mask(m, heads), targets, rhs)

# [impl->req~behavioral-structural-compatibility~1]
# [impl->req~behavioral-reference-atoms~1]
def guarded_bool(+nu: Nat, +heads: FinLib.Vec(Bool, nu),
    +targets: FinLib.Vec(Bool, nu), +rhs: Maybe<&2, FinLib.Vec(Bool, nu)>) -> Bool:
  guarded_go(nu, nu, heads, targets, rhs)

def select_mask(+nu: Nat, +c: Bool, +m: FinLib.Vec(Bool, nu)) -> FinLib.Vec(Bool, nu):
  match c:
    case True{}: m
    case False{}: vec_false(nu)

# Distinct target image {head_tgt[h] | heads[h] == True} over prefix length `m`.
# [impl->req~behavioral-initializer-contract~1]
def targets_of_heads_go(+nu: Nat, +m: Nat, +heads: FinLib.Vec(Bool, m),
    +head_tgt: FinLib.Vec(FinLib.At(nu), m)) -> FinLib.Vec(Bool, nu):
  match m:
    case 0n: vec_false(nu)
    case 1n+k:
      match heads head_tgt:
        case FinLib.Cell{hd, th} FinLib.Cell{tgt, tt}:
          Primitives.mask_union(nu, select_mask(nu, hd, Environment.singleton_mask(nu, tgt)),
            targets_of_heads_go(nu, k, th, tt))

# [impl->req~behavioral-initializer-contract~1]
def targets_of_heads(+nu: Nat, +heads: FinLib.Vec(Bool, nu),
    +head_tgt: FinLib.Vec(FinLib.At(nu), nu)) -> FinLib.Vec(Bool, nu):
  targets_of_heads_go(nu, nu, heads, head_tgt)

# Per-head singleton obligation: every active head requires rhs == Some{{head_tgt[h]}}.
# [impl->req~behavioral-initializer-contract~1]
def singletons_go(+nu: Nat, +m: Nat, +heads: FinLib.Vec(Bool, m),
    +head_tgt: FinLib.Vec(FinLib.At(nu), m), +rhs: Maybe<&2, FinLib.Vec(Bool, nu)>) -> Bool:
  match m:
    case 0n: True{}
    case 1n+k:
      match heads head_tgt:
        case FinLib.Cell{hd, th} FinLib.Cell{tgt, tt}:
          Bool.and(Logic.imp_bool(hd, maybe_mask_eq(nu, rhs, Environment.singleton_mask(nu, tgt))),
            singletons_go(nu, k, th, tt, rhs))

# [impl->req~behavioral-initializer-contract~1]
def singletons_bool(+nu: Nat, +heads: FinLib.Vec(Bool, nu),
    +head_tgt: FinLib.Vec(FinLib.At(nu), nu), +rhs: Maybe<&2, FinLib.Vec(Bool, nu)>) -> Bool:
  singletons_go(nu, nu, heads, head_tgt, rhs)

# Subsingleton cardinality predicates on bitmasks and optional bitmasks.
# [impl->req~behavioral-initializer-contract~1]
def card_le_one(+nu: Nat, +m: FinLib.Vec(Bool, nu)) -> Bool:
  NatLib.is_le(FinLib.count_true(nu, m), 1n)

# [impl->req~behavioral-initializer-contract~1]
def maybe_card_le_one(+nu: Nat, +mm: Maybe<&2, FinLib.Vec(Bool, nu)>) -> Bool:
  match mm:
    case None{}: True{}
    case Some{m}: card_le_one(nu, m)

# ---------------------------------------------------------------------------
# 2. Pure-Data SetExpr AST, conservative scalar admission, and evaluator
# ---------------------------------------------------------------------------

# [impl->req~behavioral-initializer-contract~1]
type SetExpr is Data:
  SELeaf{+id: Nat}
  SEEmpty{}
  SEUnion{+a: SetExpr, +b: SetExpr}
  SEInter{+a: SetExpr, +b: SetExpr}
  SEDiff{+a: SetExpr, +b: SetExpr}
  SEChoose{+c_id: Nat, +yes: SetExpr, +no: SetExpr}

# [impl->req~behavioral-initializer-contract~1]
def set_expr_eq(+a: SetExpr, +b: SetExpr) -> Bool:
  match a:
    case SELeaf{i}:
      match b:
        case SELeaf{j}: NatLib.nat_eq(i, j)
        case _: False{}
    case SEEmpty{}:
      match b:
        case SEEmpty{}: True{}
        case _: False{}
    case SEUnion{a1, b1}:
      match b:
        case SEUnion{a2, b2}: Bool.and(set_expr_eq(a1, a2), set_expr_eq(b1, b2))
        case _: False{}
    case SEInter{a1, b1}:
      match b:
        case SEInter{a2, b2}: Bool.and(set_expr_eq(a1, a2), set_expr_eq(b1, b2))
        case _: False{}
    case SEDiff{a1, b1}:
      match b:
        case SEDiff{a2, b2}: Bool.and(set_expr_eq(a1, a2), set_expr_eq(b1, b2))
        case _: False{}
    case SEChoose{c1, y1, n1}:
      match b:
        case SEChoose{c2, y2, n2}:
          Bool.and(NatLib.nat_eq(c1, c2), Bool.and(set_expr_eq(y1, y2), set_expr_eq(n1, n2)))
        case _: False{}

def nth_bool(+xs: List<&2, Bool>, +idx: Nat) -> Bool:
  match xs idx:
    case Nil{} _: False{}
    case h <> _ 0n: h
    case _ <> t 1n+p: nth_bool(t, p)

def nth_maybe(-A: Data, +xs: List<&2, Maybe<&2, A>>, +idx: Nat) -> Maybe<&2, A>:
  match xs idx:
    case Nil{} _: None{}
    case h <> _ 0n: h
    case _ <> t 1n+p: nth_maybe(A, t, p)

# [impl->req~behavioral-initializer-contract~1]
def leaves_sound(+nu: Nat, +leaf_scalar: List<&2, Bool>,
    +leaves: List<&2, Maybe<&2, FinLib.Vec(Bool, nu)>>) -> Bool:
  match leaf_scalar leaves:
    case Nil{} _: True{}
    case _ <> _ Nil{}: True{}
    case s <> ts m <> tm:
      Bool.and(Logic.imp_bool(s, maybe_card_le_one(nu, m)), leaves_sound(nu, ts, tm))

# Conservative compositional scalar admission (InitializerBounds.scalar + choose_scalar).
# [impl->req~behavioral-initializer-contract~1]
def scalar_expr(+leaf_scalar: List<&2, Bool>, +e: SetExpr) -> Bool:
  match e:
    case SELeaf{id}: nth_bool(leaf_scalar, id)
    case SEEmpty{}: True{}
    case SEUnion{a, b}: Bool.and(set_expr_eq(a, b), scalar_expr(leaf_scalar, a))
    case SEInter{a, b}: Bool.or(scalar_expr(leaf_scalar, a), scalar_expr(leaf_scalar, b))
    case SEDiff{a, _}: scalar_expr(leaf_scalar, a)
    case SEChoose{_, yes, no}: Bool.and(scalar_expr(leaf_scalar, yes), scalar_expr(leaf_scalar, no))

# Strict partial bitmask evaluator for SetExpr.
# [impl->req~behavioral-initializer-contract~1]
def eval_set_expr(+nu: Nat, +leaves: List<&2, Maybe<&2, FinLib.Vec(Bool, nu)>>,
    +conds: List<&2, Maybe<&2, Bool>>, +e: SetExpr) -> Maybe<&2, FinLib.Vec(Bool, nu)>:
  match e:
    case SELeaf{id}: nth_maybe(FinLib.Vec(Bool, nu), leaves, id)
    case SEEmpty{}: Some{vec_false(nu)}
    case SEUnion{a, b}:
      Primitives.lift2_mask_bin(nu, Primitives.MUnion{},
        eval_set_expr(nu, leaves, conds, a), eval_set_expr(nu, leaves, conds, b))
    case SEInter{a, b}:
      Primitives.lift2_mask_bin(nu, Primitives.MInter{},
        eval_set_expr(nu, leaves, conds, a), eval_set_expr(nu, leaves, conds, b))
    case SEDiff{a, b}:
      Primitives.lift2_mask_bin(nu, Primitives.MDiff{},
        eval_set_expr(nu, leaves, conds, a), eval_set_expr(nu, leaves, conds, b))
    case SEChoose{c_id, yes, no}:
      Transport.choose_opt(FinLib.Vec(Bool, nu), nth_maybe(Bool, conds, c_id),
        eval_set_expr(nu, leaves, conds, yes), eval_set_expr(nu, leaves, conds, no))

# ---------------------------------------------------------------------------
# 3. Past birth test (InitializerPast.lean) and Finality (InitializerFinality.lean)
# ---------------------------------------------------------------------------

# [impl->req~behavioral-initializer-birth-test~1]
def starts_sig_at(+last: Nat, +loop: FinLib.At(1n+last), +H: Lifetime.Sig(last), +t: Nat) -> Bool:
  match t:
    case 0n: Lifetime.sig_at(last, loop, H, 0n)
    case 1n+p: Bool.and(Lifetime.sig_at(last, loop, H, 1n+p), Bool.not(Lifetime.sig_at(last, loop, H, p)))

# [impl->req~behavioral-initializer-birth-test~1]
def past_birth_test(+last: Nat, +loop: FinLib.At(1n+last),
    +P: Lifetime.Sig(last), +H: Lifetime.Sig(last), +t: Nat) -> Bool:
  Bool.and(Lifetime.sig_at(last, loop, H, t), Bool.not(Past.life_previous(last, loop, P, H, t)))

# [impl->req~behavioral-initializer-birth-test~1]
def guard_encloses_at(+last: Nat, +loop: FinLib.At(1n+last),
    +P: Lifetime.Sig(last), +H: Lifetime.Sig(last), +t: Nat) -> Bool:
  Logic.imp_bool(Lifetime.sig_at(last, loop, H, t), Lifetime.sig_at(last, loop, P, t))

# [impl->req~behavioral-initializer-birth-test~1]
def guard_encloses_pred(+last: Nat, +loop: FinLib.At(1n+last),
    +P: Lifetime.Sig(last), +H: Lifetime.Sig(last), +t: Nat) -> Bool:
  match t:
    case 0n: True{}
    case 1n+p: guard_encloses_at(last, loop, P, H, p)

# [impl->req~behavioral-initializer-birth-test~1]
def guard_encloses_sig(+last: Nat, +P: Lifetime.Sig(last), +H: Lifetime.Sig(last)) -> Bool:
  FinLib.vec_all_true(1n+last, Lifetime.sig_imp(last, H, P))

# [impl->req~behavioral-modifiers~1]
def maybe_fin_eq(+nu: Nat, +a: Maybe<&2, FinLib.At(nu)>, +b: Maybe<&2, FinLib.At(nu)>) -> Bool:
  match a b:
    case None{} None{}: True{}
    case None{} Some{_}: False{}
    case Some{_} None{}: False{}
    case Some{x} Some{y}: FinLib.fin_eq(nu, x, y)

# [impl->req~behavioral-modifiers~1]
def val_at(+nu: Nat, +last: Nat, +loop: FinLib.At(1n+last),
    +val: FinLib.Vec(FinLib.At(nu), 1n+last), +k: Nat) -> FinLib.At(nu):
  FinLib.get(FinLib.At(nu), 1n+last, val, Lifetime.slot_at(last, loop, k))

# [impl->req~behavioral-modifiers~1]
def rhs_fin_at(+nu: Nat, +last: Nat, +loop: FinLib.At(1n+last),
    +rhs: FinLib.Vec(Maybe<&2, FinLib.At(nu)>, 1n+last), +k: Nat) -> Maybe<&2, FinLib.At(nu)>:
  FinLib.get(Maybe<&2, FinLib.At(nu)>, 1n+last, rhs, Lifetime.slot_at(last, loop, k))

# [impl->req~behavioral-modifiers~1]
def eq_at_time(+nu: Nat, +last: Nat, +loop: FinLib.At(1n+last),
    +val: FinLib.Vec(FinLib.At(nu), 1n+last),
    +rhs: FinLib.Vec(Maybe<&2, FinLib.At(nu)>, 1n+last), +k: Nat) -> Bool:
  maybe_fin_eq(nu, rhs_fin_at(nu, last, loop, rhs, k), Some{val_at(nu, last, loop, val, k)})

# [impl->req~behavioral-modifiers~1]
def all_births_eq_upto(+nu: Nat, +last: Nat, +loop: FinLib.At(1n+last), +H: Lifetime.Sig(last),
    +val: FinLib.Vec(FinLib.At(nu), 1n+last),
    +rhs: FinLib.Vec(Maybe<&2, FinLib.At(nu)>, 1n+last), +t: Nat) -> Bool:
  match t:
    case 0n: Logic.imp_bool(starts_sig_at(last, loop, H, 0n), eq_at_time(nu, last, loop, val, rhs, 0n))
    case 1n+p:
      Bool.and(all_births_eq_upto(nu, last, loop, H, val, rhs, p),
        Logic.imp_bool(starts_sig_at(last, loop, H, 1n+p), eq_at_time(nu, last, loop, val, rhs, 1n+p)))

# [impl->req~behavioral-modifiers~1]
def every_live_eq_upto(+nu: Nat, +last: Nat, +loop: FinLib.At(1n+last), +H: Lifetime.Sig(last),
    +val: FinLib.Vec(FinLib.At(nu), 1n+last),
    +rhs: FinLib.Vec(Maybe<&2, FinLib.At(nu)>, 1n+last), +t: Nat) -> Bool:
  match t:
    case 0n: Logic.imp_bool(Lifetime.sig_at(last, loop, H, 0n), eq_at_time(nu, last, loop, val, rhs, 0n))
    case 1n+p:
      Bool.and(every_live_eq_upto(nu, last, loop, H, val, rhs, p),
        Logic.imp_bool(Lifetime.sig_at(last, loop, H, 1n+p), eq_at_time(nu, last, loop, val, rhs, 1n+p)))

# [impl->req~behavioral-modifiers~1]
def finalref_stable_upto(+nu: Nat, +last: Nat, +loop: FinLib.At(1n+last), +H: Lifetime.Sig(last),
    +val: FinLib.Vec(FinLib.At(nu), 1n+last), +t: Nat) -> Bool:
  match t:
    case 0n: True{}
    case 1n+p:
      Bool.and(finalref_stable_upto(nu, last, loop, H, val, p),
        Logic.imp_bool(Bool.and(Lifetime.sig_at(last, loop, H, p), Lifetime.sig_at(last, loop, H, 1n+p)),
          FinLib.fin_eq(nu, val_at(nu, last, loop, val, p), val_at(nu, last, loop, val, 1n+p))))

# [impl->req~behavioral-modifiers~1]
def rhs_stable_upto(+nu: Nat, +last: Nat, +loop: FinLib.At(1n+last), +H: Lifetime.Sig(last),
    +rhs: FinLib.Vec(Maybe<&2, FinLib.At(nu)>, 1n+last), +t: Nat) -> Bool:
  match t:
    case 0n: True{}
    case 1n+p:
      Bool.and(rhs_stable_upto(nu, last, loop, H, rhs, p),
        Logic.imp_bool(Bool.and(Lifetime.sig_at(last, loop, H, p), Lifetime.sig_at(last, loop, H, 1n+p)),
          maybe_fin_eq(nu, rhs_fin_at(nu, last, loop, rhs, p), rhs_fin_at(nu, last, loop, rhs, 1n+p))))

# ---------------------------------------------------------------------------
# 4. Bitmask & cardinality algebra helpers
# ---------------------------------------------------------------------------

def vec_any_true_false(+nu: Nat) -> {FinLib.vec_any_true(nu, vec_false(nu)) == False{} : Bool}:
  match nu:
    case 0n: {==}
    case 1n+p: vec_any_true_false(p)

def is_empty_mask_vec_false(+nu: Nat) -> {is_empty_mask(nu, vec_false(nu)) == True{} : Bool}:
  Equal.cong(Bool, Bool, b => Bool.not(b),
    FinLib.vec_any_true(nu, vec_false(nu)), False{}, vec_any_true_false(nu))

def mask_eq_vec_false_iff_empty(+nu: Nat, +m: FinLib.Vec(Bool, nu)) ->
    {Primitives.mask_eq(nu, m, vec_false(nu)) == is_empty_mask(nu, m) : Bool}:
  match nu:
    case 0n:
      match m:
        case FinLib.VNil{}: {==}
    case 1n+p:
      match m:
        case FinLib.Cell{True{}, _}: {==}
        case FinLib.Cell{False{}, tl}: mask_eq_vec_false_iff_empty(p, tl)

def mask_eq_refl(+nu: Nat, +a: FinLib.Vec(Bool, nu)) -> {Primitives.mask_eq(nu, a, a) == True{} : Bool}:
  match nu:
    case 0n:
      match a:
        case FinLib.VNil{}: {==}
    case 1n+p:
      match a:
        case FinLib.Cell{ha, ta}:
          Logic.and_join(Logic.bool_eq(ha, ha), Primitives.mask_eq(p, ta, ta),
            Logic.bool_eq_refl(ha), mask_eq_refl(p, ta))

def mask_eq_sound(+nu: Nat, +a: FinLib.Vec(Bool, nu), +b: FinLib.Vec(Bool, nu),
    +h: {Primitives.mask_eq(nu, a, b) == True{} : Bool}) -> {a == b : FinLib.Vec(Bool, nu)}:
  match nu:
    case 0n:
      match a b:
        case FinLib.VNil{} FinLib.VNil{}: {==}
    case 1n+p:
      match a b:
        case FinLib.Cell{ha, ta} FinLib.Cell{hb, tb}:
          FinLib.cell_congr(Bool, FinLib.Vec(Bool, p), ha, hb, ta, tb,
            Logic.bool_eq_sound(ha, hb,
              Logic.and_left(Logic.bool_eq(ha, hb), Primitives.mask_eq(p, ta, tb), h)),
            mask_eq_sound(p, ta, tb,
              Logic.and_right(Logic.bool_eq(ha, hb), Primitives.mask_eq(p, ta, tb), h)))

def mask_eq_complete(+nu: Nat, +a: FinLib.Vec(Bool, nu), +b: FinLib.Vec(Bool, nu),
    h: {a == b : FinLib.Vec(Bool, nu)}) -> {Primitives.mask_eq(nu, a, b) == True{} : Bool}:
  %h : {Primitives.mask_eq(nu, a, _) == True{} : Bool}
  mask_eq_refl(nu, a)

def mask_union_false_l(+nu: Nat, +a: FinLib.Vec(Bool, nu)) ->
    {Primitives.mask_union(nu, vec_false(nu), a) == a : FinLib.Vec(Bool, nu)}:
  match nu:
    case 0n:
      match a:
        case FinLib.VNil{}: {==}
    case 1n+p:
      match a:
        case FinLib.Cell{ha, ta}:
          Equal.cong(FinLib.Vec(Bool, p), FinLib.Vec(Bool, 1n+p), t => FinLib.Cell{ha, t},
            Primitives.mask_union(p, vec_false(p), ta), ta, mask_union_false_l(p, ta))

def mask_union_false_r(+nu: Nat, +a: FinLib.Vec(Bool, nu)) ->
    {Primitives.mask_union(nu, a, vec_false(nu)) == a : FinLib.Vec(Bool, nu)}:
  match nu:
    case 0n:
      match a:
        case FinLib.VNil{}: {==}
    case 1n+p:
      match a:
        case FinLib.Cell{ha, ta}:
          FinLib.cell_congr(Bool, FinLib.Vec(Bool, p), Bool.or(ha, False{}), ha,
            Primitives.mask_union(p, ta, vec_false(p)), ta,
            Lifetime.bool_or_false_r(ha), mask_union_false_r(p, ta))

def bool_or_idem(+b: Bool) -> {Bool.or(b, b) == b : Bool}:
  match b:
    case False{}: {==}
    case True{}: {==}

def mask_union_idem(+nu: Nat, +a: FinLib.Vec(Bool, nu)) ->
    {Primitives.mask_union(nu, a, a) == a : FinLib.Vec(Bool, nu)}:
  match nu:
    case 0n:
      match a:
        case FinLib.VNil{}: {==}
    case 1n+p:
      match a:
        case FinLib.Cell{ha, ta}:
          FinLib.cell_congr(Bool, FinLib.Vec(Bool, p), Bool.or(ha, ha), ha,
            Primitives.mask_union(p, ta, ta), ta, bool_or_idem(ha), mask_union_idem(p, ta))

def mask_subset_refl(+nu: Nat, +a: FinLib.Vec(Bool, nu)) ->
    {Primitives.mask_subset(nu, a, a) == True{} : Bool}:
  match nu:
    case 0n:
      match a:
        case FinLib.VNil{}: {==}
    case 1n+p:
      match a:
        case FinLib.Cell{False{}, ta}: mask_subset_refl(p, ta)
        case FinLib.Cell{True{}, ta}: mask_subset_refl(p, ta)

def imp_or_l(+a: Bool, +b: Bool, +c: Bool,
    +h: {Logic.imp_bool(Bool.or(a, b), c) == True{} : Bool}) ->
    {Logic.imp_bool(a, c) == True{} : Bool}:
  match a:
    case False{}: {==}
    case True{}: h

def imp_or_r(+a: Bool, +b: Bool, +c: Bool,
    +h: {Logic.imp_bool(Bool.or(a, b), c) == True{} : Bool}) ->
    {Logic.imp_bool(b, c) == True{} : Bool}:
  match a b:
    case False{} _: h
    case True{} False{}: {==}
    case True{} True{}: h

def mask_subset_union_l(+nu: Nat, +a: FinLib.Vec(Bool, nu), +b: FinLib.Vec(Bool, nu),
    +c: FinLib.Vec(Bool, nu),
    +h: {Primitives.mask_subset(nu, Primitives.mask_union(nu, a, b), c) == True{} : Bool}) ->
    {Primitives.mask_subset(nu, a, c) == True{} : Bool}:
  match nu:
    case 0n: {==}
    case 1n+p:
      match a b c:
        case FinLib.Cell{ha, ta} FinLib.Cell{hb, tb} FinLib.Cell{hc, tc}:
          Logic.and_join(Logic.imp_bool(ha, hc), Primitives.mask_subset(p, ta, tc),
            imp_or_l(ha, hb, hc, Logic.and_left(Logic.imp_bool(Bool.or(ha, hb), hc),
              Primitives.mask_subset(p, Primitives.mask_union(p, ta, tb), tc), h)),
            mask_subset_union_l(p, ta, tb, tc, Logic.and_right(Logic.imp_bool(Bool.or(ha, hb), hc),
              Primitives.mask_subset(p, Primitives.mask_union(p, ta, tb), tc), h)))

def mask_subset_union_r(+nu: Nat, +a: FinLib.Vec(Bool, nu), +b: FinLib.Vec(Bool, nu),
    +c: FinLib.Vec(Bool, nu),
    +h: {Primitives.mask_subset(nu, Primitives.mask_union(nu, a, b), c) == True{} : Bool}) ->
    {Primitives.mask_subset(nu, b, c) == True{} : Bool}:
  match nu:
    case 0n: {==}
    case 1n+p:
      match a b c:
        case FinLib.Cell{ha, ta} FinLib.Cell{hb, tb} FinLib.Cell{hc, tc}:
          Logic.and_join(Logic.imp_bool(hb, hc), Primitives.mask_subset(p, tb, tc),
            imp_or_r(ha, hb, hc, Logic.and_left(Logic.imp_bool(Bool.or(ha, hb), hc),
              Primitives.mask_subset(p, Primitives.mask_union(p, ta, tb), tc), h)),
            mask_subset_union_r(p, ta, tb, tc, Logic.and_right(Logic.imp_bool(Bool.or(ha, hb), hc),
              Primitives.mask_subset(p, Primitives.mask_union(p, ta, tb), tc), h)))

def singleton_subset_false_empty(+nu: Nat, +x: FinLib.At(nu),
    +h: {Primitives.mask_subset(nu, Environment.singleton_mask(nu, x), vec_false(nu)) == True{} : Bool}) ->
    Empty:
  match nu:
    case 0n: x
    case 1n+p:
      match x:
        case FinLib.ZeroIndex{}: Logic.true_eq_false_empty(Equal.sym(Bool, False{}, True{}, h))
        case FinLib.NextIndex{j}: singleton_subset_false_empty(p, j, h)

def singleton_subset_singleton(+nu: Nat, +x: FinLib.At(nu), +y: FinLib.At(nu),
    +h: {Primitives.mask_subset(nu, Environment.singleton_mask(nu, x),
           Environment.singleton_mask(nu, y)) == True{} : Bool}) -> {x == y : FinLib.At(nu)}:
  match nu:
    case 0n: Empty.absurd({x == y : FinLib.At(0n)}, x)
    case 1n+p:
      match x y:
        case FinLib.ZeroIndex{} FinLib.ZeroIndex{}: {==}
        case FinLib.ZeroIndex{} FinLib.NextIndex{b}:
          Logic.false_eq_true_absurd(h, {FinLib.ZeroIndex{} == FinLib.NextIndex{b} : FinLib.At(1n+p)})
        case FinLib.NextIndex{a} FinLib.ZeroIndex{}:
          Empty.absurd({FinLib.NextIndex{a} == FinLib.ZeroIndex{} : FinLib.At(1n+p)},
            singleton_subset_false_empty(p, a, h))
        case FinLib.NextIndex{a} FinLib.NextIndex{b}:
          Equal.cong(FinLib.At(p), FinLib.At(1n+p), u => FinLib.NextIndex{u}, a, b,
            singleton_subset_singleton(p, a, b, h))

def count_zero_eq_false(+nu: Nat, +m: FinLib.Vec(Bool, nu),
    +h: {NatLib.is_le(FinLib.count_true(nu, m), 0n) == True{} : Bool}) ->
    {m == vec_false(nu) : FinLib.Vec(Bool, nu)}:
  match nu:
    case 0n:
      match m:
        case FinLib.VNil{}: {==}
    case 1n+p:
      match m:
        case FinLib.Cell{True{}, tl}:
          Logic.false_eq_true_absurd(h, {FinLib.Cell{True{}, tl} == vec_false(1n+p) : FinLib.Vec(Bool, 1n+p)})
        case FinLib.Cell{False{}, tl}:
          Equal.cong(FinLib.Vec(Bool, p), FinLib.Vec(Bool, 1n+p), t => FinLib.Cell{False{}, t},
            tl, vec_false(p), count_zero_eq_false(p, tl, h))

def count_true_vec_false(+nu: Nat) -> {FinLib.count_true(nu, vec_false(nu)) == 0n : Nat}:
  match nu:
    case 0n: {==}
    case 1n+p: count_true_vec_false(p)

def le_step_r(+a: Nat, +b: Nat, +h: NatLib.Le(a, b)) -> NatLib.Le(a, 1n+b):
  match a b:
    case 0n _: {==}
    case 1n+ap 0n: Logic.false_eq_true_absurd(h, NatLib.Le(1n+ap, 1n))
    case 1n+ap 1n+bp: le_step_r(ap, bp, h)

def count_true_inter_le_l(+nu: Nat, +a: FinLib.Vec(Bool, nu), +b: FinLib.Vec(Bool, nu)) ->
    NatLib.Le(FinLib.count_true(nu, Primitives.mask_inter(nu, a, b)), FinLib.count_true(nu, a)):
  match nu:
    case 0n: {==}
    case 1n+p:
      match a b:
        case FinLib.Cell{False{}, ta} FinLib.Cell{_, tb}: count_true_inter_le_l(p, ta, tb)
        case FinLib.Cell{True{}, ta} FinLib.Cell{False{}, tb}:
          le_step_r(FinLib.count_true(p, Primitives.mask_inter(p, ta, tb)),
            FinLib.count_true(p, ta), count_true_inter_le_l(p, ta, tb))
        case FinLib.Cell{True{}, ta} FinLib.Cell{True{}, tb}: count_true_inter_le_l(p, ta, tb)

def count_true_inter_le_r(+nu: Nat, +a: FinLib.Vec(Bool, nu), +b: FinLib.Vec(Bool, nu)) ->
    NatLib.Le(FinLib.count_true(nu, Primitives.mask_inter(nu, a, b)), FinLib.count_true(nu, b)):
  match nu:
    case 0n: {==}
    case 1n+p:
      match a b:
        case FinLib.Cell{False{}, ta} FinLib.Cell{False{}, tb}: count_true_inter_le_r(p, ta, tb)
        case FinLib.Cell{False{}, ta} FinLib.Cell{True{}, tb}:
          le_step_r(FinLib.count_true(p, Primitives.mask_inter(p, ta, tb)),
            FinLib.count_true(p, tb), count_true_inter_le_r(p, ta, tb))
        case FinLib.Cell{True{}, ta} FinLib.Cell{False{}, tb}: count_true_inter_le_r(p, ta, tb)
        case FinLib.Cell{True{}, ta} FinLib.Cell{True{}, tb}: count_true_inter_le_r(p, ta, tb)

def count_true_diff_le_l(+nu: Nat, +a: FinLib.Vec(Bool, nu), +b: FinLib.Vec(Bool, nu)) ->
    NatLib.Le(FinLib.count_true(nu, Primitives.mask_diff(nu, a, b)), FinLib.count_true(nu, a)):
  match nu:
    case 0n: {==}
    case 1n+p:
      match a b:
        case FinLib.Cell{False{}, ta} FinLib.Cell{_, tb}: count_true_diff_le_l(p, ta, tb)
        case FinLib.Cell{True{}, ta} FinLib.Cell{True{}, tb}:
          le_step_r(FinLib.count_true(p, Primitives.mask_diff(p, ta, tb)),
            FinLib.count_true(p, ta), count_true_diff_le_l(p, ta, tb))
        case FinLib.Cell{True{}, ta} FinLib.Cell{False{}, tb}: count_true_diff_le_l(p, ta, tb)

def vec_any_true_singleton(+nu: Nat, +x: FinLib.At(nu)) ->
    {FinLib.vec_any_true(nu, Environment.singleton_mask(nu, x)) == True{} : Bool}:
  match nu:
    case 0n: Empty.absurd({FinLib.vec_any_true(0n, Environment.singleton_mask(0n, x)) == True{} : Bool}, x)
    case 1n+p:
      match x:
        case FinLib.ZeroIndex{}: {==}
        case FinLib.NextIndex{j}: vec_any_true_singleton(p, j)

def vec_any_true_union(+nu: Nat, +a: FinLib.Vec(Bool, nu), +b: FinLib.Vec(Bool, nu)) ->
    {FinLib.vec_any_true(nu, Primitives.mask_union(nu, a, b)) ==
     Bool.or(FinLib.vec_any_true(nu, a), FinLib.vec_any_true(nu, b)) : Bool}:
  match nu:
    case 0n:
      match a b:
        case FinLib.VNil{} FinLib.VNil{}: {==}
    case 1n+p:
      match a b:
        case FinLib.Cell{True{}, _} FinLib.Cell{_, _}: {==}
        case FinLib.Cell{False{}, ta} FinLib.Cell{True{}, _}:
          Equal.sym(Bool, Bool.or(FinLib.vec_any_true(p, ta), True{}), True{},
            Lifetime.bool_or_true_r(FinLib.vec_any_true(p, ta)))
        case FinLib.Cell{False{}, ta} FinLib.Cell{False{}, tb}: vec_any_true_union(p, ta, tb)

def targets_of_heads_empty_iff(+nu: Nat, +m: Nat,
    +heads: FinLib.Vec(Bool, m), +head_tgt: FinLib.Vec(FinLib.At(nu), m)) ->
    {is_empty_mask(nu, targets_of_heads_go(nu, m, heads, head_tgt)) == is_empty_mask(m, heads) : Bool}:
  match m:
    case 0n:
      match heads head_tgt:
        case FinLib.VNil{} FinLib.VNil{}: is_empty_mask_vec_false(nu)
    case 1n+k:
      match heads head_tgt:
        case FinLib.Cell{False{}, th} FinLib.Cell{_, tt}:
          %Equal.sym(FinLib.Vec(Bool, nu),
             Primitives.mask_union(nu, vec_false(nu), targets_of_heads_go(nu, k, th, tt)),
             targets_of_heads_go(nu, k, th, tt),
             mask_union_false_l(nu, targets_of_heads_go(nu, k, th, tt))) :
            {is_empty_mask(nu, _) == is_empty_mask(k, th) : Bool}
          targets_of_heads_empty_iff(nu, k, th, tt)
        case FinLib.Cell{True{}, th} FinLib.Cell{tgt, tt}:
          +rest: FinLib.Vec(Bool, nu) = targets_of_heads_go(nu, k, th, tt)
          +s: FinLib.Vec(Bool, nu) = Environment.singleton_mask(nu, tgt)
          %Equal.sym(Bool, FinLib.vec_any_true(nu, Primitives.mask_union(nu, s, rest)),
             Bool.or(FinLib.vec_any_true(nu, s), FinLib.vec_any_true(nu, rest)),
             vec_any_true_union(nu, s, rest)) : {Bool.not(_) == False{} : Bool}
          %Equal.sym(Bool, FinLib.vec_any_true(nu, s), True{}, vec_any_true_singleton(nu, tgt)) :
            {Bool.not(Bool.or(_, FinLib.vec_any_true(nu, rest))) == False{} : Bool}
          {==}

type ScalarShape<-nu: Nat, -r: FinLib.Vec(Bool, nu)> is Data:
  SEmptyMask{+eq: {r == vec_false(nu) : FinLib.Vec(Bool, nu)}}
  SSingleMask{+v: FinLib.At(nu), +eq: {r == Environment.singleton_mask(nu, v) : FinLib.Vec(Bool, nu)}}

def lift_scalar_shape(+p: Nat, +tl: FinLib.Vec(Bool, p), sh: ScalarShape<p, tl>) ->
    ScalarShape<1n+p, FinLib.Cell{False{}, tl}>:
  match sh:
    case SEmptyMask{eq}:
      SEmptyMask{Equal.cong(FinLib.Vec(Bool, p), FinLib.Vec(Bool, 1n+p),
        t => FinLib.Cell{False{}, t}, tl, vec_false(p), eq)}
    case SSingleMask{v, eq}:
      SSingleMask{FinLib.NextIndex{v}, Equal.cong(FinLib.Vec(Bool, p), FinLib.Vec(Bool, 1n+p),
        t => FinLib.Cell{False{}, t}, tl, Environment.singleton_mask(p, v), eq)}

def decompose_scalar(+nu: Nat, +r: FinLib.Vec(Bool, nu),
    +h: {card_le_one(nu, r) == True{} : Bool}) -> ScalarShape<nu, r>:
  match nu:
    case 0n:
      match r:
        case FinLib.VNil{}: SEmptyMask{{==}}
    case 1n+p:
      match r:
        case FinLib.Cell{True{}, tl}:
          SSingleMask{FinLib.ZeroIndex{},
            Equal.cong(FinLib.Vec(Bool, p), FinLib.Vec(Bool, 1n+p),
              t => FinLib.Cell{True{}, t}, tl, vec_false(p), count_zero_eq_false(p, tl, h))}
        case FinLib.Cell{False{}, tl}: lift_scalar_shape(p, tl, decompose_scalar(p, tl, h))

# ---------------------------------------------------------------------------
# 5. Laws 5–9: Legacy rejection, guarded boundaries, and past birth tests
# ---------------------------------------------------------------------------

# Law 5 (InitializerLegacy.default_rejected, InitializerCandidate.old_constant_rejects_undefined).
# [proof->req~behavioral-structural-compatibility~1]
def legacy_default_rejected(+nu: Nat, +heads: FinLib.Vec(Bool, nu),
    +targets: FinLib.Vec(Bool, nu)) ->
    Logic.And(
      {legacy_elaborate(LegacyDefault{}) == None{} : Maybe<&2, Bool>},
      Logic.And(
        {legacy_strict_bool(nu, vec_false(nu), vec_false(nu), None{}) == False{} : Bool},
        {legacy_strict_bool(nu, heads, targets, None{}) == False{} : Bool})):
  ({==}, ({==}, {==}))

def guarded_from_none(+nu: Nat, +e: Bool, +targets: FinLib.Vec(Bool, nu)) ->
    {guarded_from(nu, e, targets, None{}) == e : Bool}:
  match e:
    case True{}: {==}
    case False{}: {==}

def guarded_go_none(+nu: Nat, +m: Nat, +heads: FinLib.Vec(Bool, m),
    +targets: FinLib.Vec(Bool, nu)) ->
    {guarded_go(nu, m, heads, targets, None{}) == is_empty_mask(m, heads) : Bool}:
  guarded_from_none(nu, is_empty_mask(m, heads), targets)

# Law 6 (InitializerCandidate.{empty_guard, undefined_iff_empty}).
# [proof->req~behavioral-reference-atoms~1]
def guarded_empty_and_undefined(+nu: Nat, +heads: FinLib.Vec(Bool, nu),
    +targets: FinLib.Vec(Bool, nu), +rhs: Maybe<&2, FinLib.Vec(Bool, nu)>) ->
    Logic.And(
      {guarded_bool(nu, vec_false(nu), targets, rhs) == True{} : Bool},
      {guarded_bool(nu, heads, targets, None{}) == is_empty_mask(nu, heads) : Bool}):
  (%Equal.sym(Bool, is_empty_mask(nu, vec_false(nu)), True{}, is_empty_mask_vec_false(nu)) :
     {guarded_from(nu, _, targets, rhs) == True{} : Bool}
   {==},
   guarded_go_none(nu, nu, heads, targets))

# Law 7 (InitializerCandidate.empty_rhs_rejected).
# [proof->req~behavioral-reference-atoms~1]
def guarded_empty_rhs_rejected(+nu: Nat, +heads: FinLib.Vec(Bool, nu),
    +targets: FinLib.Vec(Bool, nu),
    +hh: {is_empty_mask(nu, heads) == False{} : Bool},
    +ht: {is_empty_mask(nu, targets) == False{} : Bool}) ->
    {guarded_bool(nu, heads, targets, Some{vec_false(nu)}) == False{} : Bool}:
  %Equal.sym(Bool, is_empty_mask(nu, heads), False{}, hh) :
    {guarded_from(nu, _, targets, Some{vec_false(nu)}) == False{} : Bool}
  Equal.trans(Bool, Primitives.mask_eq(nu, targets, vec_false(nu)),
    is_empty_mask(nu, targets), False{}, mask_eq_vec_false_iff_empty(nu, targets), ht)

def enclosing_and_eq(+p: Bool, +h: Bool,
    +henc: {Logic.imp_bool(h, p) == True{} : Bool}) -> {Bool.and(p, h) == h : Bool}:
  match p h:
    case False{} False{}: {==}
    case True{} False{}: {==}
    case False{} True{}: Logic.false_eq_true_absurd(henc, {False{} == True{} : Bool})
    case True{} True{}: {==}

# Law 8 (InitializerPast.birth_iff_not_previous).
# [proof->req~behavioral-initializer-birth-test~1]
def birth_iff_not_previous(+last: Nat, +loop: FinLib.At(1n+last),
    +P: Lifetime.Sig(last), +H: Lifetime.Sig(last), +t: Nat,
    +henc: {guard_encloses_pred(last, loop, P, H, t) == True{} : Bool}) ->
    {past_birth_test(last, loop, P, H, t) == starts_sig_at(last, loop, H, t) : Bool}:
  match t:
    case 0n: Lifetime.bool_and_true_r(Lifetime.sig_at(last, loop, H, 0n))
    case 1n+p:
      Equal.cong(Bool, Bool, u => Bool.and(Lifetime.sig_at(last, loop, H, 1n+p), Bool.not(u)),
        Bool.and(Lifetime.sig_at(last, loop, P, p), Lifetime.sig_at(last, loop, H, p)),
        Lifetime.sig_at(last, loop, H, p),
        enclosing_and_eq(Lifetime.sig_at(last, loop, P, p), Lifetime.sig_at(last, loop, H, p), henc))

# Law 9 (InitializerPast.enclosing_guard_agrees).
# [proof->req~behavioral-initializer-birth-test~1]
def past_enclosing_guard_agrees(+last: Nat, +loop: FinLib.At(1n+last),
    +P: Lifetime.Sig(last), +Q: Lifetime.Sig(last), +H: Lifetime.Sig(last), +t: Nat,
    +hp: {guard_encloses_pred(last, loop, P, H, t) == True{} : Bool},
    +hq: {guard_encloses_pred(last, loop, Q, H, t) == True{} : Bool}) ->
    {past_birth_test(last, loop, P, H, t) == past_birth_test(last, loop, Q, H, t) : Bool}:
  Equal.trans(Bool, past_birth_test(last, loop, P, H, t),
    starts_sig_at(last, loop, H, t), past_birth_test(last, loop, Q, H, t),
    birth_iff_not_previous(last, loop, P, H, t, hp),
    Equal.sym(Bool, past_birth_test(last, loop, Q, H, t), starts_sig_at(last, loop, H, t),
      birth_iff_not_previous(last, loop, Q, H, t, hq)))

def vec_all_true_get(+n: Nat, +xs: FinLib.Vec(Bool, n), +i: FinLib.At(n),
    +h: {FinLib.vec_all_true(n, xs) == True{} : Bool}) -> {FinLib.get(Bool, n, xs, i) == True{} : Bool}:
  match n:
    case 0n: Empty.absurd({FinLib.get(Bool, 0n, xs, i) == True{} : Bool}, i)
    case 1n+p:
      match xs:
        case FinLib.Cell{hd, tl}:
          match i:
            case FinLib.ZeroIndex{}: Logic.and_left(hd, FinLib.vec_all_true(p, tl), h)
            case FinLib.NextIndex{j}: vec_all_true_get(p, tl, j, Logic.and_right(hd, FinLib.vec_all_true(p, tl), h))

# [proof->req~behavioral-initializer-birth-test~1]
def guard_encloses_sig_pred(+last: Nat, +loop: FinLib.At(1n+last),
    +P: Lifetime.Sig(last), +H: Lifetime.Sig(last), +t: Nat,
    +hsig: {guard_encloses_sig(last, P, H) == True{} : Bool}) ->
    {guard_encloses_pred(last, loop, P, H, t) == True{} : Bool}:
  match t:
    case 0n: {==}
    case 1n+p:
      %Lifetime.sig_at_imp(last, loop, H, P, p) : {_ == True{} : Bool}
      vec_all_true_get(1n+last, Lifetime.sig_imp(last, H, P), Lifetime.slot_at(last, loop, p), hsig)

# ---------------------------------------------------------------------------
# 6. Laws 10 & 13: Conservative scalar admission and conditional preservation
# ---------------------------------------------------------------------------

def se_union_congr(+a1: SetExpr, +a2: SetExpr, +b1: SetExpr, +b2: SetExpr,
    ea: {a1 == a2 : SetExpr}, eb: {b1 == b2 : SetExpr}) -> {SEUnion{a1, b1} == SEUnion{a2, b2} : SetExpr}:
  %ea : {SEUnion{a1, b1} == SEUnion{_, b2} : SetExpr}
  %eb : {SEUnion{a1, b1} == SEUnion{a1, _} : SetExpr}
  {==}

def se_inter_congr(+a1: SetExpr, +a2: SetExpr, +b1: SetExpr, +b2: SetExpr,
    ea: {a1 == a2 : SetExpr}, eb: {b1 == b2 : SetExpr}) -> {SEInter{a1, b1} == SEInter{a2, b2} : SetExpr}:
  %ea : {SEInter{a1, b1} == SEInter{_, b2} : SetExpr}
  %eb : {SEInter{a1, b1} == SEInter{a1, _} : SetExpr}
  {==}

def se_diff_congr(+a1: SetExpr, +a2: SetExpr, +b1: SetExpr, +b2: SetExpr,
    ea: {a1 == a2 : SetExpr}, eb: {b1 == b2 : SetExpr}) -> {SEDiff{a1, b1} == SEDiff{a2, b2} : SetExpr}:
  %ea : {SEDiff{a1, b1} == SEDiff{_, b2} : SetExpr}
  %eb : {SEDiff{a1, b1} == SEDiff{a1, _} : SetExpr}
  {==}

def se_choose_congr(+c1: Nat, +c2: Nat, +y1: SetExpr, +y2: SetExpr, +n1: SetExpr, +n2: SetExpr,
    ec: {c1 == c2 : Nat}, ey: {y1 == y2 : SetExpr}, en: {n1 == n2 : SetExpr}) ->
    {SEChoose{c1, y1, n1} == SEChoose{c2, y2, n2} : SetExpr}:
  %ec : {SEChoose{c1, y1, n1} == SEChoose{_, y2, n2} : SetExpr}
  %ey : {SEChoose{c1, y1, n1} == SEChoose{c1, _, n2} : SetExpr}
  %en : {SEChoose{c1, y1, n1} == SEChoose{c1, y1, _} : SetExpr}
  {==}

def se_absurd(+a: SetExpr, +b: SetExpr, +h: {False{} == True{} : Bool}) -> {a == b : SetExpr}:
  Logic.false_eq_true_absurd(h, {a == b : SetExpr})

def set_expr_eq_sound(+a: SetExpr, +b: SetExpr,
    +h: {set_expr_eq(a, b) == True{} : Bool}) -> {a == b : SetExpr}:
  match a:
    case SELeaf{i}:
      match b:
        case SELeaf{j}: Equal.cong(Nat, SetExpr, x => SELeaf{x}, i, j, NatLib.nat_eq_sound(i, j, h))
        case SEEmpty{}: se_absurd(SELeaf{i}, SEEmpty{}, h)
        case SEUnion{x, y}: se_absurd(SELeaf{i}, SEUnion{x, y}, h)
        case SEInter{x, y}: se_absurd(SELeaf{i}, SEInter{x, y}, h)
        case SEDiff{x, y}: se_absurd(SELeaf{i}, SEDiff{x, y}, h)
        case SEChoose{c, x, y}: se_absurd(SELeaf{i}, SEChoose{c, x, y}, h)
    case SEEmpty{}:
      match b:
        case SELeaf{j}: se_absurd(SEEmpty{}, SELeaf{j}, h)
        case SEEmpty{}: {==}
        case SEUnion{x, y}: se_absurd(SEEmpty{}, SEUnion{x, y}, h)
        case SEInter{x, y}: se_absurd(SEEmpty{}, SEInter{x, y}, h)
        case SEDiff{x, y}: se_absurd(SEEmpty{}, SEDiff{x, y}, h)
        case SEChoose{c, x, y}: se_absurd(SEEmpty{}, SEChoose{c, x, y}, h)
    case SEUnion{a1, b1}:
      match b:
        case SELeaf{j}: se_absurd(SEUnion{a1, b1}, SELeaf{j}, h)
        case SEEmpty{}: se_absurd(SEUnion{a1, b1}, SEEmpty{}, h)
        case SEUnion{a2, b2}:
          se_union_congr(a1, a2, b1, b2,
            set_expr_eq_sound(a1, a2, Logic.and_left(set_expr_eq(a1, a2), set_expr_eq(b1, b2), h)),
            set_expr_eq_sound(b1, b2, Logic.and_right(set_expr_eq(a1, a2), set_expr_eq(b1, b2), h)))
        case SEInter{x, y}: se_absurd(SEUnion{a1, b1}, SEInter{x, y}, h)
        case SEDiff{x, y}: se_absurd(SEUnion{a1, b1}, SEDiff{x, y}, h)
        case SEChoose{c, x, y}: se_absurd(SEUnion{a1, b1}, SEChoose{c, x, y}, h)
    case SEInter{a1, b1}:
      match b:
        case SELeaf{j}: se_absurd(SEInter{a1, b1}, SELeaf{j}, h)
        case SEEmpty{}: se_absurd(SEInter{a1, b1}, SEEmpty{}, h)
        case SEUnion{x, y}: se_absurd(SEInter{a1, b1}, SEUnion{x, y}, h)
        case SEInter{a2, b2}:
          se_inter_congr(a1, a2, b1, b2,
            set_expr_eq_sound(a1, a2, Logic.and_left(set_expr_eq(a1, a2), set_expr_eq(b1, b2), h)),
            set_expr_eq_sound(b1, b2, Logic.and_right(set_expr_eq(a1, a2), set_expr_eq(b1, b2), h)))
        case SEDiff{x, y}: se_absurd(SEInter{a1, b1}, SEDiff{x, y}, h)
        case SEChoose{c, x, y}: se_absurd(SEInter{a1, b1}, SEChoose{c, x, y}, h)
    case SEDiff{a1, b1}:
      match b:
        case SELeaf{j}: se_absurd(SEDiff{a1, b1}, SELeaf{j}, h)
        case SEEmpty{}: se_absurd(SEDiff{a1, b1}, SEEmpty{}, h)
        case SEUnion{x, y}: se_absurd(SEDiff{a1, b1}, SEUnion{x, y}, h)
        case SEInter{x, y}: se_absurd(SEDiff{a1, b1}, SEInter{x, y}, h)
        case SEDiff{a2, b2}:
          se_diff_congr(a1, a2, b1, b2,
            set_expr_eq_sound(a1, a2, Logic.and_left(set_expr_eq(a1, a2), set_expr_eq(b1, b2), h)),
            set_expr_eq_sound(b1, b2, Logic.and_right(set_expr_eq(a1, a2), set_expr_eq(b1, b2), h)))
        case SEChoose{c, x, y}: se_absurd(SEDiff{a1, b1}, SEChoose{c, x, y}, h)
    case SEChoose{c1, y1, n1}:
      match b:
        case SELeaf{j}: se_absurd(SEChoose{c1, y1, n1}, SELeaf{j}, h)
        case SEEmpty{}: se_absurd(SEChoose{c1, y1, n1}, SEEmpty{}, h)
        case SEUnion{x, y}: se_absurd(SEChoose{c1, y1, n1}, SEUnion{x, y}, h)
        case SEInter{x, y}: se_absurd(SEChoose{c1, y1, n1}, SEInter{x, y}, h)
        case SEDiff{x, y}: se_absurd(SEChoose{c1, y1, n1}, SEDiff{x, y}, h)
        case SEChoose{c2, y2, n2}:
          +hr: {Bool.and(set_expr_eq(y1, y2), set_expr_eq(n1, n2)) == True{} : Bool} =
            Logic.and_right(NatLib.nat_eq(c1, c2), Bool.and(set_expr_eq(y1, y2), set_expr_eq(n1, n2)), h)
          se_choose_congr(c1, c2, y1, y2, n1, n2,
            NatLib.nat_eq_sound(c1, c2,
              Logic.and_left(NatLib.nat_eq(c1, c2), Bool.and(set_expr_eq(y1, y2), set_expr_eq(n1, n2)), h)),
            set_expr_eq_sound(y1, y2, Logic.and_left(set_expr_eq(y1, y2), set_expr_eq(n1, n2), hr)),
            set_expr_eq_sound(n1, n2, Logic.and_right(set_expr_eq(y1, y2), set_expr_eq(n1, n2), hr)))

def leaves_sound_at(+nu: Nat, +leaf_scalar: List<&2, Bool>,
    +leaves: List<&2, Maybe<&2, FinLib.Vec(Bool, nu)>>, +id: Nat,
    +hs: {leaves_sound(nu, leaf_scalar, leaves) == True{} : Bool},
    +hl: {nth_bool(leaf_scalar, id) == True{} : Bool}) ->
    {maybe_card_le_one(nu, nth_maybe(FinLib.Vec(Bool, nu), leaves, id)) == True{} : Bool}:
  match leaf_scalar leaves:
    case Nil{} _:
      Logic.false_eq_true_absurd(hl,
        {maybe_card_le_one(nu, nth_maybe(FinLib.Vec(Bool, nu), leaves, id)) == True{} : Bool})
    case _ <> _ Nil{}: {==}
    case s <> ts m <> tm:
      match id:
        case 0n:
          Logic.imp_sound(s, maybe_card_le_one(nu, m),
            Logic.and_left(Logic.imp_bool(s, maybe_card_le_one(nu, m)), leaves_sound(nu, ts, tm), hs), hl)
        case 1n+p:
          leaves_sound_at(nu, ts, tm, p,
            Logic.and_right(Logic.imp_bool(s, maybe_card_le_one(nu, m)), leaves_sound(nu, ts, tm), hs), hl)

def maybe_card_union_self(+nu: Nat, +mm: Maybe<&2, FinLib.Vec(Bool, nu)>,
    +hm: {maybe_card_le_one(nu, mm) == True{} : Bool}) ->
    {maybe_card_le_one(nu, Primitives.lift2_mask_bin(nu, Primitives.MUnion{}, mm, mm)) == True{} : Bool}:
  match mm:
    case None{}: {==}
    case Some{m}:
      %Equal.sym(FinLib.Vec(Bool, nu), Primitives.mask_union(nu, m, m), m, mask_union_idem(nu, m)) :
        {card_le_one(nu, _) == True{} : Bool}
      hm

def maybe_card_inter_l(+nu: Nat, +ma: Maybe<&2, FinLib.Vec(Bool, nu)>,
    +mb: Maybe<&2, FinLib.Vec(Bool, nu)>, +ha: {maybe_card_le_one(nu, ma) == True{} : Bool}) ->
    {maybe_card_le_one(nu, Primitives.lift2_mask_bin(nu, Primitives.MInter{}, ma, mb)) == True{} : Bool}:
  match ma:
    case None{}: {==}
    case Some{a}:
      match mb:
        case None{}: {==}
        case Some{b}:
          NatLib.le_trans(FinLib.count_true(nu, Primitives.mask_inter(nu, a, b)),
            FinLib.count_true(nu, a), 1n, count_true_inter_le_l(nu, a, b), ha)

def maybe_card_inter_r(+nu: Nat, +ma: Maybe<&2, FinLib.Vec(Bool, nu)>,
    +mb: Maybe<&2, FinLib.Vec(Bool, nu)>, +hb: {maybe_card_le_one(nu, mb) == True{} : Bool}) ->
    {maybe_card_le_one(nu, Primitives.lift2_mask_bin(nu, Primitives.MInter{}, ma, mb)) == True{} : Bool}:
  match ma:
    case None{}: {==}
    case Some{a}:
      match mb:
        case None{}: {==}
        case Some{b}:
          NatLib.le_trans(FinLib.count_true(nu, Primitives.mask_inter(nu, a, b)),
            FinLib.count_true(nu, b), 1n, count_true_inter_le_r(nu, a, b), hb)

def maybe_card_diff_l(+nu: Nat, +ma: Maybe<&2, FinLib.Vec(Bool, nu)>,
    +mb: Maybe<&2, FinLib.Vec(Bool, nu)>, +ha: {maybe_card_le_one(nu, ma) == True{} : Bool}) ->
    {maybe_card_le_one(nu, Primitives.lift2_mask_bin(nu, Primitives.MDiff{}, ma, mb)) == True{} : Bool}:
  match ma:
    case None{}: {==}
    case Some{a}:
      match mb:
        case None{}: {==}
        case Some{b}:
          NatLib.le_trans(FinLib.count_true(nu, Primitives.mask_diff(nu, a, b)),
            FinLib.count_true(nu, a), 1n, count_true_diff_le_l(nu, a, b), ha)

def maybe_card_choose(+nu: Nat, +c: Maybe<&2, Bool>,
    +yes: Maybe<&2, FinLib.Vec(Bool, nu)>, +no: Maybe<&2, FinLib.Vec(Bool, nu)>,
    +hy: {maybe_card_le_one(nu, yes) == True{} : Bool},
    +hn: {maybe_card_le_one(nu, no) == True{} : Bool}) ->
    {maybe_card_le_one(nu, Transport.choose_opt(FinLib.Vec(Bool, nu), c, yes, no)) == True{} : Bool}:
  match c:
    case None{}: {==}
    case Some{True{}}:
      match yes no:
        case Some{_} Some{_}: hy
        case None{} _: {==}
        case Some{_} None{}: {==}
    case Some{False{}}:
      match yes no:
        case Some{_} Some{_}: hn
        case None{} _: {==}
        case Some{_} None{}: {==}

# Law 13 (InitializerCompatibility.choose_scalar).
# [proof->req~behavioral-initializer-contract~1]
def choose_preserves_scalar(+nu: Nat, +c: Maybe<&2, Bool>,
    +yes: Maybe<&2, FinLib.Vec(Bool, nu)>, +no: Maybe<&2, FinLib.Vec(Bool, nu)>,
    +m: FinLib.Vec(Bool, nu),
    +hy: {maybe_card_le_one(nu, yes) == True{} : Bool},
    +hn: {maybe_card_le_one(nu, no) == True{} : Bool},
    +hch: {Transport.choose_opt(FinLib.Vec(Bool, nu), c, yes, no) == Some{m} :
           Maybe<&2, FinLib.Vec(Bool, nu)>}) -> {card_le_one(nu, m) == True{} : Bool}:
  %hch : {maybe_card_le_one(nu, _) == True{} : Bool}
  maybe_card_choose(nu, c, yes, no, hy, hn)

def scalar_inter_use(+nu: Nat, +leaf_scalar: List<&2, Bool>,
    +leaves: List<&2, Maybe<&2, FinLib.Vec(Bool, nu)>>,
    +conds: List<&2, Maybe<&2, Bool>>, +a: SetExpr, +b: SetExpr,
    +sp: Logic.OrData({scalar_expr(leaf_scalar, a) == True{} : Bool},
           {scalar_expr(leaf_scalar, b) == True{} : Bool}),
    iha: {scalar_expr(leaf_scalar, a) == True{} : Bool} ->
         {maybe_card_le_one(nu, eval_set_expr(nu, leaves, conds, a)) == True{} : Bool},
    ihb: {scalar_expr(leaf_scalar, b) == True{} : Bool} ->
         {maybe_card_le_one(nu, eval_set_expr(nu, leaves, conds, b)) == True{} : Bool}) ->
    {maybe_card_le_one(nu, Primitives.lift2_mask_bin(nu, Primitives.MInter{},
       eval_set_expr(nu, leaves, conds, a), eval_set_expr(nu, leaves, conds, b))) == True{} : Bool}:
  match sp:
    case Inl{ha}: maybe_card_inter_l(nu, eval_set_expr(nu, leaves, conds, a), eval_set_expr(nu, leaves, conds, b), iha(ha))
    case Inr{hb}: maybe_card_inter_r(nu, eval_set_expr(nu, leaves, conds, a), eval_set_expr(nu, leaves, conds, b), ihb(hb))

def scalar_sound_maybe(+nu: Nat, +leaf_scalar: List<&2, Bool>,
    +leaves: List<&2, Maybe<&2, FinLib.Vec(Bool, nu)>>,
    +conds: List<&2, Maybe<&2, Bool>>, +e: SetExpr,
    +hs: {leaves_sound(nu, leaf_scalar, leaves) == True{} : Bool},
    +he: {scalar_expr(leaf_scalar, e) == True{} : Bool}) ->
    {maybe_card_le_one(nu, eval_set_expr(nu, leaves, conds, e)) == True{} : Bool}:
  match e:
    case SELeaf{id}: leaves_sound_at(nu, leaf_scalar, leaves, id, hs, he)
    case SEEmpty{}:
      %Equal.sym(Nat, FinLib.count_true(nu, vec_false(nu)), 0n, count_true_vec_false(nu)) :
        {NatLib.is_le(_, 1n) == True{} : Bool}
      {==}
    case SEUnion{a, b}:
      +heq: {a == b : SetExpr} =
        set_expr_eq_sound(a, b, Logic.and_left(set_expr_eq(a, b), scalar_expr(leaf_scalar, a), he))
      +ha: {scalar_expr(leaf_scalar, a) == True{} : Bool} =
        Logic.and_right(set_expr_eq(a, b), scalar_expr(leaf_scalar, a), he)
      %heq :
        {maybe_card_le_one(nu, Primitives.lift2_mask_bin(nu, Primitives.MUnion{},
           eval_set_expr(nu, leaves, conds, a), eval_set_expr(nu, leaves, conds, _))) == True{} : Bool}
      maybe_card_union_self(nu, eval_set_expr(nu, leaves, conds, a),
        scalar_sound_maybe(nu, leaf_scalar, leaves, conds, a, hs, ha))
    case SEInter{a, b}:
      scalar_inter_use(nu, leaf_scalar, leaves, conds, a, b,
        Logic.or_split(scalar_expr(leaf_scalar, a), scalar_expr(leaf_scalar, b), he),
        ha => scalar_sound_maybe(nu, leaf_scalar, leaves, conds, a, hs, ha),
        hb => scalar_sound_maybe(nu, leaf_scalar, leaves, conds, b, hs, hb))
    case SEDiff{a, b}:
      maybe_card_diff_l(nu, eval_set_expr(nu, leaves, conds, a), eval_set_expr(nu, leaves, conds, b),
        scalar_sound_maybe(nu, leaf_scalar, leaves, conds, a, hs, he))
    case SEChoose{c_id, yes, no}:
      maybe_card_choose(nu, nth_maybe(Bool, conds, c_id),
        eval_set_expr(nu, leaves, conds, yes), eval_set_expr(nu, leaves, conds, no),
        scalar_sound_maybe(nu, leaf_scalar, leaves, conds, yes, hs,
          Logic.and_left(scalar_expr(leaf_scalar, yes), scalar_expr(leaf_scalar, no), he)),
        scalar_sound_maybe(nu, leaf_scalar, leaves, conds, no, hs,
          Logic.and_right(scalar_expr(leaf_scalar, yes), scalar_expr(leaf_scalar, no), he)))

# Law 10 (InitializerBounds.scalar_sound).
# [proof->req~behavioral-initializer-contract~1]
def scalar_sound(+nu: Nat, +leaf_scalar: List<&2, Bool>,
    +leaves: List<&2, Maybe<&2, FinLib.Vec(Bool, nu)>>,
    +conds: List<&2, Maybe<&2, Bool>>, +e: SetExpr, +m: FinLib.Vec(Bool, nu),
    +hs: {leaves_sound(nu, leaf_scalar, leaves) == True{} : Bool},
    +he: {scalar_expr(leaf_scalar, e) == True{} : Bool},
    +hv: {eval_set_expr(nu, leaves, conds, e) == Some{m} : Maybe<&2, FinLib.Vec(Bool, nu)>}) ->
    {card_le_one(nu, m) == True{} : Bool}:
  %hv : {maybe_card_le_one(nu, _) == True{} : Bool}
  scalar_sound_maybe(nu, leaf_scalar, leaves, conds, e, hs, he)

# ---------------------------------------------------------------------------
# 7. Laws 11 & 12: Aggregate-vs-singleton agreement (scalar RHS / head bound)
# ---------------------------------------------------------------------------

def singletons_go_none(+nu: Nat, +m: Nat, +heads: FinLib.Vec(Bool, m),
    +head_tgt: FinLib.Vec(FinLib.At(nu), m)) ->
    {singletons_go(nu, m, heads, head_tgt, None{}) == is_empty_mask(m, heads) : Bool}:
  match m:
    case 0n:
      match heads head_tgt:
        case FinLib.VNil{} FinLib.VNil{}: {==}
    case 1n+k:
      match heads head_tgt:
        case FinLib.Cell{True{}, _} FinLib.Cell{_, _}: {==}
        case FinLib.Cell{False{}, th} FinLib.Cell{_, tt}: singletons_go_none(nu, k, th, tt)

def singletons_go_vec_false(+nu: Nat, +m: Nat, +heads: FinLib.Vec(Bool, m),
    +head_tgt: FinLib.Vec(FinLib.At(nu), m)) ->
    {singletons_go(nu, m, heads, head_tgt, Some{vec_false(nu)}) == is_empty_mask(m, heads) : Bool}:
  match m:
    case 0n:
      match heads head_tgt:
        case FinLib.VNil{} FinLib.VNil{}: {==}
    case 1n+k:
      match heads head_tgt:
        case FinLib.Cell{False{}, th} FinLib.Cell{_, tt}: singletons_go_vec_false(nu, k, th, tt)
        case FinLib.Cell{True{}, th} FinLib.Cell{tgt, tt}:
          +s: FinLib.Vec(Bool, nu) = Environment.singleton_mask(nu, tgt)
          %Equal.sym(Bool, Primitives.mask_eq(nu, s, vec_false(nu)), is_empty_mask(nu, s),
             mask_eq_vec_false_iff_empty(nu, s)) :
            {Bool.and(_, singletons_go(nu, k, th, tt, Some{vec_false(nu)})) == False{} : Bool}
          %Equal.sym(Bool, FinLib.vec_any_true(nu, s), True{}, vec_any_true_singleton(nu, tgt)) :
            {Bool.and(Bool.not(_), singletons_go(nu, k, th, tt, Some{vec_false(nu)})) == False{} : Bool}
          {==}

def guarded_go_vec_false_step(+nu: Nat, +m: Nat, +heads: FinLib.Vec(Bool, m),
    +head_tgt: FinLib.Vec(FinLib.At(nu), m), +e: Bool, +he: {is_empty_mask(m, heads) == e : Bool}) ->
    {guarded_go(nu, m, heads, targets_of_heads_go(nu, m, heads, head_tgt), Some{vec_false(nu)}) == e : Bool}:
  match e:
    case True{}:
      %Equal.sym(Bool, is_empty_mask(m, heads), True{}, he) :
        {guarded_from(nu, _, targets_of_heads_go(nu, m, heads, head_tgt), Some{vec_false(nu)}) == True{} : Bool}
      {==}
    case False{}:
      %Equal.sym(Bool, is_empty_mask(m, heads), False{}, he) :
        {guarded_from(nu, _, targets_of_heads_go(nu, m, heads, head_tgt), Some{vec_false(nu)}) == False{} : Bool}
      Equal.trans(Bool, Primitives.mask_eq(nu, targets_of_heads_go(nu, m, heads, head_tgt), vec_false(nu)),
        is_empty_mask(nu, targets_of_heads_go(nu, m, heads, head_tgt)), False{},
        mask_eq_vec_false_iff_empty(nu, targets_of_heads_go(nu, m, heads, head_tgt)),
        Equal.trans(Bool, is_empty_mask(nu, targets_of_heads_go(nu, m, heads, head_tgt)),
          is_empty_mask(m, heads), False{}, targets_of_heads_empty_iff(nu, m, heads, head_tgt), he))

def singletons_of_empty_heads(+nu: Nat, +m: Nat, +heads: FinLib.Vec(Bool, m),
    +head_tgt: FinLib.Vec(FinLib.At(nu), m), +rhs: Maybe<&2, FinLib.Vec(Bool, nu)>,
    +he: {is_empty_mask(m, heads) == True{} : Bool}) ->
    {singletons_go(nu, m, heads, head_tgt, rhs) == True{} : Bool}:
  match m:
    case 0n: {==}
    case 1n+k:
      match heads head_tgt:
        case FinLib.Cell{True{}, th} FinLib.Cell{tgt, tt}:
          Logic.false_eq_true_absurd(he,
            {singletons_go(nu, 1n+k, FinLib.Cell{True{}, th}, FinLib.Cell{tgt, tt}, rhs) == True{} : Bool})
        case FinLib.Cell{False{}, th} FinLib.Cell{_, tt}:
          singletons_of_empty_heads(nu, k, th, tt, rhs, he)

def targets_of_empty_heads(+nu: Nat, +m: Nat, +heads: FinLib.Vec(Bool, m),
    +head_tgt: FinLib.Vec(FinLib.At(nu), m), +he: {is_empty_mask(m, heads) == True{} : Bool}) ->
    {targets_of_heads_go(nu, m, heads, head_tgt) == vec_false(nu) : FinLib.Vec(Bool, nu)}:
  match m:
    case 0n: {==}
    case 1n+k:
      match heads head_tgt:
        case FinLib.Cell{True{}, th} FinLib.Cell{tgt, tt}:
          Logic.false_eq_true_absurd(he,
            {targets_of_heads_go(nu, 1n+k, FinLib.Cell{True{}, th}, FinLib.Cell{tgt, tt}) ==
             vec_false(nu) : FinLib.Vec(Bool, nu)})
        case FinLib.Cell{False{}, th} FinLib.Cell{_, tt}:
          Equal.trans(FinLib.Vec(Bool, nu),
            Primitives.mask_union(nu, vec_false(nu), targets_of_heads_go(nu, k, th, tt)),
            targets_of_heads_go(nu, k, th, tt), vec_false(nu),
            mask_union_false_l(nu, targets_of_heads_go(nu, k, th, tt)),
            targets_of_empty_heads(nu, k, th, tt, he))

def singletons_of_targets_subset(+nu: Nat, +m: Nat, +heads: FinLib.Vec(Bool, m),
    +head_tgt: FinLib.Vec(FinLib.At(nu), m), +v: FinLib.At(nu),
    +hsub: {Primitives.mask_subset(nu, targets_of_heads_go(nu, m, heads, head_tgt),
              Environment.singleton_mask(nu, v)) == True{} : Bool}) ->
    {singletons_go(nu, m, heads, head_tgt, Some{Environment.singleton_mask(nu, v)}) == True{} : Bool}:
  match m:
    case 0n: {==}
    case 1n+k:
      match heads head_tgt:
        case FinLib.Cell{False{}, th} FinLib.Cell{_, tt}:
          +hsub2: {Primitives.mask_subset(nu, targets_of_heads_go(nu, k, th, tt),
                     Environment.singleton_mask(nu, v)) == True{} : Bool} =
            %mask_union_false_l(nu, targets_of_heads_go(nu, k, th, tt)) :
              {Primitives.mask_subset(nu, _, Environment.singleton_mask(nu, v)) == True{} : Bool}
            hsub
          singletons_of_targets_subset(nu, k, th, tt, v, hsub2)
        case FinLib.Cell{True{}, th} FinLib.Cell{tgt, tt}:
          +st: FinLib.Vec(Bool, nu) = Environment.singleton_mask(nu, tgt)
          +sv: FinLib.Vec(Bool, nu) = Environment.singleton_mask(nu, v)
          +rest: FinLib.Vec(Bool, nu) = targets_of_heads_go(nu, k, th, tt)
          +heqm: {Primitives.mask_eq(nu, st, sv) == True{} : Bool} =
            mask_eq_complete(nu, st, sv,
              Equal.cong(FinLib.At(nu), FinLib.Vec(Bool, nu),
                u => Environment.singleton_mask(nu, u), tgt, v,
                singleton_subset_singleton(nu, tgt, v, mask_subset_union_l(nu, st, rest, sv, hsub))))
          Logic.and_join(Primitives.mask_eq(nu, st, sv), singletons_go(nu, k, th, tt, Some{sv}),
            heqm, singletons_of_targets_subset(nu, k, th, tt, v, mask_subset_union_r(nu, st, rest, sv, hsub)))

def targets_of_singletons_step(+nu: Nat, +k: Nat, +th: FinLib.Vec(Bool, k),
    +tt: FinLib.Vec(FinLib.At(nu), k), +v: FinLib.At(nu),
    +e: Bool, +he: {is_empty_mask(k, th) == e : Bool},
    ih: {is_empty_mask(k, th) == False{} : Bool} ->
        {targets_of_heads_go(nu, k, th, tt) == Environment.singleton_mask(nu, v) : FinLib.Vec(Bool, nu)}) ->
    {Primitives.mask_union(nu, Environment.singleton_mask(nu, v),
       targets_of_heads_go(nu, k, th, tt)) == Environment.singleton_mask(nu, v) : FinLib.Vec(Bool, nu)}:
  match e:
    case True{}:
      %Equal.sym(FinLib.Vec(Bool, nu), targets_of_heads_go(nu, k, th, tt), vec_false(nu),
         targets_of_empty_heads(nu, k, th, tt, he)) :
        {Primitives.mask_union(nu, Environment.singleton_mask(nu, v), _) ==
         Environment.singleton_mask(nu, v) : FinLib.Vec(Bool, nu)}
      mask_union_false_r(nu, Environment.singleton_mask(nu, v))
    case False{}:
      %Equal.sym(FinLib.Vec(Bool, nu), targets_of_heads_go(nu, k, th, tt),
         Environment.singleton_mask(nu, v), ih(he)) :
        {Primitives.mask_union(nu, Environment.singleton_mask(nu, v), _) ==
         Environment.singleton_mask(nu, v) : FinLib.Vec(Bool, nu)}
      mask_union_idem(nu, Environment.singleton_mask(nu, v))

def targets_of_singletons_nonempty(+nu: Nat, +m: Nat, +heads: FinLib.Vec(Bool, m),
    +head_tgt: FinLib.Vec(FinLib.At(nu), m), +v: FinLib.At(nu),
    +hs: {singletons_go(nu, m, heads, head_tgt, Some{Environment.singleton_mask(nu, v)}) == True{} : Bool},
    +hne: {is_empty_mask(m, heads) == False{} : Bool}) ->
    {targets_of_heads_go(nu, m, heads, head_tgt) == Environment.singleton_mask(nu, v) : FinLib.Vec(Bool, nu)}:
  match m:
    case 0n:
      Logic.bool_absurd(hne,
        {targets_of_heads_go(nu, 0n, heads, head_tgt) == Environment.singleton_mask(nu, v) : FinLib.Vec(Bool, nu)})
    case 1n+k:
      match heads head_tgt:
        case FinLib.Cell{False{}, th} FinLib.Cell{_, tt}:
          %Equal.sym(FinLib.Vec(Bool, nu),
             Primitives.mask_union(nu, vec_false(nu), targets_of_heads_go(nu, k, th, tt)),
             targets_of_heads_go(nu, k, th, tt),
             mask_union_false_l(nu, targets_of_heads_go(nu, k, th, tt))) :
            {_ == Environment.singleton_mask(nu, v) : FinLib.Vec(Bool, nu)}
          targets_of_singletons_nonempty(nu, k, th, tt, v, hs, hne)
        case FinLib.Cell{True{}, th} FinLib.Cell{tgt, tt}:
          +st: FinLib.Vec(Bool, nu) = Environment.singleton_mask(nu, tgt)
          +sv: FinLib.Vec(Bool, nu) = Environment.singleton_mask(nu, v)
          +hs_tl: {singletons_go(nu, k, th, tt, Some{sv}) == True{} : Bool} =
            Logic.and_right(Primitives.mask_eq(nu, st, sv), singletons_go(nu, k, th, tt, Some{sv}), hs)
          %Equal.sym(FinLib.Vec(Bool, nu), st, sv,
             mask_eq_sound(nu, st, sv,
               Logic.and_left(Primitives.mask_eq(nu, st, sv), singletons_go(nu, k, th, tt, Some{sv}), hs))) :
            {Primitives.mask_union(nu, _, targets_of_heads_go(nu, k, th, tt)) == sv : FinLib.Vec(Bool, nu)}
          targets_of_singletons_step(nu, k, th, tt, v, is_empty_mask(k, th), {==},
            hne_k => targets_of_singletons_nonempty(nu, k, th, tt, v, hs_tl, hne_k))

def guarded_singleton_mp_step(+nu: Nat, +m: Nat, +heads: FinLib.Vec(Bool, m),
    +head_tgt: FinLib.Vec(FinLib.At(nu), m), +v: FinLib.At(nu),
    +e: Bool, +he: {is_empty_mask(m, heads) == e : Bool},
    +hg: {guarded_go(nu, m, heads, targets_of_heads_go(nu, m, heads, head_tgt),
            Some{Environment.singleton_mask(nu, v)}) == True{} : Bool}) ->
    {singletons_go(nu, m, heads, head_tgt, Some{Environment.singleton_mask(nu, v)}) == True{} : Bool}:
  match e:
    case True{}: singletons_of_empty_heads(nu, m, heads, head_tgt, Some{Environment.singleton_mask(nu, v)}, he)
    case False{}:
      +heqm: {Primitives.mask_eq(nu, targets_of_heads_go(nu, m, heads, head_tgt),
                Environment.singleton_mask(nu, v)) == True{} : Bool} =
        %he : {guarded_from(nu, _, targets_of_heads_go(nu, m, heads, head_tgt),
                 Some{Environment.singleton_mask(nu, v)}) == True{} : Bool}
        hg
      +hsub: {Primitives.mask_subset(nu, targets_of_heads_go(nu, m, heads, head_tgt),
                Environment.singleton_mask(nu, v)) == True{} : Bool} =
        %Equal.sym(FinLib.Vec(Bool, nu), targets_of_heads_go(nu, m, heads, head_tgt),
           Environment.singleton_mask(nu, v),
           mask_eq_sound(nu, targets_of_heads_go(nu, m, heads, head_tgt),
             Environment.singleton_mask(nu, v), heqm)) :
          {Primitives.mask_subset(nu, _, Environment.singleton_mask(nu, v)) == True{} : Bool}
        mask_subset_refl(nu, Environment.singleton_mask(nu, v))
      singletons_of_targets_subset(nu, m, heads, head_tgt, v, hsub)

def guarded_singleton_mpr_step(+nu: Nat, +m: Nat, +heads: FinLib.Vec(Bool, m),
    +head_tgt: FinLib.Vec(FinLib.At(nu), m), +v: FinLib.At(nu),
    +e: Bool, +he: {is_empty_mask(m, heads) == e : Bool},
    +hs: {singletons_go(nu, m, heads, head_tgt, Some{Environment.singleton_mask(nu, v)}) == True{} : Bool}) ->
    {guarded_go(nu, m, heads, targets_of_heads_go(nu, m, heads, head_tgt),
       Some{Environment.singleton_mask(nu, v)}) == True{} : Bool}:
  match e:
    case True{}:
      %Equal.sym(Bool, is_empty_mask(m, heads), True{}, he) :
        {guarded_from(nu, _, targets_of_heads_go(nu, m, heads, head_tgt),
           Some{Environment.singleton_mask(nu, v)}) == True{} : Bool}
      {==}
    case False{}:
      %Equal.sym(Bool, is_empty_mask(m, heads), False{}, he) :
        {guarded_from(nu, _, targets_of_heads_go(nu, m, heads, head_tgt),
           Some{Environment.singleton_mask(nu, v)}) == True{} : Bool}
      mask_eq_complete(nu, targets_of_heads_go(nu, m, heads, head_tgt),
        Environment.singleton_mask(nu, v),
        targets_of_singletons_nonempty(nu, m, heads, head_tgt, v, hs, he))

def bool_eq_of_iff(+a: Bool, +b: Bool,
    ab: {a == True{} : Bool} -> {b == True{} : Bool},
    ba: {b == True{} : Bool} -> {a == True{} : Bool}) -> {a == b : Bool}:
  match a b:
    case False{} False{}: {==}
    case True{} True{}: {==}
    case True{} False{}: Logic.false_eq_true_absurd(ab({==}), {True{} == False{} : Bool})
    case False{} True{}: Logic.false_eq_true_absurd(ba({==}), {False{} == True{} : Bool})

def aggregate_iff_singletons_of_shape(+nu: Nat, +m: Nat, +heads: FinLib.Vec(Bool, m),
    +head_tgt: FinLib.Vec(FinLib.At(nu), m), +r: FinLib.Vec(Bool, nu), sh: ScalarShape<nu, r>) ->
    {guarded_go(nu, m, heads, targets_of_heads_go(nu, m, heads, head_tgt), Some{r}) ==
     singletons_go(nu, m, heads, head_tgt, Some{r}) : Bool}:
  match sh:
    case SEmptyMask{eq}:
      %Equal.sym(FinLib.Vec(Bool, nu), r, vec_false(nu), eq) :
        {guarded_go(nu, m, heads, targets_of_heads_go(nu, m, heads, head_tgt), Some{_}) ==
         singletons_go(nu, m, heads, head_tgt, Some{_}) : Bool}
      Equal.trans(Bool,
        guarded_go(nu, m, heads, targets_of_heads_go(nu, m, heads, head_tgt), Some{vec_false(nu)}),
        is_empty_mask(m, heads),
        singletons_go(nu, m, heads, head_tgt, Some{vec_false(nu)}),
        guarded_go_vec_false_step(nu, m, heads, head_tgt, is_empty_mask(m, heads), {==}),
        Equal.sym(Bool, singletons_go(nu, m, heads, head_tgt, Some{vec_false(nu)}),
          is_empty_mask(m, heads), singletons_go_vec_false(nu, m, heads, head_tgt)))
    case SSingleMask{v, eq}:
      %Equal.sym(FinLib.Vec(Bool, nu), r, Environment.singleton_mask(nu, v), eq) :
        {guarded_go(nu, m, heads, targets_of_heads_go(nu, m, heads, head_tgt), Some{_}) ==
         singletons_go(nu, m, heads, head_tgt, Some{_}) : Bool}
      bool_eq_of_iff(
        guarded_go(nu, m, heads, targets_of_heads_go(nu, m, heads, head_tgt),
          Some{Environment.singleton_mask(nu, v)}),
        singletons_go(nu, m, heads, head_tgt, Some{Environment.singleton_mask(nu, v)}),
        hg => guarded_singleton_mp_step(nu, m, heads, head_tgt, v, is_empty_mask(m, heads), {==}, hg),
        hs => guarded_singleton_mpr_step(nu, m, heads, head_tgt, v, is_empty_mask(m, heads), {==}, hs))

# Law 11 (InitializerBounds.aggregate_iff_singletons).
# [proof->req~behavioral-initializer-contract~1]
def aggregate_iff_singletons_scalar(+nu: Nat, +heads: FinLib.Vec(Bool, nu),
    +head_tgt: FinLib.Vec(FinLib.At(nu), nu), +rhs: Maybe<&2, FinLib.Vec(Bool, nu)>,
    +hscalar: {maybe_card_le_one(nu, rhs) == True{} : Bool}) ->
    {guarded_bool(nu, heads, targets_of_heads(nu, heads, head_tgt), rhs) ==
     singletons_bool(nu, heads, head_tgt, rhs) : Bool}:
  match rhs:
    case None{}:
      Equal.trans(Bool,
        guarded_go(nu, nu, heads, targets_of_heads_go(nu, nu, heads, head_tgt), None{}),
        is_empty_mask(nu, heads), singletons_go(nu, nu, heads, head_tgt, None{}),
        guarded_go_none(nu, nu, heads, targets_of_heads_go(nu, nu, heads, head_tgt)),
        Equal.sym(Bool, singletons_go(nu, nu, heads, head_tgt, None{}),
          is_empty_mask(nu, heads), singletons_go_none(nu, nu, heads, head_tgt)))
    case Some{r}:
      aggregate_iff_singletons_of_shape(nu, nu, heads, head_tgt, r, decompose_scalar(nu, r, hscalar))

def aggregate_iff_singletons_head_bound_go(+nu: Nat, +m: Nat, +heads: FinLib.Vec(Bool, m),
    +head_tgt: FinLib.Vec(FinLib.At(nu), m), +rhs: Maybe<&2, FinLib.Vec(Bool, nu)>,
    +hcard: {card_le_one(m, heads) == True{} : Bool}) ->
    {guarded_go(nu, m, heads, targets_of_heads_go(nu, m, heads, head_tgt), rhs) ==
     singletons_go(nu, m, heads, head_tgt, rhs) : Bool}:
  match m:
    case 0n:
      match heads head_tgt:
        case FinLib.VNil{} FinLib.VNil{}: {==}
    case 1n+k:
      match heads head_tgt:
        case FinLib.Cell{False{}, th} FinLib.Cell{_, tt}:
          %Equal.sym(FinLib.Vec(Bool, nu),
             Primitives.mask_union(nu, vec_false(nu), targets_of_heads_go(nu, k, th, tt)),
             targets_of_heads_go(nu, k, th, tt),
             mask_union_false_l(nu, targets_of_heads_go(nu, k, th, tt))) :
            {guarded_go(nu, k, th, _, rhs) == singletons_go(nu, k, th, tt, rhs) : Bool}
          aggregate_iff_singletons_head_bound_go(nu, k, th, tt, rhs, hcard)
        case FinLib.Cell{True{}, th} FinLib.Cell{tgt, tt}:
          +he_th: {is_empty_mask(k, th) == True{} : Bool} =
            %Equal.sym(FinLib.Vec(Bool, k), th, vec_false(k), count_zero_eq_false(k, th, hcard)) :
              {is_empty_mask(k, _) == True{} : Bool}
            is_empty_mask_vec_false(k)
          %Equal.sym(FinLib.Vec(Bool, nu), targets_of_heads_go(nu, k, th, tt), vec_false(nu),
             targets_of_empty_heads(nu, k, th, tt, he_th)) :
            {maybe_mask_eq(nu, rhs, Primitives.mask_union(nu, Environment.singleton_mask(nu, tgt), _)) ==
             Bool.and(maybe_mask_eq(nu, rhs, Environment.singleton_mask(nu, tgt)),
               singletons_go(nu, k, th, tt, rhs)) : Bool}
          %Equal.sym(FinLib.Vec(Bool, nu),
             Primitives.mask_union(nu, Environment.singleton_mask(nu, tgt), vec_false(nu)),
             Environment.singleton_mask(nu, tgt),
             mask_union_false_r(nu, Environment.singleton_mask(nu, tgt))) :
            {maybe_mask_eq(nu, rhs, _) ==
             Bool.and(maybe_mask_eq(nu, rhs, Environment.singleton_mask(nu, tgt)),
               singletons_go(nu, k, th, tt, rhs)) : Bool}
          %Equal.sym(Bool, singletons_go(nu, k, th, tt, rhs), True{},
             singletons_of_empty_heads(nu, k, th, tt, rhs, he_th)) :
            {maybe_mask_eq(nu, rhs, Environment.singleton_mask(nu, tgt)) ==
             Bool.and(maybe_mask_eq(nu, rhs, Environment.singleton_mask(nu, tgt)), _) : Bool}
          Equal.sym(Bool,
            Bool.and(maybe_mask_eq(nu, rhs, Environment.singleton_mask(nu, tgt)), True{}),
            maybe_mask_eq(nu, rhs, Environment.singleton_mask(nu, tgt)),
            Lifetime.bool_and_true_r(maybe_mask_eq(nu, rhs, Environment.singleton_mask(nu, tgt))))

# Law 12 (InitializerBounds.aggregate_iff_singletons_of_head_bound).
# [proof->req~behavioral-initializer-contract~1]
def aggregate_iff_singletons_head_bound(+nu: Nat, +heads: FinLib.Vec(Bool, nu),
    +head_tgt: FinLib.Vec(FinLib.At(nu), nu), +rhs: Maybe<&2, FinLib.Vec(Bool, nu)>,
    +hcard: {card_le_one(nu, heads) == True{} : Bool}) ->
    {guarded_bool(nu, heads, targets_of_heads(nu, heads, head_tgt), rhs) ==
     singletons_bool(nu, heads, head_tgt, rhs) : Bool}:
  aggregate_iff_singletons_head_bound_go(nu, nu, heads, head_tgt, rhs, hcard)

# ---------------------------------------------------------------------------
# 8. Law 19: Finality — births-only iff every-live under within-life stability
# ---------------------------------------------------------------------------

def maybe_fin_eq_sound(+nu: Nat, +a: Maybe<&2, FinLib.At(nu)>,
    +b: Maybe<&2, FinLib.At(nu)>, +h: {maybe_fin_eq(nu, a, b) == True{} : Bool}) ->
    {a == b : Maybe<&2, FinLib.At(nu)>}:
  match a b:
    case None{} None{}: {==}
    case None{} Some{y}: Logic.false_eq_true_absurd(h, {None{} == Some{y} : Maybe<&2, FinLib.At(nu)>})
    case Some{x} None{}: Logic.false_eq_true_absurd(h, {Some{x} == None{} : Maybe<&2, FinLib.At(nu)>})
    case Some{x} Some{y}: Equal.cong(FinLib.At(nu), Maybe<&2, FinLib.At(nu)>, u => Some{u}, x, y, FinLib.fin_eq_sound(nu, x, y, h))

def every_live_eq_last(+nu: Nat, +last: Nat, +loop: FinLib.At(1n+last), +H: Lifetime.Sig(last),
    +val: FinLib.Vec(FinLib.At(nu), 1n+last), +rhs: FinLib.Vec(Maybe<&2, FinLib.At(nu)>, 1n+last),
    +p: Nat, +hev: {every_live_eq_upto(nu, last, loop, H, val, rhs, p) == True{} : Bool}) ->
    {Logic.imp_bool(Lifetime.sig_at(last, loop, H, p), eq_at_time(nu, last, loop, val, rhs, p)) == True{} : Bool}:
  match p:
    case 0n: hev
    case 1n+q:
      Logic.and_right(every_live_eq_upto(nu, last, loop, H, val, rhs, q),
        Logic.imp_bool(Lifetime.sig_at(last, loop, H, 1n+q), eq_at_time(nu, last, loop, val, rhs, 1n+q)), hev)

def eq_transport_step(+nu: Nat, +last: Nat, +loop: FinLib.At(1n+last),
    +val: FinLib.Vec(FinLib.At(nu), 1n+last), +rhs: FinLib.Vec(Maybe<&2, FinLib.At(nu)>, 1n+last),
    +p: Nat, +heqp: {eq_at_time(nu, last, loop, val, rhs, p) == True{} : Bool},
    +hv: {val_at(nu, last, loop, val, p) == val_at(nu, last, loop, val, 1n+p) : FinLib.At(nu)},
    +hr: {rhs_fin_at(nu, last, loop, rhs, p) == rhs_fin_at(nu, last, loop, rhs, 1n+p) : Maybe<&2, FinLib.At(nu)>}) ->
    {eq_at_time(nu, last, loop, val, rhs, 1n+p) == True{} : Bool}:
  %hv : {maybe_fin_eq(nu, rhs_fin_at(nu, last, loop, rhs, 1n+p), Some{_}) == True{} : Bool}
  %hr : {maybe_fin_eq(nu, _, Some{val_at(nu, last, loop, val, p)}) == True{} : Bool}
  heqp

def finalref_step_eq(+nu: Nat, +last: Nat, +loop: FinLib.At(1n+last), +H: Lifetime.Sig(last),
    +val: FinLib.Vec(FinLib.At(nu), 1n+last), +rhs: FinLib.Vec(Maybe<&2, FinLib.At(nu)>, 1n+last),
    +p: Nat, +ev_p: Bool, +h1: Bool, +h0: Bool,
    +hev_p: {every_live_eq_upto(nu, last, loop, H, val, rhs, p) == ev_p : Bool},
    +hh1: {Lifetime.sig_at(last, loop, H, 1n+p) == h1 : Bool},
    +hh0: {Lifetime.sig_at(last, loop, H, p) == h0 : Bool},
    +hv_step: {Logic.imp_bool(Bool.and(Lifetime.sig_at(last, loop, H, p), Lifetime.sig_at(last, loop, H, 1n+p)),
                 FinLib.fin_eq(nu, val_at(nu, last, loop, val, p), val_at(nu, last, loop, val, 1n+p))) == True{} : Bool},
    +hr_step: {Logic.imp_bool(Bool.and(Lifetime.sig_at(last, loop, H, p), Lifetime.sig_at(last, loop, H, 1n+p)),
                 maybe_fin_eq(nu, rhs_fin_at(nu, last, loop, rhs, p), rhs_fin_at(nu, last, loop, rhs, 1n+p))) == True{} : Bool}) ->
    {Bool.and(ev_p, Logic.imp_bool(Bool.and(h1, Bool.not(h0)), eq_at_time(nu, last, loop, val, rhs, 1n+p))) ==
     Bool.and(ev_p, Logic.imp_bool(h1, eq_at_time(nu, last, loop, val, rhs, 1n+p))) : Bool}:
  match ev_p h1 h0:
    case False{} _ _: {==}
    case True{} False{} _: {==}
    case True{} True{} False{}: {==}
    case True{} True{} True{}:
      +hb: {Bool.and(Lifetime.sig_at(last, loop, H, p), Lifetime.sig_at(last, loop, H, 1n+p)) == True{} : Bool} =
        Logic.and_join(Lifetime.sig_at(last, loop, H, p), Lifetime.sig_at(last, loop, H, 1n+p), hh0, hh1)
      Equal.sym(Bool, eq_at_time(nu, last, loop, val, rhs, 1n+p), True{},
        eq_transport_step(nu, last, loop, val, rhs, p,
          Logic.imp_sound(Lifetime.sig_at(last, loop, H, p), eq_at_time(nu, last, loop, val, rhs, p),
            every_live_eq_last(nu, last, loop, H, val, rhs, p, hev_p), hh0),
          FinLib.fin_eq_sound(nu, val_at(nu, last, loop, val, p), val_at(nu, last, loop, val, 1n+p),
            Logic.imp_sound(Bool.and(Lifetime.sig_at(last, loop, H, p), Lifetime.sig_at(last, loop, H, 1n+p)),
              FinLib.fin_eq(nu, val_at(nu, last, loop, val, p), val_at(nu, last, loop, val, 1n+p)), hv_step, hb)),
          maybe_fin_eq_sound(nu, rhs_fin_at(nu, last, loop, rhs, p), rhs_fin_at(nu, last, loop, rhs, 1n+p),
            Logic.imp_sound(Bool.and(Lifetime.sig_at(last, loop, H, p), Lifetime.sig_at(last, loop, H, 1n+p)),
              maybe_fin_eq(nu, rhs_fin_at(nu, last, loop, rhs, p), rhs_fin_at(nu, last, loop, rhs, 1n+p)), hr_step, hb))))

# Law 19 (InitializerFinality.births_iff_every).
# [proof->req~behavioral-modifiers~1]
def finalref_births_iff_every(+nu: Nat, +last: Nat, +loop: FinLib.At(1n+last), +H: Lifetime.Sig(last),
    +val: FinLib.Vec(FinLib.At(nu), 1n+last), +rhs: FinLib.Vec(Maybe<&2, FinLib.At(nu)>, 1n+last),
    +t: Nat,
    +hval: {finalref_stable_upto(nu, last, loop, H, val, t) == True{} : Bool},
    +hrhs: {rhs_stable_upto(nu, last, loop, H, rhs, t) == True{} : Bool}) ->
    {all_births_eq_upto(nu, last, loop, H, val, rhs, t) ==
     every_live_eq_upto(nu, last, loop, H, val, rhs, t) : Bool}:
  match t:
    case 0n: {==}
    case 1n+p:
      +vs: Bool = Logic.imp_bool(Bool.and(Lifetime.sig_at(last, loop, H, p), Lifetime.sig_at(last, loop, H, 1n+p)),
                    FinLib.fin_eq(nu, val_at(nu, last, loop, val, p), val_at(nu, last, loop, val, 1n+p)))
      +rs: Bool = Logic.imp_bool(Bool.and(Lifetime.sig_at(last, loop, H, p), Lifetime.sig_at(last, loop, H, 1n+p)),
                    maybe_fin_eq(nu, rhs_fin_at(nu, last, loop, rhs, p), rhs_fin_at(nu, last, loop, rhs, 1n+p)))
      +ih: {all_births_eq_upto(nu, last, loop, H, val, rhs, p) ==
            every_live_eq_upto(nu, last, loop, H, val, rhs, p) : Bool} =
        finalref_births_iff_every(nu, last, loop, H, val, rhs, p,
          Logic.and_left(finalref_stable_upto(nu, last, loop, H, val, p), vs, hval),
          Logic.and_left(rhs_stable_upto(nu, last, loop, H, rhs, p), rs, hrhs))
      %Equal.sym(Bool, all_births_eq_upto(nu, last, loop, H, val, rhs, p),
         every_live_eq_upto(nu, last, loop, H, val, rhs, p), ih) :
        {Bool.and(_, Logic.imp_bool(starts_sig_at(last, loop, H, 1n+p), eq_at_time(nu, last, loop, val, rhs, 1n+p))) ==
         Bool.and(every_live_eq_upto(nu, last, loop, H, val, rhs, p),
           Logic.imp_bool(Lifetime.sig_at(last, loop, H, 1n+p), eq_at_time(nu, last, loop, val, rhs, 1n+p))) : Bool}
      finalref_step_eq(nu, last, loop, H, val, rhs, p,
        every_live_eq_upto(nu, last, loop, H, val, rhs, p),
        Lifetime.sig_at(last, loop, H, 1n+p), Lifetime.sig_at(last, loop, H, p),
        {==}, {==}, {==},
        Logic.and_right(finalref_stable_upto(nu, last, loop, H, val, p), vs, hval),
        Logic.and_right(rhs_stable_upto(nu, last, loop, H, rhs, p), rs, hrhs))
