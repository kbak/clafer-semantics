import Base
import ../../../Common/Logic.bend as Logic
import ../../../Common/Int.bend as IntLib
import ../../../Common/Fin.bend as FinLib
import ../FormulasIntegers/Integers.bend as Integers

# Resolved partial primitive expressions and captured-vs-static observation
# agreement over finite identity pools and unbounded IntLib.Integer.
# Canonical Lean references:
#   Clafer/Behavioral/CapturedStatic.lean
#   Clafer/Behavioral/PrimitiveExpression.lean
#   Clafer/Behavioral/StaticObservation.lean
#   Clafer/Behavioral/PrimitiveExpressionExamples.lean
#   docs/behavioral-structure.md

# ---------------------------------------------------------------------------
# Data-first state, captured/static environments, and expression ASTs
# ---------------------------------------------------------------------------

# [impl->req~behavioral-reference-atoms~1]
type PrimState<-nu: Nat> is Data:
  PrimState{
    +tags: FinLib.Vec(Integers.IntTag, nu),
    +sets: List<&2, FinLib.Vec(Bool, nu)>,
    +occ_lists: List<&2, List<&2, Maybe<&2, IntLib.Integer>>>
  }

def state_tags(-nu: Nat, st: PrimState<nu>) -> FinLib.Vec(Integers.IntTag, nu):
  match st:
    case PrimState{tags, _, _}: tags

def state_sets(-nu: Nat, st: PrimState<nu>) -> List<&2, FinLib.Vec(Bool, nu)>:
  match st:
    case PrimState{_, sets, _}: sets

def state_occ_lists(-nu: Nat, st: PrimState<nu>) ->
    List<&2, List<&2, Maybe<&2, IntLib.Integer>>>:
  match st:
    case PrimState{_, _, occ_lists}: occ_lists

# Captured behavioral environment retaining `this` and set-valued lexical locals.
# [impl->req~behavioral-environments~1]
type CapEnv<-nu: Nat> is Data:
  CapEnv{+this_obj: FinLib.At(nu), +locals: List<&2, FinLib.Vec(Bool, nu)>}

# Singleton static environment retaining `this` and single-identity lexical locals.
# [impl->req~behavioral-environments~1]
type StaticEnv<-nu: Nat> is Data:
  StaticEnv{+this_obj: FinLib.At(nu), +locals: List<&2, FinLib.At(nu)>}

def cap_this(-nu: Nat, cenv: CapEnv<nu>) -> FinLib.At(nu):
  match cenv:
    case CapEnv{this_obj, _}: this_obj

def static_this(-nu: Nat, senv: StaticEnv<nu>) -> FinLib.At(nu):
  match senv:
    case StaticEnv{this_obj, _}: this_obj

# [impl->req~behavioral-environments~1]
def closed_cap_env(+nu: Nat, +this_obj: FinLib.At(nu)) -> CapEnv<nu>:
  CapEnv{this_obj, Nil{}}

# [impl->req~behavioral-environments~1]
def push_cap_env(+nu: Nat, +cenv: CapEnv<nu>, +mask: FinLib.Vec(Bool, nu)) -> CapEnv<nu>:
  match cenv:
    case CapEnv{this_obj, locals}: CapEnv{this_obj, mask <> locals}

# [impl->req~behavioral-environments~1]
def push_cap_singleton(+nu: Nat, +cenv: CapEnv<nu>, +u: FinLib.At(nu)) -> CapEnv<nu>:
  push_cap_env(nu, cenv, Integers.singleton_mask(nu, u))

# [impl->req~behavioral-environments~1]
def closed_static_env(+nu: Nat, +this_obj: FinLib.At(nu)) -> StaticEnv<nu>:
  StaticEnv{this_obj, Nil{}}

# [impl->req~behavioral-environments~1]
def push_static_env(+nu: Nat, +senv: StaticEnv<nu>, +u: FinLib.At(nu)) -> StaticEnv<nu>:
  match senv:
    case StaticEnv{this_obj, locals}: StaticEnv{this_obj, u <> locals}

# Resolved partial collection expressions (PrimitiveExpression.CollectionExpr).
# [impl->req~behavioral-reference-atoms~1]
type ColExpr is Data:
  CSet{+id: Nat}
  CLocal{+idx: Nat}
  CThis{}
  CEmpty{}
  CExtreme{+op: Integers.ExtremeOp, +e: ColExpr}
  CUnion{+a: ColExpr, +b: ColExpr}
  CInter{+a: ColExpr, +b: ColExpr}
  CDiff{+a: ColExpr, +b: ColExpr}

# Resolved partial integer expressions (PrimitiveExpression.IntegerExpr).
# Conversion (ICoerce), strict extraction (IExtract), and occurrence folds (IFold)
# remain explicit separate constructors.
# [impl->req~behavioral-reference-atoms~1]
# [impl->req~behavioral-integer-coercion~1]
# [impl->req~behavioral-integer-arithmetic~1]
# [impl->req~behavioral-integer-aggregates~1]
type IntExpr is Data:
  ILit{+z: IntLib.Integer}
  ICoerce{+e: ColExpr}
  IExtract{+e: ColExpr}
  ICard{+e: ColExpr}
  IBin{+op: Integers.BinOp, +a: IntExpr, +b: IntExpr}
  INeg{+e: IntExpr}
  IFold{+op: Integers.FoldOp, +occ_id: Nat}

# Resolved partial primitive atoms (PrimitiveExpression.Atom + strict PNot).
# [impl->req~behavioral-reference-atoms~1]
type PrimAtom is Data:
  PInhabited{+e: ColExpr}
  PColEq{+a: ColExpr, +b: ColExpr}
  PSubset{+a: ColExpr, +b: ColExpr}
  PIntEq{+a: IntExpr, +b: IntExpr}
  PIntLt{+a: IntExpr, +b: IntExpr}
  PNot{+p: PrimAtom}

# ---------------------------------------------------------------------------
# Finite bitmask set operations, lookups, and singleton capture
# ---------------------------------------------------------------------------

type MaskBinOp is Data:
  MUnion{}
  MInter{}
  MDiff{}

type MaskRelOp is Data:
  MEq{}
  MSub{}

type IntRelOp is Data:
  IEq{}
  ILt{}

def bool_bin_op(+op: MaskBinOp, +ha: Bool, +hb: Bool) -> Bool:
  match op:
    case MUnion{}: Bool.or(ha, hb)
    case MInter{}: Bool.and(ha, hb)
    case MDiff{}: Bool.and(ha, Bool.not(hb))

def mask_bin(+nu: Nat, +op: MaskBinOp, +a: FinLib.Vec(Bool, nu),
    +b: FinLib.Vec(Bool, nu)) -> FinLib.Vec(Bool, nu):
  match nu:
    case 0n: FinLib.VNil{}
    case 1n+p:
      match a b:
        case FinLib.Cell{ha, ta} FinLib.Cell{hb, tb}:
          FinLib.Cell{bool_bin_op(op, ha, hb), mask_bin(p, op, ta, tb)}

# [impl->req~behavioral-reference-atoms~1]
def mask_union(+nu: Nat, +a: FinLib.Vec(Bool, nu), +b: FinLib.Vec(Bool, nu)) ->
    FinLib.Vec(Bool, nu):
  mask_bin(nu, MUnion{}, a, b)

# [impl->req~behavioral-reference-atoms~1]
def mask_inter(+nu: Nat, +a: FinLib.Vec(Bool, nu), +b: FinLib.Vec(Bool, nu)) ->
    FinLib.Vec(Bool, nu):
  mask_bin(nu, MInter{}, a, b)

# [impl->req~behavioral-reference-atoms~1]
def mask_diff(+nu: Nat, +a: FinLib.Vec(Bool, nu), +b: FinLib.Vec(Bool, nu)) ->
    FinLib.Vec(Bool, nu):
  mask_bin(nu, MDiff{}, a, b)

def bool_rel_op(+op: MaskRelOp, +ha: Bool, +hb: Bool) -> Bool:
  match op:
    case MEq{}: Logic.bool_eq(ha, hb)
    case MSub{}: Logic.imp_bool(ha, hb)

def mask_rel(+nu: Nat, +op: MaskRelOp, +a: FinLib.Vec(Bool, nu),
    +b: FinLib.Vec(Bool, nu)) -> Bool:
  match nu:
    case 0n: True{}
    case 1n+p:
      match a b:
        case FinLib.Cell{ha, ta} FinLib.Cell{hb, tb}:
          Bool.and(bool_rel_op(op, ha, hb), mask_rel(p, op, ta, tb))

# [impl->req~behavioral-reference-atoms~1]
def mask_inhabited(+nu: Nat, +a: FinLib.Vec(Bool, nu)) -> Bool:
  FinLib.vec_any_true(nu, a)

# [impl->req~behavioral-reference-atoms~1]
def mask_eq(+nu: Nat, +a: FinLib.Vec(Bool, nu), +b: FinLib.Vec(Bool, nu)) -> Bool:
  mask_rel(nu, MEq{}, a, b)

# [impl->req~behavioral-reference-atoms~1]
def mask_subset(+nu: Nat, +a: FinLib.Vec(Bool, nu), +b: FinLib.Vec(Bool, nu)) -> Bool:
  mask_rel(nu, MSub{}, a, b)

# [impl->req~behavioral-reference-atoms~1]
def mask_card(+nu: Nat, +a: FinLib.Vec(Bool, nu)) -> IntLib.Integer:
  IntLib.of_nat(FinLib.count_true(nu, a))

def nth_list(-A: Data, +xs: List<&2, A>, +idx: Nat) -> Maybe<&2, A>:
  match xs idx:
    case Nil{} _: None{}
    case h <> _ 0n: Some{h}
    case _ <> t 1n+p: nth_list(A, t, p)

# [impl->req~behavioral-environments~1]
def lookup_cap(+nu: Nat, +cenv: CapEnv<nu>, +idx: Nat) -> Maybe<&2, FinLib.Vec(Bool, nu)>:
  match cenv:
    case CapEnv{_, locals}: nth_list(FinLib.Vec(Bool, nu), locals, idx)

# [impl->req~behavioral-environments~1]
def lookup_static(+nu: Nat, +senv: StaticEnv<nu>, +idx: Nat) -> Maybe<&2, FinLib.At(nu)>:
  match senv:
    case StaticEnv{_, locals}: nth_list(FinLib.At(nu), locals, idx)

def maybe_singleton(+nu: Nat, +mu: Maybe<&2, FinLib.At(nu)>) ->
    Maybe<&2, FinLib.Vec(Bool, nu)>:
  match mu:
    case None{}: None{}
    case Some{u}: Some{Integers.singleton_mask(nu, u)}

def capture_locals(+nu: Nat, +xs: List<&2, FinLib.At(nu)>) ->
    List<&2, FinLib.Vec(Bool, nu)>:
  match xs:
    case Nil{}: Nil{}
    case u <> rest: Integers.singleton_mask(nu, u) <> capture_locals(nu, rest)

# Concrete singleton capture of a static environment (CapturedStatic.capture).
# [impl->req~behavioral-environments~1]
# [impl->req~behavioral-reference-atoms~1]
def capture_env(+nu: Nat, +senv: StaticEnv<nu>) -> CapEnv<nu>:
  match senv:
    case StaticEnv{this_obj, locals}: CapEnv{this_obj, capture_locals(nu, locals)}

# ---------------------------------------------------------------------------
# Strict partial lifting helpers
# ---------------------------------------------------------------------------

def lift2_mask_bin(+nu: Nat, +op: MaskBinOp, +ma: Maybe<&2, FinLib.Vec(Bool, nu)>,
    +mb: Maybe<&2, FinLib.Vec(Bool, nu)>) -> Maybe<&2, FinLib.Vec(Bool, nu)>:
  match ma:
    case None{}: None{}
    case Some{a}:
      match mb:
        case None{}: None{}
        case Some{b}: Some{mask_bin(nu, op, a, b)}

def lift2_mask_rel(+nu: Nat, +op: MaskRelOp, +ma: Maybe<&2, FinLib.Vec(Bool, nu)>,
    +mb: Maybe<&2, FinLib.Vec(Bool, nu)>) -> Maybe<&2, Bool>:
  match ma:
    case None{}: None{}
    case Some{a}:
      match mb:
        case None{}: None{}
        case Some{b}: Some{mask_rel(nu, op, a, b)}

def apply_int_rel(+op: IntRelOp, +a: IntLib.Integer, +b: IntLib.Integer) -> Bool:
  match op:
    case IEq{}: IntLib.int_eq(a, b)
    case ILt{}: IntLib.int_lt_bool(a, b)

def lift2_int_rel(+op: IntRelOp, +ma: Maybe<&2, IntLib.Integer>,
    +mb: Maybe<&2, IntLib.Integer>) -> Maybe<&2, Bool>:
  match ma:
    case None{}: None{}
    case Some{a}:
      match mb:
        case None{}: None{}
        case Some{b}: Some{apply_int_rel(op, a, b)}

def bind_col_extreme(+op: Integers.ExtremeOp, +nu: Nat,
    +tags: FinLib.Vec(Integers.IntTag, nu),
    +mm: Maybe<&2, FinLib.Vec(Bool, nu)>) -> Maybe<&2, FinLib.Vec(Bool, nu)>:
  match mm:
    case None{}: None{}
    case Some{mask}: Integers.select_extreme_mask(op, nu, tags, mask)

def extract_operand(+nu: Nat, +tags: FinLib.Vec(Integers.IntTag, nu),
    +mm: Maybe<&2, FinLib.Vec(Bool, nu)>) -> Maybe<&2, IntLib.Integer>:
  match mm:
    case None{}: None{}
    case Some{mask}: Integers.extract_int_strict(nu, tags, mask)

def card_operand(+nu: Nat, +mm: Maybe<&2, FinLib.Vec(Bool, nu)>) -> Maybe<&2, IntLib.Integer>:
  match mm:
    case None{}: None{}
    case Some{mask}: Some{mask_card(nu, mask)}

def eval_fold_lookup(+op: Integers.FoldOp,
    +moccs: Maybe<&2, List<&2, Maybe<&2, IntLib.Integer>>>) -> Maybe<&2, IntLib.Integer>:
  match moccs:
    case None{}: None{}
    case Some{occs}: Integers.eval_fold(op, occs)

def lift_inhabited(+nu: Nat, +mm: Maybe<&2, FinLib.Vec(Bool, nu)>) -> Maybe<&2, Bool>:
  match mm:
    case None{}: None{}
    case Some{mask}: Some{mask_inhabited(nu, mask)}

def lift_not(+mb: Maybe<&2, Bool>) -> Maybe<&2, Bool>:
  match mb:
    case None{}: None{}
    case Some{b}: Some{Bool.not(b)}

# ---------------------------------------------------------------------------
# Captured and static evaluators (PrimitiveExpression / CapturedStatic)
# ---------------------------------------------------------------------------

# [impl->req~behavioral-reference-atoms~1]
# [impl->req~behavioral-integer-aggregates~1]
def eval_col(+nu: Nat, +st: PrimState<nu>, +cenv: CapEnv<nu>, +e: ColExpr) ->
    Maybe<&2, FinLib.Vec(Bool, nu)>:
  match e:
    case CSet{id}: nth_list(FinLib.Vec(Bool, nu), state_sets(nu, st), id)
    case CLocal{idx}: lookup_cap(nu, cenv, idx)
    case CThis{}: Some{Integers.singleton_mask(nu, cap_this(nu, cenv))}
    case CEmpty{}: Some{Integers.vec_false(nu)}
    case CExtreme{op, sub}:
      bind_col_extreme(op, nu, state_tags(nu, st), eval_col(nu, st, cenv, sub))
    case CUnion{a, b}:
      lift2_mask_bin(nu, MUnion{}, eval_col(nu, st, cenv, a), eval_col(nu, st, cenv, b))
    case CInter{a, b}:
      lift2_mask_bin(nu, MInter{}, eval_col(nu, st, cenv, a), eval_col(nu, st, cenv, b))
    case CDiff{a, b}:
      lift2_mask_bin(nu, MDiff{}, eval_col(nu, st, cenv, a), eval_col(nu, st, cenv, b))

# Direct static collection evaluation resolving CLocal via StaticEnv singletons.
# [impl->req~behavioral-reference-atoms~1]
# [impl->req~behavioral-environments~1]
def eval_col_static(+nu: Nat, +st: PrimState<nu>, +senv: StaticEnv<nu>, +e: ColExpr) ->
    Maybe<&2, FinLib.Vec(Bool, nu)>:
  match e:
    case CSet{id}: nth_list(FinLib.Vec(Bool, nu), state_sets(nu, st), id)
    case CLocal{idx}: maybe_singleton(nu, lookup_static(nu, senv, idx))
    case CThis{}: Some{Integers.singleton_mask(nu, static_this(nu, senv))}
    case CEmpty{}: Some{Integers.vec_false(nu)}
    case CExtreme{op, sub}:
      bind_col_extreme(op, nu, state_tags(nu, st), eval_col_static(nu, st, senv, sub))
    case CUnion{a, b}:
      lift2_mask_bin(nu, MUnion{}, eval_col_static(nu, st, senv, a), eval_col_static(nu, st, senv, b))
    case CInter{a, b}:
      lift2_mask_bin(nu, MInter{}, eval_col_static(nu, st, senv, a), eval_col_static(nu, st, senv, b))
    case CDiff{a, b}:
      lift2_mask_bin(nu, MDiff{}, eval_col_static(nu, st, senv, a), eval_col_static(nu, st, senv, b))

# [impl->req~behavioral-reference-atoms~1]
# [impl->req~behavioral-integer-coercion~1]
# [impl->req~behavioral-integer-arithmetic~1]
# [impl->req~behavioral-integer-aggregates~1]
def eval_int(+nu: Nat, +st: PrimState<nu>, +cenv: CapEnv<nu>, +e: IntExpr) ->
    Maybe<&2, IntLib.Integer>:
  match e:
    case ILit{z}: Some{z}
    case ICoerce{sub}:
      Integers.coerce_operand(nu, state_tags(nu, st), eval_col(nu, st, cenv, sub))
    case IExtract{sub}:
      extract_operand(nu, state_tags(nu, st), eval_col(nu, st, cenv, sub))
    case ICard{sub}: card_operand(nu, eval_col(nu, st, cenv, sub))
    case IBin{op, a, b}:
      Integers.eval_bin(op, eval_int(nu, st, cenv, a), eval_int(nu, st, cenv, b))
    case INeg{sub}: Integers.eval_neg(eval_int(nu, st, cenv, sub))
    case IFold{op, occ_id}:
      eval_fold_lookup(op,
        nth_list(List<&2, Maybe<&2, IntLib.Integer>>, state_occ_lists(nu, st), occ_id))

# [impl->req~behavioral-reference-atoms~1]
# [impl->req~behavioral-environments~1]
def eval_int_static(+nu: Nat, +st: PrimState<nu>, +senv: StaticEnv<nu>, +e: IntExpr) ->
    Maybe<&2, IntLib.Integer>:
  match e:
    case ILit{z}: Some{z}
    case ICoerce{sub}:
      Integers.coerce_operand(nu, state_tags(nu, st), eval_col_static(nu, st, senv, sub))
    case IExtract{sub}:
      extract_operand(nu, state_tags(nu, st), eval_col_static(nu, st, senv, sub))
    case ICard{sub}: card_operand(nu, eval_col_static(nu, st, senv, sub))
    case IBin{op, a, b}:
      Integers.eval_bin(op, eval_int_static(nu, st, senv, a), eval_int_static(nu, st, senv, b))
    case INeg{sub}: Integers.eval_neg(eval_int_static(nu, st, senv, sub))
    case IFold{op, occ_id}:
      eval_fold_lookup(op,
        nth_list(List<&2, Maybe<&2, IntLib.Integer>>, state_occ_lists(nu, st), occ_id))

# Strict partial primitive atom evaluation: None{} propagates through every
# constructor and is never Booleanized.
# [impl->req~behavioral-reference-atoms~1]
def eval_prim_atom(+nu: Nat, +st: PrimState<nu>, +cenv: CapEnv<nu>, +a: PrimAtom) ->
    Maybe<&2, Bool>:
  match a:
    case PInhabited{e}: lift_inhabited(nu, eval_col(nu, st, cenv, e))
    case PColEq{x, y}:
      lift2_mask_rel(nu, MEq{}, eval_col(nu, st, cenv, x), eval_col(nu, st, cenv, y))
    case PSubset{x, y}:
      lift2_mask_rel(nu, MSub{}, eval_col(nu, st, cenv, x), eval_col(nu, st, cenv, y))
    case PIntEq{x, y}:
      lift2_int_rel(IEq{}, eval_int(nu, st, cenv, x), eval_int(nu, st, cenv, y))
    case PIntLt{x, y}:
      lift2_int_rel(ILt{}, eval_int(nu, st, cenv, x), eval_int(nu, st, cenv, y))
    case PNot{p}: lift_not(eval_prim_atom(nu, st, cenv, p))

# Direct static primitive atom evaluation over StaticEnv.
# [impl->req~behavioral-reference-atoms~1]
# [impl->req~behavioral-environments~1]
def eval_prim_atom_static(+nu: Nat, +st: PrimState<nu>, +senv: StaticEnv<nu>,
    +a: PrimAtom) -> Maybe<&2, Bool>:
  match a:
    case PInhabited{e}: lift_inhabited(nu, eval_col_static(nu, st, senv, e))
    case PColEq{x, y}:
      lift2_mask_rel(nu, MEq{}, eval_col_static(nu, st, senv, x), eval_col_static(nu, st, senv, y))
    case PSubset{x, y}:
      lift2_mask_rel(nu, MSub{}, eval_col_static(nu, st, senv, x), eval_col_static(nu, st, senv, y))
    case PIntEq{x, y}:
      lift2_int_rel(IEq{}, eval_int_static(nu, st, senv, x), eval_int_static(nu, st, senv, y))
    case PIntLt{x, y}:
      lift2_int_rel(ILt{}, eval_int_static(nu, st, senv, x), eval_int_static(nu, st, senv, y))
    case PNot{p}: lift_not(eval_prim_atom_static(nu, st, senv, p))

# ---------------------------------------------------------------------------
# Law 11: Captured-vs-static singleton agreement (CapturedStatic.agrees)
# ---------------------------------------------------------------------------

def congr_mask_bin(+nu: Nat, +op: MaskBinOp,
    +a1: Maybe<&2, FinLib.Vec(Bool, nu)>, +a2: Maybe<&2, FinLib.Vec(Bool, nu)>,
    +b1: Maybe<&2, FinLib.Vec(Bool, nu)>, +b2: Maybe<&2, FinLib.Vec(Bool, nu)>,
    ea: {a1 == a2 : Maybe<&2, FinLib.Vec(Bool, nu)>},
    eb: {b1 == b2 : Maybe<&2, FinLib.Vec(Bool, nu)>}) ->
    {lift2_mask_bin(nu, op, a1, b1) == lift2_mask_bin(nu, op, a2, b2) :
     Maybe<&2, FinLib.Vec(Bool, nu)>}:
  %ea : {lift2_mask_bin(nu, op, a1, b1) == lift2_mask_bin(nu, op, _, b2) :
         Maybe<&2, FinLib.Vec(Bool, nu)>}
  %eb : {lift2_mask_bin(nu, op, a1, b1) == lift2_mask_bin(nu, op, a1, _) :
         Maybe<&2, FinLib.Vec(Bool, nu)>}
  {==}

def congr_eval_bin(+op: Integers.BinOp,
    +a1: Maybe<&2, IntLib.Integer>, +a2: Maybe<&2, IntLib.Integer>,
    +b1: Maybe<&2, IntLib.Integer>, +b2: Maybe<&2, IntLib.Integer>,
    ea: {a1 == a2 : Maybe<&2, IntLib.Integer>},
    eb: {b1 == b2 : Maybe<&2, IntLib.Integer>}) ->
    {Integers.eval_bin(op, a1, b1) == Integers.eval_bin(op, a2, b2) :
     Maybe<&2, IntLib.Integer>}:
  %ea : {Integers.eval_bin(op, a1, b1) == Integers.eval_bin(op, _, b2) : Maybe<&2, IntLib.Integer>}
  %eb : {Integers.eval_bin(op, a1, b1) == Integers.eval_bin(op, a1, _) : Maybe<&2, IntLib.Integer>}
  {==}

def congr_mask_rel(+nu: Nat, +op: MaskRelOp,
    +a1: Maybe<&2, FinLib.Vec(Bool, nu)>, +a2: Maybe<&2, FinLib.Vec(Bool, nu)>,
    +b1: Maybe<&2, FinLib.Vec(Bool, nu)>, +b2: Maybe<&2, FinLib.Vec(Bool, nu)>,
    ea: {a1 == a2 : Maybe<&2, FinLib.Vec(Bool, nu)>},
    eb: {b1 == b2 : Maybe<&2, FinLib.Vec(Bool, nu)>}) ->
    {lift2_mask_rel(nu, op, a1, b1) == lift2_mask_rel(nu, op, a2, b2) : Maybe<&2, Bool>}:
  %ea : {lift2_mask_rel(nu, op, a1, b1) == lift2_mask_rel(nu, op, _, b2) : Maybe<&2, Bool>}
  %eb : {lift2_mask_rel(nu, op, a1, b1) == lift2_mask_rel(nu, op, a1, _) : Maybe<&2, Bool>}
  {==}

def congr_int_rel(+op: IntRelOp,
    +a1: Maybe<&2, IntLib.Integer>, +a2: Maybe<&2, IntLib.Integer>,
    +b1: Maybe<&2, IntLib.Integer>, +b2: Maybe<&2, IntLib.Integer>,
    ea: {a1 == a2 : Maybe<&2, IntLib.Integer>},
    eb: {b1 == b2 : Maybe<&2, IntLib.Integer>}) ->
    {lift2_int_rel(op, a1, b1) == lift2_int_rel(op, a2, b2) : Maybe<&2, Bool>}:
  %ea : {lift2_int_rel(op, a1, b1) == lift2_int_rel(op, _, b2) : Maybe<&2, Bool>}
  %eb : {lift2_int_rel(op, a1, b1) == lift2_int_rel(op, a1, _) : Maybe<&2, Bool>}
  {==}

# [proof->req~behavioral-environments~1]
def capture_push_agrees(+nu: Nat, +senv: StaticEnv<nu>, +u: FinLib.At(nu)) ->
    {capture_env(nu, push_static_env(nu, senv, u)) ==
     push_cap_singleton(nu, capture_env(nu, senv), u) : CapEnv<nu>}:
  match senv:
    case StaticEnv{_, _}: {==}

def captured_static_lookup_agrees(+nu: Nat, +xs: List<&2, FinLib.At(nu)>, +idx: Nat) ->
    {nth_list(FinLib.Vec(Bool, nu), capture_locals(nu, xs), idx) ==
     maybe_singleton(nu, nth_list(FinLib.At(nu), xs, idx)) :
     Maybe<&2, FinLib.Vec(Bool, nu)>}:
  match xs idx:
    case Nil{} _: {==}
    case _ <> _ 0n: {==}
    case _ <> t 1n+p: captured_static_lookup_agrees(nu, t, p)

def captured_static_local_agrees(+nu: Nat, +senv: StaticEnv<nu>, +idx: Nat) ->
    {lookup_cap(nu, capture_env(nu, senv), idx) ==
     maybe_singleton(nu, lookup_static(nu, senv, idx)) :
     Maybe<&2, FinLib.Vec(Bool, nu)>}:
  match senv:
    case StaticEnv{_, locals}: captured_static_lookup_agrees(nu, locals, idx)

def captured_static_this_agrees(+nu: Nat, +senv: StaticEnv<nu>) ->
    {Some{Integers.singleton_mask(nu, cap_this(nu, capture_env(nu, senv)))} ==
     Some{Integers.singleton_mask(nu, static_this(nu, senv))} :
     Maybe<&2, FinLib.Vec(Bool, nu)>}:
  match senv:
    case StaticEnv{_, _}: {==}

# [proof->req~behavioral-reference-atoms~1]
# [proof->req~behavioral-environments~1]
def captured_static_col_agrees(+nu: Nat, +st: PrimState<nu>, +senv: StaticEnv<nu>,
    +e: ColExpr) ->
    {eval_col(nu, st, capture_env(nu, senv), e) == eval_col_static(nu, st, senv, e) :
     Maybe<&2, FinLib.Vec(Bool, nu)>}:
  match e:
    case CSet{_}: {==}
    case CLocal{idx}: captured_static_local_agrees(nu, senv, idx)
    case CThis{}: captured_static_this_agrees(nu, senv)
    case CEmpty{}: {==}
    case CExtreme{op, sub}:
      Equal.cong(Maybe<&2, FinLib.Vec(Bool, nu)>, Maybe<&2, FinLib.Vec(Bool, nu)>,
        m => bind_col_extreme(op, nu, state_tags(nu, st), m),
        eval_col(nu, st, capture_env(nu, senv), sub), eval_col_static(nu, st, senv, sub),
        captured_static_col_agrees(nu, st, senv, sub))
    case CUnion{a, b}:
      congr_mask_bin(nu, MUnion{},
        eval_col(nu, st, capture_env(nu, senv), a), eval_col_static(nu, st, senv, a),
        eval_col(nu, st, capture_env(nu, senv), b), eval_col_static(nu, st, senv, b),
        captured_static_col_agrees(nu, st, senv, a), captured_static_col_agrees(nu, st, senv, b))
    case CInter{a, b}:
      congr_mask_bin(nu, MInter{},
        eval_col(nu, st, capture_env(nu, senv), a), eval_col_static(nu, st, senv, a),
        eval_col(nu, st, capture_env(nu, senv), b), eval_col_static(nu, st, senv, b),
        captured_static_col_agrees(nu, st, senv, a), captured_static_col_agrees(nu, st, senv, b))
    case CDiff{a, b}:
      congr_mask_bin(nu, MDiff{},
        eval_col(nu, st, capture_env(nu, senv), a), eval_col_static(nu, st, senv, a),
        eval_col(nu, st, capture_env(nu, senv), b), eval_col_static(nu, st, senv, b),
        captured_static_col_agrees(nu, st, senv, a), captured_static_col_agrees(nu, st, senv, b))

# [proof->req~behavioral-reference-atoms~1]
# [proof->req~behavioral-environments~1]
def captured_static_int_agrees(+nu: Nat, +st: PrimState<nu>, +senv: StaticEnv<nu>,
    +e: IntExpr) ->
    {eval_int(nu, st, capture_env(nu, senv), e) == eval_int_static(nu, st, senv, e) :
     Maybe<&2, IntLib.Integer>}:
  match e:
    case ILit{_}: {==}
    case ICoerce{sub}:
      Equal.cong(Maybe<&2, FinLib.Vec(Bool, nu)>, Maybe<&2, IntLib.Integer>,
        m => Integers.coerce_operand(nu, state_tags(nu, st), m),
        eval_col(nu, st, capture_env(nu, senv), sub), eval_col_static(nu, st, senv, sub),
        captured_static_col_agrees(nu, st, senv, sub))
    case IExtract{sub}:
      Equal.cong(Maybe<&2, FinLib.Vec(Bool, nu)>, Maybe<&2, IntLib.Integer>,
        m => extract_operand(nu, state_tags(nu, st), m),
        eval_col(nu, st, capture_env(nu, senv), sub), eval_col_static(nu, st, senv, sub),
        captured_static_col_agrees(nu, st, senv, sub))
    case ICard{sub}:
      Equal.cong(Maybe<&2, FinLib.Vec(Bool, nu)>, Maybe<&2, IntLib.Integer>,
        m => card_operand(nu, m),
        eval_col(nu, st, capture_env(nu, senv), sub), eval_col_static(nu, st, senv, sub),
        captured_static_col_agrees(nu, st, senv, sub))
    case IBin{op, a, b}:
      congr_eval_bin(op,
        eval_int(nu, st, capture_env(nu, senv), a), eval_int_static(nu, st, senv, a),
        eval_int(nu, st, capture_env(nu, senv), b), eval_int_static(nu, st, senv, b),
        captured_static_int_agrees(nu, st, senv, a), captured_static_int_agrees(nu, st, senv, b))
    case INeg{sub}:
      Equal.cong(Maybe<&2, IntLib.Integer>, Maybe<&2, IntLib.Integer>, m => Integers.eval_neg(m),
        eval_int(nu, st, capture_env(nu, senv), sub), eval_int_static(nu, st, senv, sub),
        captured_static_int_agrees(nu, st, senv, sub))
    case IFold{_, _}: {==}

# Law 11: Captured-environment evaluation agrees with direct static evaluation
# on every singleton-captured StaticEnv (CapturedStatic.agrees / StaticObservation.atom_agrees).
# [proof->req~behavioral-reference-atoms~1]
# [proof->req~behavioral-environments~1]
def captured_static_agrees_singleton(+nu: Nat, +st: PrimState<nu>,
    +senv: StaticEnv<nu>, +a: PrimAtom) ->
    {eval_prim_atom(nu, st, capture_env(nu, senv), a) ==
     eval_prim_atom_static(nu, st, senv, a) : Maybe<&2, Bool>}:
  match a:
    case PInhabited{e}:
      Equal.cong(Maybe<&2, FinLib.Vec(Bool, nu)>, Maybe<&2, Bool>, m => lift_inhabited(nu, m),
        eval_col(nu, st, capture_env(nu, senv), e), eval_col_static(nu, st, senv, e),
        captured_static_col_agrees(nu, st, senv, e))
    case PColEq{x, y}:
      congr_mask_rel(nu, MEq{},
        eval_col(nu, st, capture_env(nu, senv), x), eval_col_static(nu, st, senv, x),
        eval_col(nu, st, capture_env(nu, senv), y), eval_col_static(nu, st, senv, y),
        captured_static_col_agrees(nu, st, senv, x), captured_static_col_agrees(nu, st, senv, y))
    case PSubset{x, y}:
      congr_mask_rel(nu, MSub{},
        eval_col(nu, st, capture_env(nu, senv), x), eval_col_static(nu, st, senv, x),
        eval_col(nu, st, capture_env(nu, senv), y), eval_col_static(nu, st, senv, y),
        captured_static_col_agrees(nu, st, senv, x), captured_static_col_agrees(nu, st, senv, y))
    case PIntEq{x, y}:
      congr_int_rel(IEq{},
        eval_int(nu, st, capture_env(nu, senv), x), eval_int_static(nu, st, senv, x),
        eval_int(nu, st, capture_env(nu, senv), y), eval_int_static(nu, st, senv, y),
        captured_static_int_agrees(nu, st, senv, x), captured_static_int_agrees(nu, st, senv, y))
    case PIntLt{x, y}:
      congr_int_rel(ILt{},
        eval_int(nu, st, capture_env(nu, senv), x), eval_int_static(nu, st, senv, x),
        eval_int(nu, st, capture_env(nu, senv), y), eval_int_static(nu, st, senv, y),
        captured_static_int_agrees(nu, st, senv, x), captured_static_int_agrees(nu, st, senv, y))
    case PNot{p}:
      Equal.cong(Maybe<&2, Bool>, Maybe<&2, Bool>, m => lift_not(m),
        eval_prim_atom(nu, st, capture_env(nu, senv), p),
        eval_prim_atom_static(nu, st, senv, p),
        captured_static_agrees_singleton(nu, st, senv, p))

# ---------------------------------------------------------------------------
# Law 12: Coercion vs strict extraction & empty extrema boundaries
# ---------------------------------------------------------------------------

# Law 12: Arithmetic coercion maps CEmpty{} to Some{0}, while strict singleton
# extraction maps CEmpty{} to None{} (PrimitiveExpression.{empty_arithmetic, empty_strict}).
# [proof->req~behavioral-integer-coercion~1]
# [proof->req~behavioral-reference-atoms~1]
def coerce_empty_zero_vs_extract_none(+nu: Nat, +st: PrimState<nu>, +cenv: CapEnv<nu>) ->
    Logic.And(
      {eval_int(nu, st, cenv, ICoerce{CEmpty{}}) == Some{Integers.int_zero()} :
       Maybe<&2, IntLib.Integer>},
      {eval_int(nu, st, cenv, IExtract{CEmpty{}}) == None{} :
       Maybe<&2, IntLib.Integer>}):
  (Integers.coerce_empty_zero(nu, state_tags(nu, st)),
   Integers.extract_empty_none(nu, state_tags(nu, st)))

def coerce_extract_operand_agrees(+nu: Nat, +tags: FinLib.Vec(Integers.IntTag, nu),
    +mm: Maybe<&2, FinLib.Vec(Bool, nu)>, +z: IntLib.Integer,
    h: {extract_operand(nu, tags, mm) == Some{z} : Maybe<&2, IntLib.Integer>}) ->
    {Integers.coerce_operand(nu, tags, mm) == Some{z} : Maybe<&2, IntLib.Integer>}:
  match mm:
    case None{}:
      Integers.none_eq_some_absurd(IntLib.Integer, z, h,
        {None{} == Some{z} : Maybe<&2, IntLib.Integer>})
    case Some{mask}:
      Integers.coerce_agrees_with_extract(nu, tags, mask, z, h)

# Whenever strict extraction succeeds on a collection expression, coercion yields the same value.
# [proof->req~behavioral-integer-coercion~1]
def coerce_agrees_with_extract_expr(+nu: Nat, +st: PrimState<nu>, +cenv: CapEnv<nu>,
    +e: ColExpr, +z: IntLib.Integer,
    h: {eval_int(nu, st, cenv, IExtract{e}) == Some{z} : Maybe<&2, IntLib.Integer>}) ->
    {eval_int(nu, st, cenv, ICoerce{e}) == Some{z} : Maybe<&2, IntLib.Integer>}:
  coerce_extract_operand_agrees(nu, state_tags(nu, st), eval_col(nu, st, cenv, e), z, h)

# [proof->req~behavioral-reference-atoms~1]
def mask_eq_empty_singleton(+nu: Nat, +u: FinLib.At(nu)) ->
    {mask_rel(nu, MEq{}, Integers.vec_false(nu), Integers.singleton_mask(nu, u)) == False{} :
     Bool}:
  match nu:
    case 0n:
      Empty.absurd(
        {mask_rel(0n, MEq{}, Integers.vec_false(0n), Integers.singleton_mask(0n, u)) == False{} :
         Bool}, u)
    case 1n+p:
      match u:
        case FinLib.ZeroIndex{}: {==}
        case FinLib.NextIndex{j}: mask_eq_empty_singleton(p, j)

# Empty extremum selects the empty mask (PrimitiveExpression.empty_extreme) and coerces to 0.
# [proof->req~behavioral-integer-aggregates~1]
def empty_extreme_col(+nu: Nat, +st: PrimState<nu>, +cenv: CapEnv<nu>,
    +op: Integers.ExtremeOp) ->
    {eval_col(nu, st, cenv, CExtreme{op, CEmpty{}}) == Some{Integers.vec_false(nu)} :
     Maybe<&2, FinLib.Vec(Bool, nu)>}:
  Integers.select_extreme_empty(op, nu, state_tags(nu, st))

# [proof->req~behavioral-integer-aggregates~1]
# [proof->req~behavioral-integer-coercion~1]
def empty_extreme_coerce_zero(+nu: Nat, +st: PrimState<nu>, +cenv: CapEnv<nu>,
    +op: Integers.ExtremeOp) ->
    {eval_int(nu, st, cenv, ICoerce{CExtreme{op, CEmpty{}}}) == Some{Integers.int_zero()} :
     Maybe<&2, IntLib.Integer>}:
  Integers.empty_extreme_operand(op, nu, state_tags(nu, st))

# Empty extremum is distinct from any singleton collection such as CThis{} (never {0}).
# [proof->req~behavioral-integer-aggregates~1]
# [proof->req~behavioral-reference-atoms~1]
def empty_extreme_ne_this(+nu: Nat, +st: PrimState<nu>, +cenv: CapEnv<nu>,
    +op: Integers.ExtremeOp) ->
    {eval_prim_atom(nu, st, cenv, PColEq{CExtreme{op, CEmpty{}}, CThis{}}) == Some{False{}} :
     Maybe<&2, Bool>}:
  %Equal.sym(Maybe<&2, FinLib.Vec(Bool, nu)>,
     Integers.select_extreme_mask(op, nu, state_tags(nu, st), Integers.vec_false(nu)),
     Some{Integers.vec_false(nu)},
     Integers.select_extreme_empty(op, nu, state_tags(nu, st))) :
    {lift2_mask_rel(nu, MEq{}, _, Some{Integers.singleton_mask(nu, cap_this(nu, cenv))}) ==
     Some{False{}} : Maybe<&2, Bool>}
  Equal.cong(Bool, Maybe<&2, Bool>, b => Some{b},
    mask_rel(nu, MEq{}, Integers.vec_false(nu), Integers.singleton_mask(nu, cap_this(nu, cenv))),
    False{}, mask_eq_empty_singleton(nu, cap_this(nu, cenv)))

# ---------------------------------------------------------------------------
# Law 13: Division by zero and strict partial propagation
# ---------------------------------------------------------------------------

def eval_bin_div_zero(+ma: Maybe<&2, IntLib.Integer>) ->
    {Integers.eval_bin(Integers.BDiv{}, ma, Some{Integers.int_zero()}) == None{} :
     Maybe<&2, IntLib.Integer>}:
  match ma:
    case None{}: {==}
    case Some{a}: Integers.divide_zero_none(a)

def eval_bin_rem_zero(+ma: Maybe<&2, IntLib.Integer>) ->
    {Integers.eval_bin(Integers.BRem{}, ma, Some{Integers.int_zero()}) == None{} :
     Maybe<&2, IntLib.Integer>}:
  match ma:
    case None{}: {==}
    case Some{a}: Integers.rem_zero_none(a)

# Law 13: Division by literal zero is always None{} (PrimitiveExpression.division_zero).
# [proof->req~behavioral-integer-arithmetic~1]
# [proof->req~behavioral-reference-atoms~1]
def division_zero_none(+nu: Nat, +st: PrimState<nu>, +cenv: CapEnv<nu>, +e: IntExpr) ->
    {eval_int(nu, st, cenv, IBin{Integers.BDiv{}, e, ILit{Integers.int_zero()}}) == None{} :
     Maybe<&2, IntLib.Integer>}:
  eval_bin_div_zero(eval_int(nu, st, cenv, e))

# [proof->req~behavioral-integer-arithmetic~1]
def rem_zero_none(+nu: Nat, +st: PrimState<nu>, +cenv: CapEnv<nu>, +e: IntExpr) ->
    {eval_int(nu, st, cenv, IBin{Integers.BRem{}, e, ILit{Integers.int_zero()}}) == None{} :
     Maybe<&2, IntLib.Integer>}:
  eval_bin_rem_zero(eval_int(nu, st, cenv, e))

# Missing left integer operand keeps PIntLt undefined (PrimitiveExpression.missing_comparison).
# [proof->req~behavioral-reference-atoms~1]
# [proof->req~behavioral-integer-arithmetic~1]
def missing_comparison_none(+nu: Nat, +st: PrimState<nu>, +cenv: CapEnv<nu>,
    +a: IntExpr, +b: IntExpr,
    h: {eval_int(nu, st, cenv, a) == None{} : Maybe<&2, IntLib.Integer>}) ->
    {eval_prim_atom(nu, st, cenv, PIntLt{a, b}) == None{} : Maybe<&2, Bool>}:
  %Equal.sym(Maybe<&2, IntLib.Integer>, eval_int(nu, st, cenv, a), None{}, h) :
    {lift2_int_rel(ILt{}, _, eval_int(nu, st, cenv, b)) == None{} : Maybe<&2, Bool>}
  {==}

# Negating an undefined primitive atom stays None{} (CapturedStatic.undefined_negation).
# [proof->req~behavioral-reference-atoms~1]
def undefined_negation_none(+nu: Nat, +st: PrimState<nu>, +cenv: CapEnv<nu>,
    +p: PrimAtom,
    h: {eval_prim_atom(nu, st, cenv, p) == None{} : Maybe<&2, Bool>}) ->
    {eval_prim_atom(nu, st, cenv, PNot{p}) == None{} : Maybe<&2, Bool>}:
  %Equal.sym(Maybe<&2, Bool>, eval_prim_atom(nu, st, cenv, p), None{}, h) :
    {lift_not(_) == None{} : Maybe<&2, Bool>}
  {==}

# ---------------------------------------------------------------------------
# Law 14: Empty occurrence-fold identities (PrimitiveExpression.{empty_sum, empty_product})
# ---------------------------------------------------------------------------

# Law 14: Empty sum evaluates to Some{0} and empty product evaluates to Some{1}.
# [proof->req~behavioral-integer-aggregates~1]
# [proof->req~behavioral-reference-atoms~1]
def fold_empty_identities(+nu: Nat, +tags: FinLib.Vec(Integers.IntTag, nu),
    +sets: List<&2, FinLib.Vec(Bool, nu)>, +cenv: CapEnv<nu>) ->
    Logic.And(
      {eval_int(nu, PrimState{tags, sets, [[]]}, cenv, IFold{Integers.FSum{}, 0n}) ==
       Some{Integers.int_zero()} : Maybe<&2, IntLib.Integer>},
      {eval_int(nu, PrimState{tags, sets, [[]]}, cenv, IFold{Integers.FProd{}, 0n}) ==
       Some{Integers.int_one()} : Maybe<&2, IntLib.Integer>}):
  (Integers.fold_empty_sum_zero(), Integers.fold_empty_prod_one())

# Out-of-bounds occurrence-list lookup evaluates to None{} (never silently zero).
# [proof->req~behavioral-integer-aggregates~1]
def fold_out_of_bounds_none(+nu: Nat, +tags: FinLib.Vec(Integers.IntTag, nu),
    +sets: List<&2, FinLib.Vec(Bool, nu)>, +cenv: CapEnv<nu>,
    +op: Integers.FoldOp, +occ_id: Nat) ->
    {eval_int(nu, PrimState{tags, sets, Nil{}}, cenv, IFold{op, occ_id}) == None{} :
     Maybe<&2, IntLib.Integer>}:
  {==}

# A missing occurrence invalidates the fold regardless of remaining occurrences.
# [proof->req~behavioral-integer-aggregates~1]
def fold_missing_head_none(+nu: Nat, +tags: FinLib.Vec(Integers.IntTag, nu),
    +sets: List<&2, FinLib.Vec(Bool, nu)>, +cenv: CapEnv<nu>,
    +op: Integers.FoldOp, +rest: List<&2, Maybe<&2, IntLib.Integer>>) ->
    {eval_int(nu, PrimState{tags, sets, [None{} <> rest]}, cenv, IFold{op, 0n}) == None{} :
     Maybe<&2, IntLib.Integer>}:
  {==}
