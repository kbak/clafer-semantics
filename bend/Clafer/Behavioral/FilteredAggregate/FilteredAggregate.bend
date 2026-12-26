import Base
import ../../../Common/Logic.bend as Logic
import ../../../Common/Nat.bend as NatLib
import ../../../Common/Int.bend as IntLib

# Clafer/Behavioral/FilteredAggregate: clean Data-first Bend 2 companion for
# filtered comprehension aggregates (`sum/product v : D where P(v) | e(v)`),
# non-strict guarded-term lowering, D3-strict `ite` totality boundary, and
# inverted set-reference equivalence (issue gsdlab/clafer-semantics#441 /
# gsdlab/chocosolver#198).
#
# Canonical Lean references:
#   Clafer/Behavioral/FilteredAggregate.lean
#   Clafer/Behavioral/FilteredAggregateExamples.lean

# ---------------------------------------------------------------------------
# Data-first types and basic fold operations
# ---------------------------------------------------------------------------

# [impl->req~behavioral-integer-aggregates~1]
type FoldOp is Data:
  FSum{}
  FProd{}

# One domain entry in a filtered comprehension: a partial Boolean filter
# observation `pred` and a partial integer body observation `val`.
# [impl->req~behavioral-integer-aggregates~1]
type Entry is Data:
  Entry{+pred: Maybe<&2, Bool>, +val: Maybe<&2, IntLib.Integer>}

# VM-packing record with server host index and optional RAM allocation.
# [impl->req~behavioral-integer-aggregates~1]
type VMRecord is Data:
  VMRecord{+host: Nat, +ram: Maybe<&2, IntLib.Integer>}

# [impl->req~behavioral-integer-aggregates~1]
def fold_identity(+op: FoldOp) -> IntLib.Integer:
  match op:
    case FSum{}: IntLib.Nonnegative{0n}
    case FProd{}: IntLib.Nonnegative{1n}

# [impl->req~behavioral-integer-aggregates~1]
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

# Occurrence-indexed fold over finite partial integer observations.
# [impl->req~behavioral-integer-aggregates~1]
def eval_fold(+op: FoldOp, +occs: List<&2, Maybe<&2, IntLib.Integer>>) ->
    Maybe<&2, IntLib.Integer>:
  match occs:
    case Nil{}: Some{fold_identity(op)}
    case hd <> tl: eval_fold_step(op, hd, eval_fold(op, tl))

# ---------------------------------------------------------------------------
# Guarded-term lowering, D3-strict ite lowering, and independent eval_filtered
# ---------------------------------------------------------------------------

# Non-strict guarded term: strict in `p`, evaluates `v` only when `p == Some{True{}}`,
# and returns `Some{fold_identity(op)}` without inspecting `v` when `p == Some{False{}}`.
# [impl->req~behavioral-integer-aggregates~1]
def guarded_term(+op: FoldOp, +p: Maybe<&2, Bool>, +v: Maybe<&2, IntLib.Integer>) ->
    Maybe<&2, IntLib.Integer>:
  match p:
    case None{}: None{}
    case Some{b}:
      match b:
        case True{}: v
        case False{}: Some{fold_identity(op)}

def strict_ite_bool(+op: FoldOp, +b: Bool, +n: IntLib.Integer) -> IntLib.Integer:
  match b:
    case True{}: n
    case False{}: fold_identity(op)

# Naive D3-strict `if P then v else identity`: requires both `p` and `v` defined,
# even on unselected elements where `p == Some{False{}}`.
# [impl->req~behavioral-integer-aggregates~1]
def strict_ite_term(+op: FoldOp, +p: Maybe<&2, Bool>, +v: Maybe<&2, IntLib.Integer>) ->
    Maybe<&2, IntLib.Integer>:
  match p v:
    case None{} _: None{}
    case Some{_} None{}: None{}
    case Some{b} Some{n}: Some{strict_ite_bool(op, b, n)}

def cons_selected(+v: Maybe<&2, IntLib.Integer>,
    +rest: Maybe<&2, List<&2, Maybe<&2, IntLib.Integer>>>) ->
    Maybe<&2, List<&2, Maybe<&2, IntLib.Integer>>>:
  match rest:
    case None{}: None{}
    case Some{ys}: Some{v <> ys}

def select_step_bool(+b: Bool, +v: Maybe<&2, IntLib.Integer>,
    +rest: Maybe<&2, List<&2, Maybe<&2, IntLib.Integer>>>) ->
    Maybe<&2, List<&2, Maybe<&2, IntLib.Integer>>>:
  match b:
    case True{}: cons_selected(v, rest)
    case False{}: rest

# Independent Phase 1 filter: strictly checks `pred` on every domain entry;
# keeps `val` on `Some{True{}}`, drops `Some{False{}}` without inspecting `val`.
# [impl->req~behavioral-integer-aggregates~1]
def select_values(+xs: List<&2, Entry>) -> Maybe<&2, List<&2, Maybe<&2, IntLib.Integer>>>:
  match xs:
    case Nil{}: Some{Nil{}}
    case Entry{p, v} <> tl:
      match p:
        case None{}: None{}
        case Some{b}: select_step_bool(b, v, select_values(tl))

def eval_selected(+op: FoldOp, +sel: Maybe<&2, List<&2, Maybe<&2, IntLib.Integer>>>) ->
    Maybe<&2, IntLib.Integer>:
  match sel:
    case None{}: None{}
    case Some{ys}: eval_fold(op, ys)

# Independent two-phase filtered comprehension semantics: strictly filter, then fold.
# [impl->req~behavioral-integer-aggregates~1]
def eval_filtered(+op: FoldOp, +xs: List<&2, Entry>) -> Maybe<&2, IntLib.Integer>:
  eval_selected(op, select_values(xs))

# [impl->req~behavioral-integer-aggregates~1]
def map_guarded(+op: FoldOp, +xs: List<&2, Entry>) -> List<&2, Maybe<&2, IntLib.Integer>>:
  match xs:
    case Nil{}: Nil{}
    case Entry{p, v} <> tl: guarded_term(op, p, v) <> map_guarded(op, tl)

# [impl->req~behavioral-integer-aggregates~1]
def map_strict_ite(+op: FoldOp, +xs: List<&2, Entry>) -> List<&2, Maybe<&2, IntLib.Integer>>:
  match xs:
    case Nil{}: Nil{}
    case Entry{p, v} <> tl: strict_ite_term(op, p, v) <> map_strict_ite(op, tl)

# [impl->req~behavioral-integer-aggregates~1]
def eval_guarded_fold(+op: FoldOp, +xs: List<&2, Entry>) -> Maybe<&2, IntLib.Integer>:
  eval_fold(op, map_guarded(op, xs))

# [impl->req~behavioral-integer-aggregates~1]
def eval_strict_ite_fold(+op: FoldOp, +xs: List<&2, Entry>) -> Maybe<&2, IntLib.Integer>:
  eval_fold(op, map_strict_ite(op, xs))

def all_values_defined(+xs: List<&2, Entry>) -> Bool:
  match xs:
    case Nil{}: True{}
    case Entry{_, v} <> tl:
      match v:
        case None{}: False{}
        case Some{_}: all_values_defined(tl)

def append_entries(+xs: List<&2, Entry>, +ys: List<&2, Entry>) -> List<&2, Entry>:
  match xs:
    case Nil{}: ys
    case hd <> tl: hd <> append_entries(tl, ys)

def is_some_int(+m: Maybe<&2, IntLib.Integer>) -> Bool:
  match m:
    case None{}: False{}
    case Some{_}: True{}

# VM-packing comprehension vs. inverted set-reference helpers.
# [impl->req~behavioral-integer-aggregates~1]
def entries_for_server(+vms: List<&2, VMRecord>, +s: Nat) -> List<&2, Entry>:
  match vms:
    case Nil{}: Nil{}
    case VMRecord{h, r} <> tl:
      Entry{Some{NatLib.nat_eq(h, s)}, r} <> entries_for_server(tl, s)

def cons_if_hosted(+hosted: Bool, +r: Maybe<&2, IntLib.Integer>,
    +rest: List<&2, Maybe<&2, IntLib.Integer>>) -> List<&2, Maybe<&2, IntLib.Integer>>:
  match hosted:
    case True{}: r <> rest
    case False{}: rest

# [impl->req~behavioral-integer-aggregates~1]
def inverse_hosted_rams(+vms: List<&2, VMRecord>, +s: Nat) ->
    List<&2, Maybe<&2, IntLib.Integer>>:
  match vms:
    case Nil{}: Nil{}
    case VMRecord{h, r} <> tl:
      cons_if_hosted(NatLib.nat_eq(h, s), r, inverse_hosted_rams(tl, s))

# ---------------------------------------------------------------------------
# BendTT kernel proofs
# ---------------------------------------------------------------------------

def fold_combine_id_l(+op: FoldOp, +y: IntLib.Integer) ->
    {fold_combine(op, fold_identity(op), y) == y : IntLib.Integer}:
  match op:
    case FSum{}:
      match y:
        case IntLib.Nonnegative{_}: {==}
        case IntLib.Negative{_}: {==}
    case FProd{}:
      match y:
        case IntLib.Nonnegative{m}:
          Equal.cong(Nat, IntLib.Integer, x => IntLib.Nonnegative{x},
            Nat.add(m, 0n), m, NatLib.add_zero_r(m))
        case IntLib.Negative{k}:
          Equal.cong(Nat, IntLib.Integer, x => IntLib.Negative{x},
            Nat.add(k, 0n), k, NatLib.add_zero_r(k))

def eval_fold_step_id_l(+op: FoldOp, +rest: Maybe<&2, IntLib.Integer>) ->
    {eval_fold_step(op, Some{fold_identity(op)}, rest) == rest : Maybe<&2, IntLib.Integer>}:
  match rest:
    case None{}: {==}
    case Some{y}:
      Equal.cong(IntLib.Integer, Maybe<&2, IntLib.Integer>, x => Some{x},
        fold_combine(op, fold_identity(op), y), y, fold_combine_id_l(op, y))

def eval_fold_step_none_r(+op: FoldOp, +hd: Maybe<&2, IntLib.Integer>) ->
    {eval_fold_step(op, hd, None{}) == None{} : Maybe<&2, IntLib.Integer>}:
  match hd:
    case None{}: {==}
    case Some{_}: {==}

def eval_selected_cons(+op: FoldOp, +v: Maybe<&2, IntLib.Integer>,
    +sel: Maybe<&2, List<&2, Maybe<&2, IntLib.Integer>>>) ->
    {eval_selected(op, cons_selected(v, sel)) ==
     eval_fold_step(op, v, eval_selected(op, sel)) : Maybe<&2, IntLib.Integer>}:
  match sel:
    case None{}:
      Equal.sym(Maybe<&2, IntLib.Integer>,
        eval_fold_step(op, v, None{}), None{}, eval_fold_step_none_r(op, v))
    case Some{_}: {==}

# [proof->req~behavioral-integer-aggregates~1]
def eval_filtered_empty(+op: FoldOp) ->
    {eval_filtered(op, Nil{}) == Some{fold_identity(op)} : Maybe<&2, IntLib.Integer>}:
  {==}

# Exact universal equivalence: independent two-phase `eval_filtered` equals
# folding non-strict `guarded_term` over the full list `xs`.
# [proof->req~behavioral-integer-aggregates~1]
def eval_filtered_eq_guarded(+op: FoldOp, +xs: List<&2, Entry>) ->
    {eval_filtered(op, xs) == eval_guarded_fold(op, xs) : Maybe<&2, IntLib.Integer>}:
  match xs:
    case Nil{}: {==}
    case Entry{p, v} <> tl:
      match p:
        case None{}: {==}
        case Some{b}:
          match b:
            case True{}:
              Equal.trans(Maybe<&2, IntLib.Integer>,
                eval_selected(op, cons_selected(v, select_values(tl))),
                eval_fold_step(op, v, eval_filtered(op, tl)),
                eval_fold_step(op, v, eval_guarded_fold(op, tl)),
                eval_selected_cons(op, v, select_values(tl)),
                Equal.cong(Maybe<&2, IntLib.Integer>, Maybe<&2, IntLib.Integer>,
                  r => eval_fold_step(op, v, r),
                  eval_filtered(op, tl), eval_guarded_fold(op, tl),
                  eval_filtered_eq_guarded(op, tl)))
            case False{}:
              Equal.trans(Maybe<&2, IntLib.Integer>,
                eval_filtered(op, tl),
                eval_guarded_fold(op, tl),
                eval_fold_step(op, Some{fold_identity(op)}, eval_guarded_fold(op, tl)),
                eval_filtered_eq_guarded(op, tl),
                Equal.sym(Maybe<&2, IntLib.Integer>,
                  eval_fold_step(op, Some{fold_identity(op)}, eval_guarded_fold(op, tl)),
                  eval_guarded_fold(op, tl),
                  eval_fold_step_id_l(op, eval_guarded_fold(op, tl))))

# When `v == Some{n}`, `strict_ite_term` and `guarded_term` coincide identically.
# [proof->req~behavioral-integer-aggregates~1]
def strict_ite_eq_guarded_of_some(+op: FoldOp, +p: Maybe<&2, Bool>, +n: IntLib.Integer) ->
    {strict_ite_term(op, p, Some{n}) == guarded_term(op, p, Some{n}) :
     Maybe<&2, IntLib.Integer>}:
  match p:
    case None{}: {==}
    case Some{b}:
      match b:
        case True{}: {==}
        case False{}: {==}

def map_strict_ite_eq_guarded(+op: FoldOp, +xs: List<&2, Entry>,
    h: {all_values_defined(xs) == True{} : Bool}) ->
    {map_strict_ite(op, xs) == map_guarded(op, xs) : List<&2, Maybe<&2, IntLib.Integer>>}:
  match xs:
    case Nil{}: {==}
    case Entry{p, v} <> tl:
      match v:
        case None{}:
          Logic.false_eq_true_absurd(h,
            {strict_ite_term(op, p, None{}) <> map_strict_ite(op, tl) ==
             guarded_term(op, p, None{}) <> map_guarded(op, tl) :
             List<&2, Maybe<&2, IntLib.Integer>>})
        case Some{n}:
          %strict_ite_eq_guarded_of_some(op, p, n) :
            {strict_ite_term(op, p, Some{n}) <> map_strict_ite(op, tl) ==
             _ <> map_guarded(op, tl) : List<&2, Maybe<&2, IntLib.Integer>>}
          Equal.cong(
            List<&2, Maybe<&2, IntLib.Integer>>,
            List<&2, Maybe<&2, IntLib.Integer>>,
            rest => strict_ite_term(op, p, Some{n}) <> rest,
            map_strict_ite(op, tl), map_guarded(op, tl),
            map_strict_ite_eq_guarded(op, tl, h))

# Universal totality boundary: when every entry has a defined value, naive
# D3-strict `ite` lowering agrees identically with `eval_filtered`.
# [proof->req~behavioral-integer-aggregates~1]
def strict_ite_agrees_when_total(+op: FoldOp, +xs: List<&2, Entry>,
    h: {all_values_defined(xs) == True{} : Bool}) ->
    {eval_strict_ite_fold(op, xs) == eval_filtered(op, xs) : Maybe<&2, IntLib.Integer>}:
  Equal.trans(Maybe<&2, IntLib.Integer>,
    eval_strict_ite_fold(op, xs),
    eval_guarded_fold(op, xs),
    eval_filtered(op, xs),
    Equal.cong(List<&2, Maybe<&2, IntLib.Integer>>, Maybe<&2, IntLib.Integer>,
      occs => eval_fold(op, occs),
      map_strict_ite(op, xs), map_guarded(op, xs),
      map_strict_ite_eq_guarded(op, xs, h)),
    Equal.sym(Maybe<&2, IntLib.Integer>,
      eval_filtered(op, xs), eval_guarded_fold(op, xs),
      eval_filtered_eq_guarded(op, xs)))

def strict_ite_none_r(+op: FoldOp, +p: Maybe<&2, Bool>) ->
    {strict_ite_term(op, p, None{}) == None{} : Maybe<&2, IntLib.Integer>}:
  match p:
    case None{}: {==}
    case Some{_}: {==}

# Universal counterexample schema: any `None{}` body anywhere in the list (even
# when unselected with `p == Some{False{}}`) invalidates naive `strict_ite_term` folding.
# [proof->req~behavioral-integer-aggregates~1]
def strict_ite_fails_on_any_none(+op: FoldOp, +pre: List<&2, Entry>,
    +p: Maybe<&2, Bool>, +post: List<&2, Entry>) ->
    {eval_strict_ite_fold(op, append_entries(pre, Entry{p, None{}} <> post)) == None{} :
     Maybe<&2, IntLib.Integer>}:
  match pre:
    case Nil{}:
      %Equal.sym(Maybe<&2, IntLib.Integer>, strict_ite_term(op, p, None{}), None{},
         strict_ite_none_r(op, p)) :
        {eval_fold_step(op, _, eval_strict_ite_fold(op, post)) == None{} :
         Maybe<&2, IntLib.Integer>}
      {==}
    case Entry{ph, vh} <> tl:
      %Equal.sym(Maybe<&2, IntLib.Integer>,
         eval_strict_ite_fold(op, append_entries(tl, Entry{p, None{}} <> post)), None{},
         strict_ite_fails_on_any_none(op, tl, p, post)) :
        {eval_fold_step(op, strict_ite_term(op, ph, vh), _) == None{} :
         Maybe<&2, IntLib.Integer>}
      eval_fold_step_none_r(op, strict_ite_term(op, ph, vh))

def select_values_none_anywhere(+pre: List<&2, Entry>,
    +v: Maybe<&2, IntLib.Integer>, +post: List<&2, Entry>) ->
    {select_values(append_entries(pre, Entry{None{}, v} <> post)) == None{} :
     Maybe<&2, List<&2, Maybe<&2, IntLib.Integer>>>}:
  match pre:
    case Nil{}: {==}
    case Entry{ph, vh} <> tl:
      match ph:
        case None{}: {==}
        case Some{b}:
          match b:
            case True{}:
              %Equal.sym(Maybe<&2, List<&2, Maybe<&2, IntLib.Integer>>>,
                 select_values(append_entries(tl, Entry{None{}, v} <> post)), None{},
                 select_values_none_anywhere(tl, v, post)) :
                {cons_selected(vh, _) == None{} :
                 Maybe<&2, List<&2, Maybe<&2, IntLib.Integer>>>}
              {==}
            case False{}:
              select_values_none_anywhere(tl, v, post)

# Universal D3 filter-strictness law: an undefined filter `None{}` anywhere in
# the domain invalidates the entire filtered fold, even when `v == Some{0}`.
# [proof->req~behavioral-integer-aggregates~1]
def filter_none_fails(+op: FoldOp, +pre: List<&2, Entry>,
    +v: Maybe<&2, IntLib.Integer>, +post: List<&2, Entry>) ->
    {eval_filtered(op, append_entries(pre, Entry{None{}, v} <> post)) == None{} :
     Maybe<&2, IntLib.Integer>}:
  Equal.cong(Maybe<&2, List<&2, Maybe<&2, IntLib.Integer>>>, Maybe<&2, IntLib.Integer>,
    sel => eval_selected(op, sel),
    select_values(append_entries(pre, Entry{None{}, v} <> post)),
    None{},
    select_values_none_anywhere(pre, v, post))

def select_values_for_server_step(+hosted: Bool, +r: Maybe<&2, IntLib.Integer>,
    +rest_sel: Maybe<&2, List<&2, Maybe<&2, IntLib.Integer>>>,
    +rest_inv: List<&2, Maybe<&2, IntLib.Integer>>,
    ih: {rest_sel == Some{rest_inv} : Maybe<&2, List<&2, Maybe<&2, IntLib.Integer>>>}) ->
    {select_step_bool(hosted, r, rest_sel) ==
     Some{cons_if_hosted(hosted, r, rest_inv)} :
     Maybe<&2, List<&2, Maybe<&2, IntLib.Integer>>>}:
  match hosted:
    case True{}:
      %Equal.sym(Maybe<&2, List<&2, Maybe<&2, IntLib.Integer>>>, rest_sel, Some{rest_inv}, ih) :
        {cons_selected(r, _) == Some{r <> rest_inv} :
         Maybe<&2, List<&2, Maybe<&2, IntLib.Integer>>>}
      {==}
    case False{}: ih

def select_values_for_server(+vms: List<&2, VMRecord>, +s: Nat) ->
    {select_values(entries_for_server(vms, s)) == Some{inverse_hosted_rams(vms, s)} :
     Maybe<&2, List<&2, Maybe<&2, IntLib.Integer>>>}:
  match vms:
    case Nil{}: {==}
    case VMRecord{h, r} <> tl:
      select_values_for_server_step(NatLib.nat_eq(h, s), r,
        select_values(entries_for_server(tl, s)),
        inverse_hosted_rams(tl, s),
        select_values_for_server(tl, s))

# Universal inverted set-reference equivalence for VM-packing: folding
# `eval_filtered` over `vms` with `v.host == s` equals folding directly over
# the inverted set-reference `inverse_hosted_rams(vms, s)`.
# [proof->req~behavioral-integer-aggregates~1]
def vm_packing_inverse_agrees(+op: FoldOp, +vms: List<&2, VMRecord>, +s: Nat) ->
    {eval_filtered(op, entries_for_server(vms, s)) ==
     eval_fold(op, inverse_hosted_rams(vms, s)) : Maybe<&2, IntLib.Integer>}:
  Equal.cong(Maybe<&2, List<&2, Maybe<&2, IntLib.Integer>>>, Maybe<&2, IntLib.Integer>,
    sel => eval_selected(op, sel),
    select_values(entries_for_server(vms, s)),
    Some{inverse_hosted_rams(vms, s)},
    select_values_for_server(vms, s))
