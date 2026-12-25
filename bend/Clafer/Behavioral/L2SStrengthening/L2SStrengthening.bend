import Base
import ../../../Common/Logic.bend as Logic
import ../../../Common/Int.bend as IntLib

# Clafer/Behavioral/L2SStrengthening: clean Data-first Bend 2 companion for
# issue #440 (related to gsdlab/chocosolver#218 items 4 & 1, #215, #185, #217):
#   - Generalized Buchi `l2s` invariant / lemma strengthening (`restrict`, `l2sSavedOk`)
#   - `obs`-non-respecting lemma and non-invariant lemma soundness boundaries
#   - Unbounded model emptiness (`viol = True`, `NO_RUN`), vacuity transfer
#     (`vacuous_asserts_all`, `assert [ 1 = 0 ]` / `AssertFalse` equivalence),
#     and infinite-state fair-lasso feasibility certification (`HAS_RUN`).

# ---------------------------------------------------------------------------
# 1. Three-state fair system `strengthenTS` and `restrict` strengthening
# ---------------------------------------------------------------------------

# [impl->req~behavioral-k-induction~1]
type St3 is Data:
  S0{}
  S1{}
  S2{}

def st3_eq(+a: St3, +b: St3) -> Bool:
  match a b:
    case S0{} S0{}: True{}
    case S1{} S1{}: True{}
    case S2{} S2{}: True{}
    case _ _: False{}

def maybe_st3_eq(+a: Maybe<&2, St3>, +b: Maybe<&2, St3>) -> Bool:
  match a b:
    case None{} None{}: True{}
    case Some{x} Some{y}: st3_eq(x, y)
    case _ _: False{}

# `strengthenTS`: reachable cycle S0 <-> S1 plus unreachable violating self-loop S2 -> S2.
# [impl->req~behavioral-k-induction~1]
def strengthen_init(+s: St3) -> Bool:
  match s:
    case S0{}: True{}
    case _: False{}

def strengthen_trans(+s: St3, +s_next: St3) -> Bool:
  match s s_next:
    case S0{} S1{}: True{}
    case S1{} S0{}: True{}
    case S2{} S2{}: True{}
    case _ _: False{}

def strengthen_fair(+s: St3) -> Bool:
  match s:
    case S0{}: False{}
    case S1{}: True{}
    case S2{}: True{}

def strengthen_viol(+s: St3) -> Bool:
  match s:
    case S2{}: True{}
    case _: False{}

# 1-inductive invariant lemma `L(s) := s != S2`.
# [impl->req~behavioral-k-induction~1]
def strengthen_lemma(+s: St3) -> Bool:
  match s:
    case S2{}: False{}
    case _: True{}

# Restricted transition relation `ts.restrict strengthen_lemma`.
# [impl->req~behavioral-k-induction~1]
def strengthen_restrict_trans(+s: St3, +s_next: St3) -> Bool:
  Bool.and(strengthen_trans(s, s_next),
    Bool.and(strengthen_lemma(s), strengthen_lemma(s_next)))

# [proof->req~behavioral-k-induction~1]
def strengthen_lemma_init_ok() -> {strengthen_lemma(S0{}) == True{} : Bool}:
  {==}

# [proof->req~behavioral-k-induction~1]
def strengthen_lemma_step_preserved(+s: St3, +s_next: St3,
    hl: {strengthen_lemma(s) == True{} : Bool},
    htr: {strengthen_trans(s, s_next) == True{} : Bool}) ->
    {strengthen_lemma(s_next) == True{} : Bool}:
  match s s_next:
    case S0{} S0{}: Logic.false_eq_true_absurd(htr, {True{} == True{} : Bool})
    case S0{} S1{}: {==}
    case S0{} S2{}: Logic.false_eq_true_absurd(htr, {False{} == True{} : Bool})
    case S1{} S0{}: {==}
    case S1{} S1{}: Logic.false_eq_true_absurd(htr, {True{} == True{} : Bool})
    case S1{} S2{}: Logic.false_eq_true_absurd(htr, {False{} == True{} : Bool})
    case S2{} _: Logic.false_eq_true_absurd(hl, {strengthen_lemma(s_next) == True{} : Bool})

def strengthen_path_from(+rest: List<&2, St3>, +s0: St3) -> Bool:
  match rest:
    case Nil{}: True{}
    case s1 <> tail: Bool.and(strengthen_trans(s0, s1), strengthen_path_from(tail, s1))

def strengthen_is_init_path(+path: List<&2, St3>) -> Bool:
  match path:
    case Nil{}: True{}
    case s0 <> rest: Bool.and(strengthen_init(s0), strengthen_path_from(rest, s0))

def all_strengthen_lemma(+path: List<&2, St3>) -> Bool:
  match path:
    case Nil{}: True{}
    case s <> rest: Bool.and(strengthen_lemma(s), all_strengthen_lemma(rest))

def strengthen_lemma_path_aux(+rest: List<&2, St3>, +s0: St3,
    +hl: {strengthen_lemma(s0) == True{} : Bool},
    +hp: {strengthen_path_from(rest, s0) == True{} : Bool}) ->
    {all_strengthen_lemma(s0 <> rest) == True{} : Bool}:
  match rest:
    case Nil{}: Logic.and_join(strengthen_lemma(s0), True{}, hl, {==})
    case s1 <> tail:
      +hstep: {strengthen_trans(s0, s1) == True{} : Bool} =
        Logic.and_left(strengthen_trans(s0, s1), strengthen_path_from(tail, s1), hp)
      +htail: {strengthen_path_from(tail, s1) == True{} : Bool} =
        Logic.and_right(strengthen_trans(s0, s1), strengthen_path_from(tail, s1), hp)
      +hl1: {strengthen_lemma(s1) == True{} : Bool} =
        strengthen_lemma_step_preserved(s0, s1, hl, hstep)
      Logic.and_join(strengthen_lemma(s0), all_strengthen_lemma(s1 <> tail),
        hl, strengthen_lemma_path_aux(tail, s1, hl1, htail))

# [proof->req~behavioral-k-induction~1]
def strengthen_lemma_path_invariant(+s0: St3, +rest: List<&2, St3>,
    hp: {strengthen_is_init_path(s0 <> rest) == True{} : Bool}) ->
    {all_strengthen_lemma(s0 <> rest) == True{} : Bool}:
  match s0:
    case S0{}:
      strengthen_lemma_path_aux(rest, S0{}, {==},
        Logic.and_right(True{}, strengthen_path_from(rest, S0{}), hp))
    case S1{}:
      Logic.false_eq_true_absurd(
        Logic.and_left(False{}, strengthen_path_from(rest, S1{}), hp),
        {all_strengthen_lemma(S1{} <> rest) == True{} : Bool})
    case S2{}:
      Logic.false_eq_true_absurd(
        Logic.and_left(False{}, strengthen_path_from(rest, S2{}), hp),
        {all_strengthen_lemma(S2{} <> rest) == True{} : Bool})

# ---------------------------------------------------------------------------
# 2. Strengthened Biere `l2s` product on `St3` (`l2sSavedOk` + `restrict`)
# ---------------------------------------------------------------------------

# [impl->req~behavioral-k-induction~1]
type L2S3 is Data:
  L2S3{
    cur: St3,
    saved: Bool,
    saved_obs: Maybe<&2, St3>,
    seen_viol: Bool,
    seen_fair: Bool
  }

def l2s3_init() -> L2S3:
  L2S3{S0{}, False{}, None{}, False{}, False{}}

def l2s3_bad(+st: L2S3) -> Bool:
  match st:
    case L2S3{cur, saved, saved_obs, seen_viol, seen_fair}:
      Bool.and(saved,
        Bool.and(seen_viol,
          Bool.and(seen_fair, maybe_st3_eq(saved_obs, Some{cur}))))

def l2s3_saved_ok(+st: L2S3) -> Bool:
  match st:
    case L2S3{_, _, None{}, _, _}: True{}
    case L2S3{_, _, Some{o}, _, _}: strengthen_lemma(o)

def l2s3_seen_viol(+st: L2S3) -> Bool:
  match st:
    case L2S3{_, _, _, sv, _}: sv

def l2s3_cur(+st: L2S3) -> St3:
  match st:
    case L2S3{cur, _, _, _, _}: cur

def l2s3_eq(+a: L2S3, +b: L2S3) -> Bool:
  match a b:
    case L2S3{c1, s1, o1, v1, f1} L2S3{c2, s2, o2, v2, f2}:
      Bool.and(st3_eq(c1, c2),
        Bool.and(Logic.bool_eq(s1, s2),
          Bool.and(maybe_st3_eq(o1, o2),
            Bool.and(Logic.bool_eq(v1, v2), Logic.bool_eq(f1, f2)))))

def l2s3_step_state(+st: L2S3, +next_cur: St3, +snap: Bool) -> L2S3:
  match st:
    case L2S3{cur, False{}, _, seen_viol, _}:
      match snap:
        case False{}:
          L2S3{next_cur, False{}, None{}, Bool.or(strengthen_viol(cur), seen_viol), False{}}
        case True{}:
          L2S3{next_cur, True{}, Some{cur}, Bool.or(strengthen_viol(cur), seen_viol),
            strengthen_fair(cur)}
    case L2S3{cur, True{}, saved_obs, seen_viol, seen_fair}:
      L2S3{next_cur, True{}, saved_obs,
        Bool.or(strengthen_viol(cur), seen_viol),
        Bool.or(seen_fair, strengthen_fair(cur))}

type Step3 is Data:
  Step3{+next_cur: St3, +snap: Bool}

def check_opt3(+ok: Bool, +st: L2S3) -> Maybe<&2, L2S3>:
  match ok:
    case False{}: None{}
    case True{}: Some{st}

# Strengthened `l2s` transition on `strengthenTS.restrict strengthen_lemma` with `l2s3_saved_ok`.
# [impl->req~behavioral-k-induction~1]
def l2s3_strengthen_step_checked(+st: L2S3, +next_cur: St3, +snap: Bool) -> Maybe<&2, L2S3>:
  +nxt: L2S3 = l2s3_step_state(st, next_cur, snap)
  check_opt3(
    Bool.and(strengthen_restrict_trans(l2s3_cur(st), next_cur),
      Bool.and(l2s3_saved_ok(st), l2s3_saved_ok(nxt))),
    nxt)

def l2s3_run_strengthen_opt(+steps: List<&2, Step3>, +mst: Maybe<&2, L2S3>) -> Maybe<&2, L2S3>:
  match steps mst:
    case Nil{} _: mst
    case _ None{}: None{}
    case Step3{nxt, snap} <> rest Some{st}:
      l2s3_run_strengthen_opt(rest, l2s3_strengthen_step_checked(st, nxt, snap))

def l2s3_run_strengthen(+steps: List<&2, Step3>) -> Maybe<&2, L2S3>:
  l2s3_run_strengthen_opt(steps, Some{l2s3_init()})

def l2s3_seen_viol_step_aux(+cur: St3, +saved: Bool, +so: Maybe<&2, St3>, +sf: Bool,
    +next_cur: St3, +snap: Bool,
    htr: {strengthen_restrict_trans(cur, next_cur) == True{} : Bool}) ->
    {l2s3_seen_viol(l2s3_step_state(L2S3{cur, saved, so, False{}, sf}, next_cur, snap)) == False{} : Bool}:
  match cur saved snap:
    case S0{} False{} False{}: {==}
    case S0{} False{} True{}: {==}
    case S0{} True{} _: {==}
    case S1{} False{} False{}: {==}
    case S1{} False{} True{}: {==}
    case S1{} True{} _: {==}
    case S2{} _ _:
      match next_cur:
        case S0{}:
          Logic.false_eq_true_absurd(htr,
            {l2s3_seen_viol(l2s3_step_state(L2S3{S2{}, saved, so, False{}, sf}, S0{}, snap)) == False{} : Bool})
        case S1{}:
          Logic.false_eq_true_absurd(htr,
            {l2s3_seen_viol(l2s3_step_state(L2S3{S2{}, saved, so, False{}, sf}, S1{}, snap)) == False{} : Bool})
        case S2{}:
          Logic.false_eq_true_absurd(htr,
            {l2s3_seen_viol(l2s3_step_state(L2S3{S2{}, saved, so, False{}, sf}, S2{}, snap)) == False{} : Bool})

# 1-inductive preservation of `seen_viol == False` on strengthened `l2s` (`ts.restrict L`).
# [proof->req~behavioral-k-induction~1]
def strengthen_restrict_l2s_seen_viol_step(+st: L2S3, +next_cur: St3, +snap: Bool,
    hsv: {l2s3_seen_viol(st) == False{} : Bool},
    htr: {strengthen_restrict_trans(l2s3_cur(st), next_cur) == True{} : Bool}) ->
    {l2s3_seen_viol(l2s3_step_state(st, next_cur, snap)) == False{} : Bool}:
  match st:
    case L2S3{cur, saved, so, False{}, sf}:
      l2s3_seen_viol_step_aux(cur, saved, so, sf, next_cur, snap, htr)
    case L2S3{cur, saved, so, True{}, sf}:
      Logic.bool_absurd(hsv,
        {l2s3_seen_viol(l2s3_step_state(L2S3{cur, saved, so, True{}, sf}, next_cur, snap)) == False{} : Bool})

def maybe_l2s3_no_viol(+mst: Maybe<&2, L2S3>) -> Bool:
  match mst:
    case None{}: True{}
    case Some{st}: Bool.not(l2s3_seen_viol(st))

def l2s3_checked_step_no_viol_aux(+ok: Bool, +st: L2S3, +next_cur: St3, +snap: Bool,
    hok: {Bool.and(strengthen_restrict_trans(l2s3_cur(st), next_cur),
      Bool.and(l2s3_saved_ok(st), l2s3_saved_ok(l2s3_step_state(st, next_cur, snap)))) == ok : Bool},
    hsv: {l2s3_seen_viol(st) == False{} : Bool}) ->
    {maybe_l2s3_no_viol(check_opt3(ok, l2s3_step_state(st, next_cur, snap))) == True{} : Bool}:
  match ok:
    case False{}: {==}
    case True{}:
      +htr: {strengthen_restrict_trans(l2s3_cur(st), next_cur) == True{} : Bool} =
        Logic.and_left(strengthen_restrict_trans(l2s3_cur(st), next_cur),
          Bool.and(l2s3_saved_ok(st), l2s3_saved_ok(l2s3_step_state(st, next_cur, snap))), hok)
      +hnext_sv: {l2s3_seen_viol(l2s3_step_state(st, next_cur, snap)) == False{} : Bool} =
        strengthen_restrict_l2s_seen_viol_step(st, next_cur, snap, hsv, htr)
      Equal.cong(Bool, Bool, b => Bool.not(b),
        l2s3_seen_viol(l2s3_step_state(st, next_cur, snap)), False{}, hnext_sv)

def l2s3_run_strengthen_no_viol(+steps: List<&2, Step3>, +mst: Maybe<&2, L2S3>,
    hinv: {maybe_l2s3_no_viol(mst) == True{} : Bool}) ->
    {maybe_l2s3_no_viol(l2s3_run_strengthen_opt(steps, mst)) == True{} : Bool}:
  match steps mst:
    case Nil{} None{}: {==}
    case Nil{} Some{_}: hinv
    case Step3{_, _} <> _ None{}: {==}
    case Step3{nxt, snap} <> rest Some{st}:
      +hsv: {l2s3_seen_viol(st) == False{} : Bool} = Logic.not_true_to_false(l2s3_seen_viol(st), hinv)
      l2s3_run_strengthen_no_viol(rest, l2s3_strengthen_step_checked(st, nxt, snap),
        l2s3_checked_step_no_viol_aux(
          Bool.and(strengthen_restrict_trans(l2s3_cur(st), nxt),
            Bool.and(l2s3_saved_ok(st), l2s3_saved_ok(l2s3_step_state(st, nxt, snap)))),
          st, nxt, snap, {==}, hsv))

def l2s3_no_viol_implies_not_bad(+st: L2S3,
    hsv: {l2s3_seen_viol(st) == False{} : Bool}) -> {l2s3_bad(st) == False{} : Bool}:
  match st:
    case L2S3{_, False{}, _, _, _}: {==}
    case L2S3{_, True{}, _, False{}, _}: {==}
    case L2S3{cur, True{}, so, True{}, sf}:
      Logic.bool_absurd(hsv, {l2s3_bad(L2S3{cur, True{}, so, True{}, sf}) == False{} : Bool})

# Full reachability safety of strengthened `l2s` on `strengthenTS`: for ANY finite step
# sequence from `l2s3_init()`, `l2s3_bad` is False.
# [proof->req~behavioral-k-induction~1]
def strengthen_restrict_l2s_never_bad(+steps: List<&2, Step3>, +end_st: L2S3,
    hrun: {l2s3_run_strengthen(steps) == Some{end_st} : Maybe<&2, L2S3>}) ->
    {l2s3_bad(end_st) == False{} : Bool}:
  +hopt: {maybe_l2s3_no_viol(l2s3_run_strengthen(steps)) == True{} : Bool} =
    l2s3_run_strengthen_no_viol(steps, Some{l2s3_init()}, {==})
  +hnot_sv: {Bool.not(l2s3_seen_viol(end_st)) == True{} : Bool} =
    Equal.trans(Bool, Bool.not(l2s3_seen_viol(end_st)),
      maybe_l2s3_no_viol(l2s3_run_strengthen(steps)), True{},
      Equal.cong(Maybe<&2, L2S3>, Bool, m => maybe_l2s3_no_viol(m),
        Some{end_st}, l2s3_run_strengthen(steps),
        Equal.sym(Maybe<&2, L2S3>, l2s3_run_strengthen(steps), Some{end_st}, hrun)),
      hopt)
  l2s3_no_viol_implies_not_bad(end_st, Logic.not_true_to_false(l2s3_seen_viol(end_st), hnot_sv))

# ---------------------------------------------------------------------------
# 3. Direct k=1 strengthened `l2s` (`savedOkTS`): `0 -> 0` (ok) vs `1 -> 1` (bad)
# ---------------------------------------------------------------------------

# [impl->req~behavioral-k-induction~1]
type BitSt is Data:
  K0{}
  K1{}

def bitst_eq(+a: BitSt, +b: BitSt) -> Bool:
  match a b:
    case K0{} K0{}: True{}
    case K1{} K1{}: True{}
    case _ _: False{}

def maybe_bitst_eq(+a: Maybe<&2, BitSt>, +b: Maybe<&2, BitSt>) -> Bool:
  match a b:
    case None{} None{}: True{}
    case Some{x} Some{y}: bitst_eq(x, y)
    case _ _: False{}

def saved_ok_trans(+a: BitSt, +b: BitSt) -> Bool:
  bitst_eq(a, b)

def saved_ok_lemma(+s: BitSt) -> Bool:
  match s:
    case K0{}: True{}
    case K1{}: False{}

def saved_ok_fair(+s: BitSt) -> Bool:
  match s:
    case K0{}: False{}
    case K1{}: True{}

def saved_ok_viol(+s: BitSt) -> Bool:
  match s:
    case K0{}: False{}
    case K1{}: True{}

type L2SBit is Data:
  L2SBit{
    cur: BitSt,
    saved: Bool,
    saved_obs: Maybe<&2, BitSt>,
    seen_viol: Bool,
    seen_fair: Bool
  }

def l2sbit_bad(+st: L2SBit) -> Bool:
  match st:
    case L2SBit{cur, saved, so, sv, sf}:
      Bool.and(saved, Bool.and(maybe_bitst_eq(so, Some{cur}), Bool.and(sf, sv)))

def l2sbit_step_state(+st: L2SBit, +next_cur: BitSt, +snap: Bool) -> L2SBit:
  match st:
    case L2SBit{cur, False{}, _, sv, _}:
      match snap:
        case False{}:
          L2SBit{next_cur, False{}, None{}, Bool.or(saved_ok_viol(cur), sv), False{}}
        case True{}:
          L2SBit{next_cur, True{}, Some{cur}, Bool.or(saved_ok_viol(cur), sv), saved_ok_fair(cur)}
    case L2SBit{cur, True{}, so, sv, sf}:
      L2SBit{next_cur, True{}, so, Bool.or(saved_ok_viol(cur), sv), Bool.or(sf, saved_ok_fair(cur))}

def l2sbit_cur(+st: L2SBit) -> BitSt:
  match st:
    case L2SBit{cur, _, _, _, _}: cur

def saved_ok_restrict_trans(+s: BitSt, +s_next: BitSt) -> Bool:
  Bool.and(saved_ok_trans(s, s_next), Bool.and(saved_ok_lemma(s), saved_ok_lemma(s_next)))

# Direct k=1 step soundness on `savedOkTS.l2sSystemStrengthened`:
# any valid strengthened step from a non-bad state stays non-bad!
# [proof->req~behavioral-k-induction~1]
def saved_ok_strengthened_l2s_step1_sound(+st: L2SBit, +next_cur: BitSt, +snap: Bool,
    hprev: {l2sbit_bad(st) == False{} : Bool},
    htr: {saved_ok_restrict_trans(l2sbit_cur(st), next_cur) == True{} : Bool}) ->
    {l2sbit_bad(l2sbit_step_state(st, next_cur, snap)) == False{} : Bool}:
  match st next_cur:
    case L2SBit{K0{}, False{}, _, _, _} K0{}:
      match snap:
        case False{}: {==}
        case True{}: {==}
    case L2SBit{K0{}, True{}, None{}, _, _} K0{}: {==}
    case L2SBit{K0{}, True{}, Some{K1{}}, _, _} K0{}: {==}
    case L2SBit{K0{}, True{}, Some{K0{}}, _, False{}} K0{}: {==}
    case L2SBit{K0{}, True{}, Some{K0{}}, False{}, True{}} K0{}: {==}
    case L2SBit{K0{}, True{}, Some{K0{}}, True{}, True{}} K0{}:
      Logic.bool_absurd(hprev, {True{} == False{} : Bool})
    case L2SBit{K0{}, _, _, _, _} K1{}:
      Logic.false_eq_true_absurd(htr,
        {l2sbit_bad(l2sbit_step_state(st, K1{}, snap)) == False{} : Bool})
    case L2SBit{K1{}, _, _, _, _} K0{}:
      Logic.false_eq_true_absurd(htr,
        {l2sbit_bad(l2sbit_step_state(st, K0{}, snap)) == False{} : Bool})
    case L2SBit{K1{}, _, _, _, _} K1{}:
      Logic.false_eq_true_absurd(htr,
        {l2sbit_bad(l2sbit_step_state(st, K1{}, snap)) == False{} : Bool})

# ---------------------------------------------------------------------------
# 3b. Infinite-state strengthened counterexample certification (`infBranchTS`)
# ---------------------------------------------------------------------------

# [impl->req~behavioral-k-induction~1]
type St4 is Data:
  B0{}
  B1{}
  B2{}
  B3{}

def st4_eq(+a: St4, +b: St4) -> Bool:
  match a b:
    case B0{} B0{}: True{}
    case B1{} B1{}: True{}
    case B2{} B2{}: True{}
    case B3{} B3{}: True{}
    case _ _: False{}

def st4_eq_sound(+a: St4, +b: St4, h: {st4_eq(a, b) == True{} : Bool}) -> {a == b : St4}:
  match a b:
    case B0{} B0{}: {==}
    case B1{} B1{}: {==}
    case B2{} B2{}: {==}
    case B3{} B3{}: {==}
    case B0{} B1{}: Logic.false_eq_true_absurd(h, {B0{} == B1{} : St4})
    case B0{} B2{}: Logic.false_eq_true_absurd(h, {B0{} == B2{} : St4})
    case B0{} B3{}: Logic.false_eq_true_absurd(h, {B0{} == B3{} : St4})
    case B1{} B0{}: Logic.false_eq_true_absurd(h, {B1{} == B0{} : St4})
    case B1{} B2{}: Logic.false_eq_true_absurd(h, {B1{} == B2{} : St4})
    case B1{} B3{}: Logic.false_eq_true_absurd(h, {B1{} == B3{} : St4})
    case B2{} B0{}: Logic.false_eq_true_absurd(h, {B2{} == B0{} : St4})
    case B2{} B1{}: Logic.false_eq_true_absurd(h, {B2{} == B1{} : St4})
    case B2{} B3{}: Logic.false_eq_true_absurd(h, {B2{} == B3{} : St4})
    case B3{} B0{}: Logic.false_eq_true_absurd(h, {B3{} == B0{} : St4})
    case B3{} B1{}: Logic.false_eq_true_absurd(h, {B3{} == B1{} : St4})
    case B3{} B2{}: Logic.false_eq_true_absurd(h, {B3{} == B2{} : St4})

def maybe_st4_eq(+a: Maybe<&2, St4>, +b: Maybe<&2, St4>) -> Bool:
  match a b:
    case None{} None{}: True{}
    case Some{x} Some{y}: st4_eq(x, y)
    case _ _: False{}

# Infinite-state `Fin 4 x Int` product (`infBranchTS`):
# `0 -> 1 | 2 | 3`, `1 -> 0`, `2 -> 1`, `3 -> 3`; `fair(1)`, `viol(2)`, non-invariant `L(s) := s != 3`.
# [impl->req~behavioral-k-induction~1]
type InfBranchState is Data:
  InfBranchState{+obs: St4, +payload: IntLib.Integer}

def inf_branch_obs(+p: InfBranchState) -> St4:
  match p:
    case InfBranchState{o, _}: o

def st4_trans(+a: St4, +b: St4) -> Bool:
  match a b:
    case B0{} B1{}: True{}
    case B0{} B2{}: True{}
    case B0{} B3{}: True{}
    case B1{} B0{}: True{}
    case B2{} B1{}: True{}
    case B3{} B3{}: True{}
    case _ _: False{}

def st4_fair(+a: St4) -> Bool:
  match a:
    case B1{}: True{}
    case _: False{}

def st4_viol(+a: St4) -> Bool:
  match a:
    case B2{}: True{}
    case _: False{}

def st4_lemma(+a: St4) -> Bool:
  match a:
    case B3{}: False{}
    case _: True{}

def inf_branch_trans(+p: InfBranchState, +q: InfBranchState) -> Bool:
  st4_trans(inf_branch_obs(p), inf_branch_obs(q))

def inf_branch_fair(+p: InfBranchState) -> Bool:
  st4_fair(inf_branch_obs(p))

def inf_branch_viol(+p: InfBranchState) -> Bool:
  st4_viol(inf_branch_obs(p))

def inf_branch_lemma(+p: InfBranchState) -> Bool:
  st4_lemma(inf_branch_obs(p))

def inf_branch_restrict_trans(+p: InfBranchState, +q: InfBranchState) -> Bool:
  Bool.and(inf_branch_trans(p, q),
    Bool.and(inf_branch_lemma(p), inf_branch_lemma(q)))

# `FairObsCongruence` and `obs`-respecting lemma on infinite-state `infBranchTS`.
# [proof->req~behavioral-k-induction~1]
def inf_branch_obs_congruence(+p1: InfBranchState, +p2: InfBranchState, +q: InfBranchState,
    heq: {st4_eq(inf_branch_obs(p1), inf_branch_obs(p2)) == True{} : Bool}) ->
    Logic.And(
      {inf_branch_trans(p1, q) == inf_branch_trans(p2, q) : Bool},
      Logic.And(
        {inf_branch_fair(p1) == inf_branch_fair(p2) : Bool},
        Logic.And(
          {inf_branch_viol(p1) == inf_branch_viol(p2) : Bool},
          {inf_branch_lemma(p1) == inf_branch_lemma(p2) : Bool}))):
  +hobs: {inf_branch_obs(p1) == inf_branch_obs(p2) : St4} =
    st4_eq_sound(inf_branch_obs(p1), inf_branch_obs(p2), heq)
  (Equal.cong(St4, Bool, o => st4_trans(o, inf_branch_obs(q)), inf_branch_obs(p1), inf_branch_obs(p2), hobs),
   (Equal.cong(St4, Bool, o => st4_fair(o), inf_branch_obs(p1), inf_branch_obs(p2), hobs),
    (Equal.cong(St4, Bool, o => st4_viol(o), inf_branch_obs(p1), inf_branch_obs(p2), hobs),
     Equal.cong(St4, Bool, o => st4_lemma(o), inf_branch_obs(p1), inf_branch_obs(p2), hobs))))

# `inf_branch_lemma` (`obs != B3`) is NOT an invariant: `(B0, 0) -> (B3, 0)` violates it.
# [proof->req~behavioral-k-induction~1]
def inf_branch_lemma_not_invariant() ->
    {Bool.and(
      inf_branch_trans(InfBranchState{B0{}, IntLib.zero()}, InfBranchState{B3{}, IntLib.zero()}),
      Bool.not(inf_branch_lemma(InfBranchState{B3{}, IntLib.zero()}))) == True{} : Bool}:
  {==}

type L2SInfBranch is Data:
  L2SInfBranch{
    cur: InfBranchState,
    saved: Bool,
    saved_obs: Maybe<&2, St4>,
    seen_viol: Bool,
    seen_fair: Bool
  }

def l2s_inf_branch_init() -> L2SInfBranch:
  L2SInfBranch{InfBranchState{B0{}, IntLib.zero()}, False{}, None{}, False{}, False{}}

def l2s_inf_branch_cur(+st: L2SInfBranch) -> InfBranchState:
  match st:
    case L2SInfBranch{cur, _, _, _, _}: cur

def l2s_inf_branch_bad(+st: L2SInfBranch) -> Bool:
  match st:
    case L2SInfBranch{cur, saved, so, sv, sf}:
      Bool.and(saved, Bool.and(sv, Bool.and(sf, maybe_st4_eq(so, Some{inf_branch_obs(cur)}))))

def l2s_inf_branch_saved_ok(+st: L2SInfBranch) -> Bool:
  match st:
    case L2SInfBranch{_, _, None{}, _, _}: True{}
    case L2SInfBranch{_, _, Some{o}, _, _}: st4_lemma(o)

def l2s_inf_branch_step_state(+st: L2SInfBranch, +nxt: InfBranchState, +snap: Bool) -> L2SInfBranch:
  match st:
    case L2SInfBranch{cur, False{}, _, sv, _}:
      match snap:
        case False{}:
          L2SInfBranch{nxt, False{}, None{}, Bool.or(inf_branch_viol(cur), sv), False{}}
        case True{}:
          L2SInfBranch{nxt, True{}, Some{inf_branch_obs(cur)},
            Bool.or(inf_branch_viol(cur), sv), inf_branch_fair(cur)}
    case L2SInfBranch{cur, True{}, so, sv, sf}:
      L2SInfBranch{nxt, True{}, so,
        Bool.or(inf_branch_viol(cur), sv),
        Bool.or(sf, inf_branch_fair(cur))}

type InfBranchStep is Data:
  InfBranchStep{+nxt: InfBranchState, +snap: Bool}

def check_inf_branch_opt(+ok: Bool, +st: L2SInfBranch) -> Maybe<&2, L2SInfBranch>:
  match ok:
    case False{}: None{}
    case True{}: Some{st}

def inf_branch_restrict_step_checked(+st: L2SInfBranch, +nxt: InfBranchState, +snap: Bool) ->
    Maybe<&2, L2SInfBranch>:
  +nxt_st: L2SInfBranch = l2s_inf_branch_step_state(st, nxt, snap)
  check_inf_branch_opt(
    Bool.and(inf_branch_restrict_trans(l2s_inf_branch_cur(st), nxt),
      Bool.and(l2s_inf_branch_saved_ok(st), l2s_inf_branch_saved_ok(nxt_st))),
    nxt_st)

def inf_branch_run_restrict_opt(+steps: List<&2, InfBranchStep>, +mst: Maybe<&2, L2SInfBranch>) ->
    Maybe<&2, L2SInfBranch>:
  match steps mst:
    case Nil{} _: mst
    case _ None{}: None{}
    case InfBranchStep{nxt, snap} <> rest Some{st}:
      inf_branch_run_restrict_opt(rest, inf_branch_restrict_step_checked(st, nxt, snap))

def inf_branch_run_restrict(+steps: List<&2, InfBranchStep>) -> Maybe<&2, L2SInfBranch>:
  inf_branch_run_restrict_opt(steps, Some{l2s_inf_branch_init()})

def maybe_inf_branch_is_bad(+mst: Maybe<&2, L2SInfBranch>) -> Bool:
  match mst:
    case None{}: False{}
    case Some{st}: l2s_inf_branch_bad(st)

# 3-step strengthened `l2s` fair counterexample path with distinct integer payloads 0, 1, 2, 3.
def inf_branch_witness_steps() -> List<&2, InfBranchStep>:
  [InfBranchStep{InfBranchState{B2{}, IntLib.one()}, True{}},
   InfBranchStep{InfBranchState{B1{}, IntLib.of_nat(2n)}, False{}},
   InfBranchStep{InfBranchState{B0{}, IntLib.of_nat(3n)}, False{}}]

# Non-invariant restriction `s != B3` on infinite-state `infBranchTS` still soundly reaches
# `l2s_inf_branch_bad == True{}` with distinct integer payloads `0 -> 1 -> 2 -> 3`.
# [proof->req~behavioral-k-induction~1]
def inf_branch_strengthened_certifies_bad() ->
    {maybe_inf_branch_is_bad(inf_branch_run_restrict(inf_branch_witness_steps())) == True{} : Bool}:
  {==}

# ---------------------------------------------------------------------------
# 4. Soundness boundaries: `obs`-non-respecting lemma & non-invariant lemma
# ---------------------------------------------------------------------------

# [impl->req~behavioral-k-induction~1]
type HidState is Data:
  HidState{+obs: Bool, +hid: Bool}

def hid_obs(+s: HidState) -> Bool:
  match s:
    case HidState{o, _}: o

# `hiddenInvTS`: `trans (o, _) (o', h') := (o' == o) && (h' == False)`.
# Base transition relation depends ONLY on `obs`, so `FairObsCongruence` holds.
# [impl->req~behavioral-k-induction~1]
def hidden_inv_trans(+s: HidState, +s_next: HidState) -> Bool:
  match s s_next:
    case HidState{o, _} HidState{o1, h1}:
      Bool.and(Logic.bool_eq(o, o1), Bool.not(h1))

# `obs`-respecting lemma `L_obs(HidState{o, _}) := Bool.not(o)`.
def obs_respecting_lemma(+s: HidState) -> Bool:
  match s:
    case HidState{o, _}: Bool.not(o)

# Non-`obs`-respecting invariant lemma `L_hid(HidState{_, h}) := Bool.not(h)`.
def hidden_non_obs_lemma(+s: HidState) -> Bool:
  match s:
    case HidState{_, h}: Bool.not(h)

# Candidate lemmas evaluated directly as `HidState` predicates on `hiddenInvTS`:
#   - `ValidObsInvLemma{}`: `!obs` (1-inductive invariant AND respects `hid_obs`)
#   - `HiddenInvLemma{}`:   `!hid` (1-inductive invariant, does NOT respect `hid_obs`)
#   - `NonInvLemma{}`:      `obs`  (respects `hid_obs`, NOT an invariant from `(False, False)`)
# [impl->req~behavioral-k-induction~1]
type LemmaKind is Data:
  ValidObsInvLemma{}
  HiddenInvLemma{}
  NonInvLemma{}

def lemma_pred_hid(+lem: LemmaKind, +s: HidState) -> Bool:
  match lem:
    case ValidObsInvLemma{}: obs_respecting_lemma(s)
    case HiddenInvLemma{}: hidden_non_obs_lemma(s)
    case NonInvLemma{}: hid_obs(s)

def hidden_restrict_by(+lem: LemmaKind, +s: HidState, +s_next: HidState) -> Bool:
  Bool.and(hidden_inv_trans(s, s_next),
    Bool.and(lemma_pred_hid(lem, s), lemma_pred_hid(lem, s_next)))

def hidden_restrict_obs_trans(+s: HidState, +s_next: HidState) -> Bool:
  hidden_restrict_by(ValidObsInvLemma{}, s, s_next)

def hidden_restrict_hid_trans(+s: HidState, +s_next: HidState) -> Bool:
  hidden_restrict_by(HiddenInvLemma{}, s, s_next)

def hid_step_preserves(+lem: LemmaKind, +s: HidState, +s_next: HidState) -> Bool:
  Logic.imp_bool(Bool.and(lemma_pred_hid(lem, s), hidden_inv_trans(s, s_next)),
    lemma_pred_hid(lem, s_next))

def hid_all_steps_from(+lem: LemmaKind, +s: HidState) -> Bool:
  Bool.and(hid_step_preserves(lem, s, HidState{False{}, False{}}),
    Bool.and(hid_step_preserves(lem, s, HidState{False{}, True{}}),
      Bool.and(hid_step_preserves(lem, s, HidState{True{}, False{}}),
        hid_step_preserves(lem, s, HidState{True{}, True{}}))))

# Real 1-inductive invariance check on `hiddenInvTS` (`init = HidState{False, False}`).
def lemma_is_invariant(+lem: LemmaKind) -> Bool:
  Bool.and(lemma_pred_hid(lem, HidState{False{}, False{}}),
    Bool.and(hid_all_steps_from(lem, HidState{False{}, False{}}),
      Bool.and(hid_all_steps_from(lem, HidState{False{}, True{}}),
        Bool.and(hid_all_steps_from(lem, HidState{True{}, False{}}),
          hid_all_steps_from(lem, HidState{True{}, True{}})))))

# Real `hid_obs`-respecting check across all equal-`hid_obs` `HidState` pairs.
def lemma_respects_hid_obs(+lem: LemmaKind) -> Bool:
  Bool.and(
    Logic.bool_eq(lemma_pred_hid(lem, HidState{False{}, False{}}),
      lemma_pred_hid(lem, HidState{False{}, True{}})),
    Logic.bool_eq(lemma_pred_hid(lem, HidState{True{}, False{}}),
      lemma_pred_hid(lem, HidState{True{}, True{}})))

# Base `hidden_inv_trans` respects `hid_obs` for ALL `s1, s2, s_next`.
# [proof->req~behavioral-k-induction~1]
def hidden_base_obs_congruence(+s1: HidState, +s2: HidState, +s_next: HidState,
    heq: {Logic.bool_eq(hid_obs(s1), hid_obs(s2)) == True{} : Bool}) ->
    {hidden_inv_trans(s1, s_next) == hidden_inv_trans(s2, s_next) : Bool}:
  match s1 s2 s_next:
    case HidState{False{}, _} HidState{False{}, _} HidState{_, _}: {==}
    case HidState{True{}, _} HidState{True{}, _} HidState{_, _}: {==}
    case HidState{False{}, _} HidState{True{}, _} HidState{_, _}:
      Logic.false_eq_true_absurd(heq,
        {hidden_inv_trans(s1, s_next) == hidden_inv_trans(s2, s_next) : Bool})
    case HidState{True{}, _} HidState{False{}, _} HidState{_, _}:
      Logic.false_eq_true_absurd(heq,
        {hidden_inv_trans(s1, s_next) == hidden_inv_trans(s2, s_next) : Bool})

# Restricting by an `obs`-respecting lemma preserves `obs`-congruence for ALL `s1, s2, s_next`.
# [proof->req~behavioral-k-induction~1]
def restrict_preserves_obs_congruence(+s1: HidState, +s2: HidState, +s_next: HidState,
    heq: {Logic.bool_eq(hid_obs(s1), hid_obs(s2)) == True{} : Bool}) ->
    {hidden_restrict_obs_trans(s1, s_next) == hidden_restrict_obs_trans(s2, s_next) : Bool}:
  match s1 s2 s_next:
    case HidState{False{}, _} HidState{False{}, _} HidState{_, _}: {==}
    case HidState{True{}, _} HidState{True{}, _} HidState{_, _}: {==}
    case HidState{False{}, _} HidState{True{}, _} HidState{_, _}:
      Logic.false_eq_true_absurd(heq,
        {hidden_restrict_obs_trans(s1, s_next) == hidden_restrict_obs_trans(s2, s_next) : Bool})
    case HidState{True{}, _} HidState{False{}, _} HidState{_, _}:
      Logic.false_eq_true_absurd(heq,
        {hidden_restrict_obs_trans(s1, s_next) == hidden_restrict_obs_trans(s2, s_next) : Bool})

# Boundary witness: restricting by non-`obs`-respecting `hidden_non_obs_lemma` breaks
# `FairObsCongruence` on `HidState{False, False}` vs `HidState{False, True}`!
# [proof->req~behavioral-k-induction~1]
def hidden_non_obs_lemma_breaks_congruence() ->
    {Bool.and(
      Logic.bool_eq(hid_obs(HidState{False{}, False{}}), hid_obs(HidState{False{}, True{}})),
      Bool.and(
        hidden_restrict_hid_trans(HidState{False{}, False{}}, HidState{False{}, False{}}),
        Bool.not(hidden_restrict_hid_trans(HidState{False{}, True{}}, HidState{False{}, False{}}))))
      == True{} : Bool}:
  {==}

# Non-invariant boundary (`nonInvRestrictTS`): `0 -> 1 | 2`, `1 -> 0`, `2 -> 1`, `fair(S1)`, `viol(S2)`.
# Restricting by non-invariant `L(s) := s != S2` hides the fair counterexample `0 -> 2 -> 1 -> 0`.
# [impl->req~behavioral-k-induction~1]
def non_inv_trans(+s: St3, +s_next: St3) -> Bool:
  match s s_next:
    case S0{} S1{}: True{}
    case S0{} S2{}: True{}
    case S1{} S0{}: True{}
    case S2{} S1{}: True{}
    case _ _: False{}

def non_inv_fair(+s: St3) -> Bool:
  match s:
    case S1{}: True{}
    case _: False{}

def non_inv_restrict_trans(+s: St3, +s_next: St3) -> Bool:
  Bool.and(non_inv_trans(s, s_next),
    Bool.and(strengthen_lemma(s), strengthen_lemma(s_next)))

def non_inv_l2s_step_state(+st: L2S3, +next_cur: St3, +snap: Bool) -> L2S3:
  match st:
    case L2S3{cur, False{}, _, sv, _}:
      match snap:
        case False{}:
          L2S3{next_cur, False{}, None{}, Bool.or(strengthen_viol(cur), sv), False{}}
        case True{}:
          L2S3{next_cur, True{}, Some{cur}, Bool.or(strengthen_viol(cur), sv), non_inv_fair(cur)}
    case L2S3{cur, True{}, so, sv, sf}:
      L2S3{next_cur, True{}, so, Bool.or(strengthen_viol(cur), sv), Bool.or(sf, non_inv_fair(cur))}

def non_inv_restrict_step_checked(+st: L2S3, +next_cur: St3, +snap: Bool) -> Maybe<&2, L2S3>:
  +nxt: L2S3 = non_inv_l2s_step_state(st, next_cur, snap)
  check_opt3(
    Bool.and(non_inv_restrict_trans(l2s3_cur(st), next_cur),
      Bool.and(l2s3_saved_ok(st), l2s3_saved_ok(nxt))),
    nxt)

def non_inv_run_restrict_opt(+steps: List<&2, Step3>, +mst: Maybe<&2, L2S3>) -> Maybe<&2, L2S3>:
  match steps mst:
    case Nil{} _: mst
    case _ None{}: None{}
    case Step3{nxt, snap} <> rest Some{st}:
      non_inv_run_restrict_opt(rest, non_inv_restrict_step_checked(st, nxt, snap))

def non_inv_run_restrict(+steps: List<&2, Step3>) -> Maybe<&2, L2S3>:
  non_inv_run_restrict_opt(steps, Some{l2s3_init()})

def non_inv_unrestricted_step_checked(+st: L2S3, +next_cur: St3, +snap: Bool) -> Maybe<&2, L2S3>:
  check_opt3(non_inv_trans(l2s3_cur(st), next_cur),
    non_inv_l2s_step_state(st, next_cur, snap))

def non_inv_run_unrestricted_opt(+steps: List<&2, Step3>, +mst: Maybe<&2, L2S3>) -> Maybe<&2, L2S3>:
  match steps mst:
    case Nil{} _: mst
    case _ None{}: None{}
    case Step3{nxt, snap} <> rest Some{st}:
      non_inv_run_unrestricted_opt(rest, non_inv_unrestricted_step_checked(st, nxt, snap))

def non_inv_run_unrestricted(+steps: List<&2, Step3>) -> Maybe<&2, L2S3>:
  non_inv_run_unrestricted_opt(steps, Some{l2s3_init()})

def non_inv_seen_viol_step_aux(+cur: St3, +saved: Bool, +so: Maybe<&2, St3>, +sf: Bool,
    +next_cur: St3, +snap: Bool,
    htr: {non_inv_restrict_trans(cur, next_cur) == True{} : Bool}) ->
    {l2s3_seen_viol(non_inv_l2s_step_state(L2S3{cur, saved, so, False{}, sf}, next_cur, snap)) == False{} : Bool}:
  match cur saved snap:
    case S0{} False{} False{}: {==}
    case S0{} False{} True{}: {==}
    case S0{} True{} _: {==}
    case S1{} False{} False{}: {==}
    case S1{} False{} True{}: {==}
    case S1{} True{} _: {==}
    case S2{} _ _:
      match next_cur:
        case S0{}:
          Logic.false_eq_true_absurd(htr,
            {l2s3_seen_viol(non_inv_l2s_step_state(L2S3{S2{}, saved, so, False{}, sf}, S0{}, snap)) == False{} : Bool})
        case S1{}:
          Logic.false_eq_true_absurd(htr,
            {l2s3_seen_viol(non_inv_l2s_step_state(L2S3{S2{}, saved, so, False{}, sf}, S1{}, snap)) == False{} : Bool})
        case S2{}:
          Logic.false_eq_true_absurd(htr,
            {l2s3_seen_viol(non_inv_l2s_step_state(L2S3{S2{}, saved, so, False{}, sf}, S2{}, snap)) == False{} : Bool})

def non_inv_restrict_l2s_seen_viol_step(+st: L2S3, +next_cur: St3, +snap: Bool,
    hsv: {l2s3_seen_viol(st) == False{} : Bool},
    htr: {non_inv_restrict_trans(l2s3_cur(st), next_cur) == True{} : Bool}) ->
    {l2s3_seen_viol(non_inv_l2s_step_state(st, next_cur, snap)) == False{} : Bool}:
  match st:
    case L2S3{cur, saved, so, False{}, sf}:
      non_inv_seen_viol_step_aux(cur, saved, so, sf, next_cur, snap, htr)
    case L2S3{cur, saved, so, True{}, sf}:
      Logic.bool_absurd(hsv,
        {l2s3_seen_viol(non_inv_l2s_step_state(L2S3{cur, saved, so, True{}, sf}, next_cur, snap)) == False{} : Bool})

def non_inv_checked_step_no_viol_aux(+ok: Bool, +st: L2S3, +next_cur: St3, +snap: Bool,
    hok: {Bool.and(non_inv_restrict_trans(l2s3_cur(st), next_cur),
      Bool.and(l2s3_saved_ok(st), l2s3_saved_ok(non_inv_l2s_step_state(st, next_cur, snap)))) == ok : Bool},
    hsv: {l2s3_seen_viol(st) == False{} : Bool}) ->
    {maybe_l2s3_no_viol(check_opt3(ok, non_inv_l2s_step_state(st, next_cur, snap))) == True{} : Bool}:
  match ok:
    case False{}: {==}
    case True{}:
      +htr: {non_inv_restrict_trans(l2s3_cur(st), next_cur) == True{} : Bool} =
        Logic.and_left(non_inv_restrict_trans(l2s3_cur(st), next_cur),
          Bool.and(l2s3_saved_ok(st), l2s3_saved_ok(non_inv_l2s_step_state(st, next_cur, snap))), hok)
      +hnext_sv: {l2s3_seen_viol(non_inv_l2s_step_state(st, next_cur, snap)) == False{} : Bool} =
        non_inv_restrict_l2s_seen_viol_step(st, next_cur, snap, hsv, htr)
      Equal.cong(Bool, Bool, b => Bool.not(b),
        l2s3_seen_viol(non_inv_l2s_step_state(st, next_cur, snap)), False{}, hnext_sv)

def non_inv_run_restrict_no_viol(+steps: List<&2, Step3>, +mst: Maybe<&2, L2S3>,
    hinv: {maybe_l2s3_no_viol(mst) == True{} : Bool}) ->
    {maybe_l2s3_no_viol(non_inv_run_restrict_opt(steps, mst)) == True{} : Bool}:
  match steps mst:
    case Nil{} None{}: {==}
    case Nil{} Some{_}: hinv
    case Step3{_, _} <> _ None{}: {==}
    case Step3{nxt, snap} <> rest Some{st}:
      +hsv: {l2s3_seen_viol(st) == False{} : Bool} = Logic.not_true_to_false(l2s3_seen_viol(st), hinv)
      non_inv_run_restrict_no_viol(rest, non_inv_restrict_step_checked(st, nxt, snap),
        non_inv_checked_step_no_viol_aux(
          Bool.and(non_inv_restrict_trans(l2s3_cur(st), nxt),
            Bool.and(l2s3_saved_ok(st), l2s3_saved_ok(non_inv_l2s_step_state(st, nxt, snap)))),
          st, nxt, snap, {==}, hsv))

# On `nonInvRestrictTS.restrict (s != S2)`, NO finite run ever reaches `l2s3_bad`...
# [proof->req~behavioral-k-induction~1]
def non_inv_restrict_l2s_never_bad(+steps: List<&2, Step3>, +end_st: L2S3,
    hrun: {non_inv_run_restrict(steps) == Some{end_st} : Maybe<&2, L2S3>}) ->
    {l2s3_bad(end_st) == False{} : Bool}:
  +hopt: {maybe_l2s3_no_viol(non_inv_run_restrict(steps)) == True{} : Bool} =
    non_inv_run_restrict_no_viol(steps, Some{l2s3_init()}, {==})
  +hnot_sv: {Bool.not(l2s3_seen_viol(end_st)) == True{} : Bool} =
    Equal.trans(Bool, Bool.not(l2s3_seen_viol(end_st)),
      maybe_l2s3_no_viol(non_inv_run_restrict(steps)), True{},
      Equal.cong(Maybe<&2, L2S3>, Bool, m => maybe_l2s3_no_viol(m),
        Some{end_st}, non_inv_run_restrict(steps),
        Equal.sym(Maybe<&2, L2S3>, non_inv_run_restrict(steps), Some{end_st}, hrun)),
      hopt)
  l2s3_no_viol_implies_not_bad(end_st, Logic.not_true_to_false(l2s3_seen_viol(end_st), hnot_sv))

# ...YET unrestricted `nonInvRestrictTS` reaches `l2s3_bad` in 3 steps (`0 -> 2 -> 1 -> 0`)!
def non_inv_bad_witness_steps() -> List<&2, Step3>:
  [Step3{S2{}, True{}}, Step3{S1{}, False{}}, Step3{S0{}, False{}}]

def maybe_l2s3_is_bad(+mst: Maybe<&2, L2S3>) -> Bool:
  match mst:
    case None{}: False{}
    case Some{st}: l2s3_bad(st)

# [proof->req~behavioral-k-induction~1]
def non_inv_unrestricted_has_bad_lasso() ->
    {maybe_l2s3_is_bad(non_inv_run_unrestricted(non_inv_bad_witness_steps())) == True{} : Bool}:
  {==}

# ---------------------------------------------------------------------------
# 5. Unbounded model emptiness (`viol = True`, `NO_RUN`), vacuity transfer,
#    and infinite-state fair-lasso feasibility (`HAS_RUN`)
# ---------------------------------------------------------------------------

# `vacuousFairTS`: `init b := b == False`, `trans _ b' := b' == False`, `fair b := b`.
# Every finite prefix length `n` is valid, yet `l2s` emptiness (`viol = True`) proves `NO_RUN`!
# [impl->req~behavioral-k-induction~1]
def vac_init(+b: Bool) -> Bool:
  Bool.not(b)

def vac_trans(+_cur: Bool, +nxt: Bool) -> Bool:
  Bool.not(nxt)

def vac_prefix(+n: Nat) -> List<&2, Bool>:
  match n:
    case 0n: [False{}]
    case 1n+np: False{} <> vac_prefix(np)

def vac_path_from(+rest: List<&2, Bool>, +cur: Bool) -> Bool:
  match rest:
    case Nil{}: True{}
    case nxt <> tail: Bool.and(vac_trans(cur, nxt), vac_path_from(tail, nxt))

def vac_is_init_path(+path: List<&2, Bool>) -> Bool:
  match path:
    case Nil{}: True{}
    case b0 <> rest: Bool.and(vac_init(b0), vac_path_from(rest, b0))

def vac_prefix_path_from(+n: Nat) -> {vac_path_from(vac_prefix(n), False{}) == True{} : Bool}:
  match n:
    case 0n: {==}
    case 1n+np: vac_prefix_path_from(np)

# For EVERY `n : Nat`, `vacuousFairTS` has a valid initial path of length `n` (`¬ NoInitPath n`).
# [proof->req~behavioral-k-induction~1]
def vacuous_all_prefixes_valid(+n: Nat) -> {vac_is_init_path(vac_prefix(n)) == True{} : Bool}:
  match n:
    case 0n: {==}
    case 1n+np: vac_prefix_path_from(np)

# `l2s` emptiness (`viol := True{}`) state over `Bool` with 1 fairness condition `fair(b) = b`.
# [impl->req~behavioral-k-induction~1]
type L2SEmp is Data:
  L2SEmp{
    cur: Bool,
    saved: Bool,
    saved_obs: Maybe<&2, Bool>,
    seen_viol: Bool,
    seen_fair: Bool
  }

def maybe_bool_eq(+a: Maybe<&2, Bool>, +b: Maybe<&2, Bool>) -> Bool:
  match a b:
    case None{} None{}: True{}
    case Some{x} Some{y}: Logic.bool_eq(x, y)
    case _ _: False{}

def l2s_emp_init() -> L2SEmp:
  L2SEmp{False{}, False{}, None{}, False{}, False{}}

def l2s_emp_bad(+st: L2SEmp) -> Bool:
  match st:
    case L2SEmp{cur, saved, so, sv, sf}:
      Bool.and(saved, Bool.and(sv, Bool.and(sf, maybe_bool_eq(so, Some{cur}))))

# Emptiness step (`viol := True{}`, so `seen_viol` latches `True{}` on every step!).
def l2s_emp_step_state(+st: L2SEmp, +next_cur: Bool, +snap: Bool) -> L2SEmp:
  match st:
    case L2SEmp{cur, False{}, _, _, _}:
      match snap:
        case False{}:
          L2SEmp{next_cur, False{}, None{}, True{}, False{}}
        case True{}:
          L2SEmp{next_cur, True{}, Some{cur}, True{}, cur}
    case L2SEmp{cur, True{}, so, _, sf}:
      L2SEmp{next_cur, True{}, so, True{}, Bool.or(sf, cur)}

type EmpStep is Data:
  EmpStep{+next_cur: Bool, +snap: Bool}

def l2s_emp_cur(+st: L2SEmp) -> Bool:
  match st:
    case L2SEmp{cur, _, _, _, _}: cur

def check_emp_opt(+ok: Bool, +st: L2SEmp) -> Maybe<&2, L2SEmp>:
  match ok:
    case False{}: None{}
    case True{}: Some{st}

def vac_emp_step_checked(+st: L2SEmp, +next_cur: Bool, +snap: Bool) -> Maybe<&2, L2SEmp>:
  check_emp_opt(vac_trans(l2s_emp_cur(st), next_cur), l2s_emp_step_state(st, next_cur, snap))

def vac_emp_run_opt(+steps: List<&2, EmpStep>, +mst: Maybe<&2, L2SEmp>) -> Maybe<&2, L2SEmp>:
  match steps mst:
    case Nil{} _: mst
    case _ None{}: None{}
    case EmpStep{nxt, snap} <> rest Some{st}:
      vac_emp_run_opt(rest, vac_emp_step_checked(st, nxt, snap))

def vac_emp_run(+steps: List<&2, EmpStep>) -> Maybe<&2, L2SEmp>:
  vac_emp_run_opt(steps, Some{l2s_emp_init()})

# 1-inductive invariant for `vacuousFairTS` emptiness: `cur == False && seen_fair == False`.
# [impl->req~behavioral-k-induction~1]
def vac_emp_inv(+st: L2SEmp) -> Bool:
  match st:
    case L2SEmp{cur, _, _, _, sf}:
      Bool.and(Bool.not(cur), Bool.not(sf))

# [proof->req~behavioral-k-induction~1]
def vacuous_emptiness_inv_init() -> {vac_emp_inv(l2s_emp_init()) == True{} : Bool}:
  {==}

# [proof->req~behavioral-k-induction~1]
def vacuous_emptiness_inv_step(+st: L2SEmp, +next_cur: Bool, +snap: Bool,
    hinv: {vac_emp_inv(st) == True{} : Bool},
    htr: {vac_trans(l2s_emp_cur(st), next_cur) == True{} : Bool}) ->
    {vac_emp_inv(l2s_emp_step_state(st, next_cur, snap)) == True{} : Bool}:
  match st next_cur:
    case L2SEmp{False{}, False{}, _, _, False{}} False{}:
      match snap:
        case False{}: {==}
        case True{}: {==}
    case L2SEmp{False{}, True{}, _, _, False{}} False{}: {==}
    case L2SEmp{False{}, _, _, _, True{}} False{}:
      Logic.false_eq_true_absurd(hinv,
        {vac_emp_inv(l2s_emp_step_state(st, False{}, snap)) == True{} : Bool})
    case L2SEmp{True{}, _, _, _, _} False{}:
      Logic.false_eq_true_absurd(hinv,
        {vac_emp_inv(l2s_emp_step_state(st, False{}, snap)) == True{} : Bool})
    case L2SEmp{_, _, _, _, _} True{}:
      Logic.false_eq_true_absurd(htr,
        {vac_emp_inv(l2s_emp_step_state(st, True{}, snap)) == True{} : Bool})

def vac_emp_inv_implies_not_bad(+st: L2SEmp,
    hinv: {vac_emp_inv(st) == True{} : Bool}) -> {l2s_emp_bad(st) == False{} : Bool}:
  match st:
    case L2SEmp{False{}, False{}, _, _, False{}}: {==}
    case L2SEmp{False{}, True{}, _, False{}, False{}}: {==}
    case L2SEmp{False{}, True{}, _, True{}, False{}}: {==}
    case L2SEmp{False{}, _, _, _, True{}}:
      Logic.false_eq_true_absurd(hinv, {l2s_emp_bad(st) == False{} : Bool})
    case L2SEmp{True{}, _, _, _, _}:
      Logic.false_eq_true_absurd(hinv, {l2s_emp_bad(st) == False{} : Bool})

def maybe_vac_emp_inv(+mst: Maybe<&2, L2SEmp>) -> Bool:
  match mst:
    case None{}: True{}
    case Some{st}: vac_emp_inv(st)

def vac_emp_checked_inv_aux(+ok: Bool, +st: L2SEmp, +next_cur: Bool, +snap: Bool,
    hok: {vac_trans(l2s_emp_cur(st), next_cur) == ok : Bool},
    hinv: {vac_emp_inv(st) == True{} : Bool}) ->
    {maybe_vac_emp_inv(check_emp_opt(ok, l2s_emp_step_state(st, next_cur, snap))) == True{} : Bool}:
  match ok:
    case False{}: {==}
    case True{}: vacuous_emptiness_inv_step(st, next_cur, snap, hinv, hok)

def vac_emp_run_inv(+steps: List<&2, EmpStep>, +mst: Maybe<&2, L2SEmp>,
    hinv: {maybe_vac_emp_inv(mst) == True{} : Bool}) ->
    {maybe_vac_emp_inv(vac_emp_run_opt(steps, mst)) == True{} : Bool}:
  match steps mst:
    case Nil{} None{}: {==}
    case Nil{} Some{_}: hinv
    case EmpStep{_, _} <> _ None{}: {==}
    case EmpStep{nxt, snap} <> rest Some{st}:
      vac_emp_run_inv(rest, vac_emp_step_checked(st, nxt, snap),
        vac_emp_checked_inv_aux(vac_trans(l2s_emp_cur(st), nxt), st, nxt, snap, {==}, hinv))

# Full reachability `NO_RUN` emptiness proof for `vacuousFairTS`: for ANY finite step
# sequence on `l2s` emptiness (`viol = True`), `l2s_emp_bad == False`.
# [proof->req~behavioral-k-induction~1]
def vacuous_emptiness_never_bad(+steps: List<&2, EmpStep>, +end_st: L2SEmp,
    hrun: {vac_emp_run(steps) == Some{end_st} : Maybe<&2, L2SEmp>}) ->
    {l2s_emp_bad(end_st) == False{} : Bool}:
  +hopt: {maybe_vac_emp_inv(vac_emp_run(steps)) == True{} : Bool} =
    vac_emp_run_inv(steps, Some{l2s_emp_init()}, {==})
  +hinv_end: {vac_emp_inv(end_st) == True{} : Bool} =
    Equal.trans(Bool, vac_emp_inv(end_st), maybe_vac_emp_inv(vac_emp_run(steps)), True{},
      Equal.cong(Maybe<&2, L2SEmp>, Bool, m => maybe_vac_emp_inv(m),
        Some{end_st}, vac_emp_run(steps),
        Equal.sym(Maybe<&2, L2SEmp>, vac_emp_run(steps), Some{end_st}, hrun)),
      hopt)
  vac_emp_inv_implies_not_bad(end_st, hinv_end)

# ---------------------------------------------------------------------------
# 6. Vacuity transfer (`vacuous_asserts_all`) and `assert [ false ]` / `1 = 0`
# ---------------------------------------------------------------------------

# Finite-model assertion evaluation over a list of candidate trace satisfaction bits
# (`True` = satisfying trace of model `m`, `False` = rejected trace).
# [impl->req~behavioral-k-induction~1]
type AssertKind is Data:
  AssertTrue{}
  AssertFalse{}
  AssertIfFlag{}
  AssertUnconfirmed{}

def eval_assert(+kind: AssertKind, +flag: Bool) -> Bool:
  match kind:
    case AssertTrue{}: True{}
    case AssertFalse{}: False{}
    case AssertIfFlag{}: flag
    case AssertUnconfirmed{}: Bool.not(flag)

type TraceItem is Data:
  TraceItem{+sat: Bool, +flag: Bool}

def model_possible(+traces: List<&2, TraceItem>) -> Bool:
  match traces:
    case Nil{}: False{}
    case TraceItem{sat, _} <> rest: Bool.or(sat, model_possible(rest))

def model_asserts(+traces: List<&2, TraceItem>, +kind: AssertKind) -> Bool:
  match traces:
    case Nil{}: True{}
    case TraceItem{sat, fl} <> rest:
      Bool.and(Logic.imp_bool(sat, eval_assert(kind, fl)), model_asserts(rest, kind))

# Vacuity transfer: `model_possible(traces) == False{}` implies `model_asserts(traces, kind) == True{}`
# for EVERY assertion `kind` (including `AssertFalse` and `AssertUnconfirmed`, #215)!
# [proof->req~behavioral-k-induction~1]
def vacuous_asserts_all(+traces: List<&2, TraceItem>, +kind: AssertKind,
    hvac: {model_possible(traces) == False{} : Bool}) ->
    {model_asserts(traces, kind) == True{} : Bool}:
  match traces:
    case Nil{}: {==}
    case TraceItem{False{}, _} <> rest:
      vacuous_asserts_all(rest, kind, hvac)
    case TraceItem{True{}, fl} <> rest:
      Logic.bool_absurd(hvac,
        {model_asserts(TraceItem{True{}, fl} <> rest, kind) == True{} : Bool})

# Exact equivalence between `¬ model_possible(traces)` and `model_asserts(traces, AssertFalse{})`
# (matching `¬ m.Possible ∅ ↔ m.Asserts (assert [ 1 = 0 ])`).
# [proof->req~behavioral-k-induction~1]
def vacuous_iff_asserts_false(+traces: List<&2, TraceItem>) ->
    {Bool.not(model_possible(traces)) == model_asserts(traces, AssertFalse{}) : Bool}:
  match traces:
    case Nil{}: {==}
    case TraceItem{False{}, _} <> rest:
      vacuous_iff_asserts_false(rest)
    case TraceItem{True{}, _} <> _:
      {==}

# ---------------------------------------------------------------------------
# 7. Infinite-state fair-lasso feasibility (`feasibleInfTS`, `HAS_RUN`)
# ---------------------------------------------------------------------------

# [impl->req~behavioral-k-induction~1]
type FeasInfState is Data:
  FeasInfState{+obs: Bool, +payload: IntLib.Integer}

def feas_obs(+p: FeasInfState) -> Bool:
  match p:
    case FeasInfState{o, _}: o

def feas_trans(+p: FeasInfState, +q: FeasInfState) -> Bool:
  match p q:
    case FeasInfState{False{}, _} FeasInfState{True{}, _}: True{}
    case FeasInfState{True{}, _} FeasInfState{False{}, _}: True{}
    case _ _: False{}

def feas_fair(+p: FeasInfState) -> Bool:
  feas_obs(p)

# `FairObsCongruence` on infinite-state `feasibleInfTS` over unbounded `IntLib.Integer` payloads.
# [proof->req~behavioral-k-induction~1]
def feasible_inf_obs_congruence(+p1: FeasInfState, +p2: FeasInfState, +q: FeasInfState,
    heq: {Logic.bool_eq(feas_obs(p1), feas_obs(p2)) == True{} : Bool}) ->
    Logic.And(
      {feas_trans(p1, q) == feas_trans(p2, q) : Bool},
      {feas_fair(p1) == feas_fair(p2) : Bool}):
  match p1 p2 q:
    case FeasInfState{False{}, _} FeasInfState{False{}, _} FeasInfState{False{}, _}: ({==}, {==})
    case FeasInfState{False{}, _} FeasInfState{False{}, _} FeasInfState{True{}, _}: ({==}, {==})
    case FeasInfState{True{}, _} FeasInfState{True{}, _} FeasInfState{False{}, _}: ({==}, {==})
    case FeasInfState{True{}, _} FeasInfState{True{}, _} FeasInfState{True{}, _}: ({==}, {==})
    case FeasInfState{False{}, _} FeasInfState{True{}, _} FeasInfState{_, _}:
      Logic.false_eq_true_absurd(heq,
        Logic.And({feas_trans(p1, q) == feas_trans(p2, q) : Bool},
          {feas_fair(p1) == feas_fair(p2) : Bool}))
    case FeasInfState{True{}, _} FeasInfState{False{}, _} FeasInfState{_, _}:
      Logic.false_eq_true_absurd(heq,
        Logic.And({feas_trans(p1, q) == feas_trans(p2, q) : Bool},
          {feas_fair(p1) == feas_fair(p2) : Bool}))

type L2SFeasInf is Data:
  L2SFeasInf{
    cur: FeasInfState,
    saved: Bool,
    saved_obs: Maybe<&2, Bool>,
    seen_viol: Bool,
    seen_fair: Bool
  }

def l2s_feas_init() -> L2SFeasInf:
  L2SFeasInf{FeasInfState{False{}, IntLib.zero()}, False{}, None{}, False{}, False{}}

def l2s_feas_bad(+st: L2SFeasInf) -> Bool:
  match st:
    case L2SFeasInf{cur, saved, so, sv, sf}:
      Bool.and(saved, Bool.and(sv, Bool.and(sf, maybe_bool_eq(so, Some{feas_obs(cur)}))))

def l2s_feas_step_state(+st: L2SFeasInf, +nxt: FeasInfState, +snap: Bool) -> L2SFeasInf:
  match st:
    case L2SFeasInf{cur, False{}, _, _, _}:
      match snap:
        case False{}:
          L2SFeasInf{nxt, False{}, None{}, True{}, False{}}
        case True{}:
          L2SFeasInf{nxt, True{}, Some{feas_obs(cur)}, True{}, feas_fair(cur)}
    case L2SFeasInf{cur, True{}, so, _, sf}:
      L2SFeasInf{nxt, True{}, so, True{}, Bool.or(sf, feas_fair(cur))}

type FeasStep is Data:
  FeasStep{+nxt: FeasInfState, +snap: Bool}

def check_feas_opt(+ok: Bool, +st: L2SFeasInf) -> Maybe<&2, L2SFeasInf>:
  match ok:
    case False{}: None{}
    case True{}: Some{st}

def l2s_feas_cur(+st: L2SFeasInf) -> FeasInfState:
  match st:
    case L2SFeasInf{cur, _, _, _, _}: cur

def feas_run_opt(+steps: List<&2, FeasStep>, +mst: Maybe<&2, L2SFeasInf>) -> Maybe<&2, L2SFeasInf>:
  match steps mst:
    case Nil{} _: mst
    case _ None{}: None{}
    case FeasStep{nxt, snap} <> rest Some{st}:
      feas_run_opt(rest,
        check_feas_opt(feas_trans(l2s_feas_cur(st), nxt), l2s_feas_step_state(st, nxt, snap)))

def feas_run(+steps: List<&2, FeasStep>) -> Maybe<&2, L2SFeasInf>:
  feas_run_opt(steps, Some{l2s_feas_init()})

def maybe_feas_is_bad(+mst: Maybe<&2, L2SFeasInf>) -> Bool:
  match mst:
    case None{}: False{}
    case Some{st}: l2s_feas_bad(st)

def feas_witness_steps() -> List<&2, FeasStep>:
  [FeasStep{FeasInfState{True{}, IntLib.one()}, True{}},
   FeasStep{FeasInfState{False{}, IntLib.of_nat(2n)}, False{}}]

# Infinite-state 2-step `l2s` emptiness path `(False, 0) -> (True, 1) -> (False, 2)`
# reaches `l2s_feas_bad == True{}` (`HAS_RUN`) despite distinct integer payloads!
# [proof->req~behavioral-k-induction~1]
def feasible_inf_emptiness_certifies_bad() ->
    {maybe_feas_is_bad(feas_run(feas_witness_steps())) == True{} : Bool}:
  {==}

# ---------------------------------------------------------------------------
# 8. Infinite-state `l2s` emptiness boundary (`counterTS`)
# ---------------------------------------------------------------------------

# [impl->req~behavioral-k-induction~1]
def counter_init(+x: IntLib.Integer) -> Bool:
  IntLib.int_eq(x, IntLib.zero())

def counter_trans(+x: IntLib.Integer, +y: IntLib.Integer) -> Bool:
  IntLib.int_eq(y, IntLib.int_add(x, IntLib.one()))

# Every integer state has a valid successor `x + 1` in `counterTS`.
# [proof->req~behavioral-k-induction~1]
def counter_has_succ(+x: IntLib.Integer) ->
    {counter_trans(x, IntLib.int_add(x, IntLib.one())) == True{} : Bool}:
  IntLib.int_eq_refl(IntLib.int_add(x, IntLib.one()))

# First three counter states `0, 1, 2` are pairwise distinct (`0 != 1`, `0 != 2`, `1 != 2`).
# [proof->req~behavioral-k-induction~1]
def counter_no_loop_012() ->
    {Bool.and(
      Bool.not(IntLib.int_eq(IntLib.zero(), IntLib.one())),
      Bool.and(
        Bool.not(IntLib.int_eq(IntLib.zero(), IntLib.of_nat(2n))),
        Bool.not(IntLib.int_eq(IntLib.one(), IntLib.of_nat(2n))))) == True{} : Bool}:
  {==}
