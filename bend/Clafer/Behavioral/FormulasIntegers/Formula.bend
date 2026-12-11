import Base
import ../../../Common/Logic.bend as Logic
import ../../../Common/Nat.bend as NatLib
import ../../../Common/Fin.bend as FinLib
import ../TracesLifetime/Trace.bend as Trace
import ../TracesLifetime/Lifetime.bend as Lifetime
import ../TracesLifetime/Past.bend as Past
import ./Environment.bend as Environment

# Resolved behavioral source/core formula ASTs, pure-Data observation context,
# independent signed source denotation, classical raw evaluation, and ordinary
# infinite-time core evaluation over finite-lasso signals.
# Canonical Lean references: Clafer/Behavioral/{Formula,Denotation,Lowering}.lean
# (Juodisius et al. §5 Definitions 4–5, §6.1, T2/T7, D1, issue #187).

# ---------------------------------------------------------------------------
# Pure Data ASTs (zero closures)
# ---------------------------------------------------------------------------

# [impl->req~behavioral-signed-normalization~1]
type QuantKind is Data:
  QAll{}
  QSome{}
  QNo{}
  QOne{}
  QLone{}

# Pure-Data set/domain expressions (matches Clafer/Behavioral/Environment.lean::SetExpr).
# [impl->req~behavioral-environments~1]
type DomRef is Data:
  DEmpty{}
  DInTable{+id: Nat}
  DThisSingleton{}
  DThisLive{}
  DThisParent{}
  DLocal{+idx: Nat}
  DDeclLive{+decl: Nat}
  DCurrentDeref{+decl: Nat, +head: Nat}
  DParentOf{+d: DomRef}
  DDerefOf{+decl: Nat, +d: DomRef}
  DUnion{+a: DomRef, +b: DomRef}
  DInter{+a: DomRef, +b: DomRef}
  DDiff{+a: DomRef, +b: DomRef}

# Pure-Data atomic observations (matches total SetAtom + explicit lifetime atoms).
# [impl->req~behavioral-environments~1]
type AtomRef is Data:
  AConstFalse{}
  AConstTrue{}
  AInTable{+id: Nat}
  AIsLiveThis{}
  AIsLiveLocal{+idx: Nat}
  AStartsThis{}
  AEndsThis{}
  AParentPresent{}
  ALocalHasObj{+idx: Nat, +obj: Nat}
  AInhabited{+d: DomRef}
  ADomEq{+a: DomRef, +b: DomRef}
  ADomSubset{+a: DomRef, +b: DomRef}

# Resolved behavioral source formula (future + past + anchors + quantifiers + letSet).
# [impl->req~behavioral-formula-denotation~1]
# [impl->req~behavioral-past-formulas~1]
type SourceFormula is Data:
  FAtom{+a: AtomRef}
  FTruth{}
  FNot{+p: SourceFormula}
  FAnd{+p: SourceFormula, +q: SourceFormula}
  FOr{+p: SourceFormula, +q: SourceFormula}
  FImplies{+p: SourceFormula, +q: SourceFormula}
  FIff{+p: SourceFormula, +q: SourceFormula}
  FXor{+p: SourceFormula, +q: SourceFormula}
  FIte{+c: SourceFormula, +p: SourceFormula, +q: SourceFormula}
  FNext{+p: SourceFormula}
  FEventually{+p: SourceFormula}
  FAlways{+p: SourceFormula}
  FUntil{+p: SourceFormula, +q: SourceFormula}
  FWeakUntil{+p: SourceFormula, +q: SourceFormula}
  FPrevious{+p: SourceFormula}
  FWeakPrevious{+p: SourceFormula}
  FOnce{+p: SourceFormula}
  FHistorically{+p: SourceFormula}
  FSince{+p: SourceFormula, +q: SourceFormula}
  FTriggered{+p: SourceFormula, +q: SourceFormula}
  FInitially{+p: SourceFormula}
  FFinally{+p: SourceFormula}
  FQuant{+q: QuantKind, +dom: DomRef, +body: SourceFormula}
  FLetSet{+dom: DomRef, +body: SourceFormula}

# Ordinary infinite-time core temporal formula (classical negation + unbounded temporal).
# [impl->req~behavioral-signed-normalization~1]
# [impl->req~behavioral-past-formulas~1]
type CoreFormula is Data:
  CAtom{+a: AtomRef}
  CTruth{}
  CNot{+p: CoreFormula}
  CAnd{+p: CoreFormula, +q: CoreFormula}
  COr{+p: CoreFormula, +q: CoreFormula}
  CNext{+p: CoreFormula}
  CUntil{+p: CoreFormula, +q: CoreFormula}
  CWeakUntil{+p: CoreFormula, +q: CoreFormula}
  CPrevious{+p: CoreFormula}
  CSince{+p: CoreFormula, +q: CoreFormula}
  CQuant{+q: QuantKind, +dom: DomRef, +body: CoreFormula}
  CLetSet{+dom: DomRef, +body: CoreFormula}

# Pure-Data observation context (lasso trace + tabulated atom/domain tables).
# [impl->req~behavioral-environments~1]
type ObsCtx<-n: Nat, -nu: Nat, -last: Nat> is Data:
  ObsCtx{
    +tr: Trace.LassoTrace<n, nu, last>,
    +atom_tbl: List<&2, Lifetime.Sig(last)>,
    +dom_tbl: List<&2, FinLib.Vec(FinLib.Vec(Bool, nu), 1n+last)>
  }

def obs_trace(-n: Nat, -nu: Nat, -last: Nat, ctx: ObsCtx<n, nu, last>) ->
    Trace.LassoTrace<n, nu, last>:
  match ctx:
    case ObsCtx{tr, _, _}: tr

def obs_atom_tbl(-n: Nat, -nu: Nat, -last: Nat, ctx: ObsCtx<n, nu, last>) ->
    List<&2, Lifetime.Sig(last)>:
  match ctx:
    case ObsCtx{_, atbl, _}: atbl

def obs_dom_tbl(-n: Nat, -nu: Nat, -last: Nat, ctx: ObsCtx<n, nu, last>) ->
    List<&2, FinLib.Vec(FinLib.Vec(Bool, nu), 1n+last)>:
  match ctx:
    case ObsCtx{_, _, dtbl}: dtbl

# ---------------------------------------------------------------------------
# Generic Data-first vector helpers
# ---------------------------------------------------------------------------

def vec_repeat(-A: Data, +m: Nat, +x: A) -> FinLib.Vec(A, m):
  match m:
    case 0n: FinLib.VNil{}
    case 1n+mp: FinLib.Cell{x, vec_repeat(A, mp, x)}

def vec_append(-A: Data, +a: Nat, +b: Nat,
    +xs: FinLib.Vec(A, a), +ys: FinLib.Vec(A, b)) -> FinLib.Vec(A, Nat.add(a, b)):
  match a:
    case 0n: ys
    case 1n+ap:
      match xs:
        case FinLib.Cell{hd, tl}: FinLib.Cell{hd, vec_append(A, ap, b, tl, ys)}

def vec_take(-A: Data, +a: Nat, +b: Nat,
    +xs: FinLib.Vec(A, Nat.add(a, b))) -> FinLib.Vec(A, a):
  match a:
    case 0n: FinLib.VNil{}
    case 1n+ap:
      match xs:
        case FinLib.Cell{hd, tl}: FinLib.Cell{hd, vec_take(A, ap, b, tl)}

def vec_drop(-A: Data, +a: Nat, +b: Nat,
    +xs: FinLib.Vec(A, Nat.add(a, b))) -> FinLib.Vec(A, b):
  match a:
    case 0n: xs
    case 1n+ap:
      match xs:
        case FinLib.Cell{_, tl}: vec_drop(A, ap, b, tl)

def vec1_head(-A: Data, +xs: FinLib.Vec(A, 1n)) -> A:
  match xs:
    case FinLib.Cell{hd, _}: hd

def vec_bool_eq(+m: Nat, +a: FinLib.Vec(Bool, m), +b: FinLib.Vec(Bool, m)) -> Bool:
  match m:
    case 0n: True{}
    case 1n+mp:
      match a b:
        case FinLib.Cell{ha, ta} FinLib.Cell{hb, tb}:
          Bool.and(Logic.bool_eq(ha, hb), vec_bool_eq(mp, ta, tb))

def lift_nat_to_at(-p: Nat, +m: Maybe<&2, FinLib.At(p)>) -> Maybe<&2, FinLib.At(1n+p)>:
  match m:
    case None{}: None{}
    case Some{i}: Some{FinLib.NextIndex{i}}

def nat_to_at(+n: Nat, +k: Nat) -> Maybe<&2, FinLib.At(n)>:
  match n k:
    case 0n _: None{}
    case 1n+_ 0n: Some{FinLib.ZeroIndex{}}
    case 1n+p 1n+kp: lift_nat_to_at(p, nat_to_at(p, kp))

def nth_sig(+last: Nat, +xs: List<&2, Lifetime.Sig(last)>, +idx: Nat) -> Lifetime.Sig(last):
  match xs idx:
    case Nil{} _: Lifetime.sig_const(last, False{})
    case h <> _ 0n: h
    case _ <> t 1n+p: nth_sig(last, t, p)

def nth_dom(+nu: Nat, +last: Nat,
    +xs: List<&2, FinLib.Vec(FinLib.Vec(Bool, nu), 1n+last)>, +idx: Nat) ->
    FinLib.Vec(FinLib.Vec(Bool, nu), 1n+last):
  match xs idx:
    case Nil{} _: vec_repeat(FinLib.Vec(Bool, nu), 1n+last, Lifetime.vec_const(nu, False{}))
    case h <> _ 0n: h
    case _ <> t 1n+p: nth_dom(nu, last, t, p)

# ---------------------------------------------------------------------------
# Tabulated past temporal operators over Sig(last) (reusing Past.bend)
# ---------------------------------------------------------------------------

def previous_sig_from(+last: Nat, +loop: FinLib.At(1n+last), +a: Lifetime.Sig(last),
    +m: Nat, +t: Nat) -> FinLib.Vec(Bool, m):
  match m:
    case 0n: FinLib.VNil{}
    case 1n+mp:
      FinLib.Cell{Past.previous_at(last, loop, a, t),
        previous_sig_from(last, loop, a, mp, 1n+t)}

def since_sig_from(+last: Nat, +loop: FinLib.At(1n+last),
    +a: Lifetime.Sig(last), +b: Lifetime.Sig(last), +m: Nat, +t: Nat) -> FinLib.Vec(Bool, m):
  match m:
    case 0n: FinLib.VNil{}
    case 1n+mp:
      FinLib.Cell{Past.since_at(last, loop, a, b, t),
        since_sig_from(last, loop, a, b, mp, 1n+t)}

def life_previous_sig_from(+last: Nat, +loop: FinLib.At(1n+last),
    +P: Lifetime.Sig(last), +a: Lifetime.Sig(last), +m: Nat, +t: Nat) -> FinLib.Vec(Bool, m):
  match m:
    case 0n: FinLib.VNil{}
    case 1n+mp:
      FinLib.Cell{Past.life_previous(last, loop, P, a, t),
        life_previous_sig_from(last, loop, P, a, mp, 1n+t)}

def life_weak_previous_sig_from(+last: Nat, +loop: FinLib.At(1n+last),
    +P: Lifetime.Sig(last), +a: Lifetime.Sig(last), +m: Nat, +t: Nat) -> FinLib.Vec(Bool, m):
  match m:
    case 0n: FinLib.VNil{}
    case 1n+mp:
      FinLib.Cell{Past.life_weak_previous(last, loop, P, a, t),
        life_weak_previous_sig_from(last, loop, P, a, mp, 1n+t)}

def life_once_sig_from(+last: Nat, +loop: FinLib.At(1n+last),
    +P: Lifetime.Sig(last), +a: Lifetime.Sig(last), +m: Nat, +t: Nat) -> FinLib.Vec(Bool, m):
  match m:
    case 0n: FinLib.VNil{}
    case 1n+mp:
      FinLib.Cell{Past.life_once(last, loop, P, a, t),
        life_once_sig_from(last, loop, P, a, mp, 1n+t)}

def life_historically_sig_from(+last: Nat, +loop: FinLib.At(1n+last),
    +P: Lifetime.Sig(last), +a: Lifetime.Sig(last), +m: Nat, +t: Nat) -> FinLib.Vec(Bool, m):
  match m:
    case 0n: FinLib.VNil{}
    case 1n+mp:
      FinLib.Cell{Past.life_historically(last, loop, P, a, t),
        life_historically_sig_from(last, loop, P, a, mp, 1n+t)}

def life_since_sig_from(+last: Nat, +loop: FinLib.At(1n+last),
    +P: Lifetime.Sig(last), +a: Lifetime.Sig(last), +b: Lifetime.Sig(last),
    +m: Nat, +t: Nat) -> FinLib.Vec(Bool, m):
  match m:
    case 0n: FinLib.VNil{}
    case 1n+mp:
      FinLib.Cell{Past.life_since(last, loop, P, a, b, t),
        life_since_sig_from(last, loop, P, a, b, mp, 1n+t)}

def life_triggered_sig_from(+last: Nat, +loop: FinLib.At(1n+last),
    +P: Lifetime.Sig(last), +a: Lifetime.Sig(last), +b: Lifetime.Sig(last),
    +m: Nat, +t: Nat) -> FinLib.Vec(Bool, m):
  match m:
    case 0n: FinLib.VNil{}
    case 1n+mp:
      FinLib.Cell{Past.life_triggered(last, loop, P, a, b, t),
        life_triggered_sig_from(last, loop, P, a, b, mp, 1n+t)}

# [impl->req~behavioral-past-formulas~1]
def previous_sig(+last: Nat, +loop: FinLib.At(1n+last), +a: Lifetime.Sig(last)) ->
    Lifetime.Sig(last):
  previous_sig_from(last, loop, a, 1n+last, 0n)

# [impl->req~behavioral-past-formulas~1]
def since_sig(+last: Nat, +loop: FinLib.At(1n+last),
    +a: Lifetime.Sig(last), +b: Lifetime.Sig(last)) -> Lifetime.Sig(last):
  since_sig_from(last, loop, a, b, 1n+last, 0n)

# [impl->req~behavioral-past-formulas~1]
def life_previous_sig(+last: Nat, +loop: FinLib.At(1n+last),
    +P: Lifetime.Sig(last), +a: Lifetime.Sig(last)) -> Lifetime.Sig(last):
  life_previous_sig_from(last, loop, P, a, 1n+last, 0n)

# [impl->req~behavioral-past-formulas~1]
def life_weak_previous_sig(+last: Nat, +loop: FinLib.At(1n+last),
    +P: Lifetime.Sig(last), +a: Lifetime.Sig(last)) -> Lifetime.Sig(last):
  life_weak_previous_sig_from(last, loop, P, a, 1n+last, 0n)

# [impl->req~behavioral-past-formulas~1]
def life_once_sig(+last: Nat, +loop: FinLib.At(1n+last),
    +P: Lifetime.Sig(last), +a: Lifetime.Sig(last)) -> Lifetime.Sig(last):
  life_once_sig_from(last, loop, P, a, 1n+last, 0n)

# [impl->req~behavioral-past-formulas~1]
def life_historically_sig(+last: Nat, +loop: FinLib.At(1n+last),
    +P: Lifetime.Sig(last), +a: Lifetime.Sig(last)) -> Lifetime.Sig(last):
  life_historically_sig_from(last, loop, P, a, 1n+last, 0n)

# [impl->req~behavioral-past-formulas~1]
def life_since_sig(+last: Nat, +loop: FinLib.At(1n+last),
    +P: Lifetime.Sig(last), +a: Lifetime.Sig(last), +b: Lifetime.Sig(last)) -> Lifetime.Sig(last):
  life_since_sig_from(last, loop, P, a, b, 1n+last, 0n)

# [impl->req~behavioral-past-formulas~1]
def life_triggered_sig(+last: Nat, +loop: FinLib.At(1n+last),
    +P: Lifetime.Sig(last), +a: Lifetime.Sig(last), +b: Lifetime.Sig(last)) -> Lifetime.Sig(last):
  life_triggered_sig_from(last, loop, P, a, b, 1n+last, 0n)

# ---------------------------------------------------------------------------
# Live, birth, death, domain, and atomic observation evaluators
# ---------------------------------------------------------------------------

def live_sig_go(+nu: Nat, +m: Nat,
    +lvs: FinLib.Vec(FinLib.Vec(Bool, nu), m), +x: FinLib.At(nu)) -> FinLib.Vec(Bool, m):
  match m:
    case 0n: FinLib.VNil{}
    case 1n+mp:
      match lvs:
        case FinLib.Cell{lv, tl}:
          FinLib.Cell{FinLib.get(Bool, nu, lv, x), live_sig_go(nu, mp, tl, x)}

def live_sig_of(+n: Nat, +nu: Nat, +last: Nat,
    +tr: Trace.LassoTrace<n, nu, last>, +x: FinLib.At(nu)) -> Lifetime.Sig(last):
  live_sig_go(nu, 1n+last, Trace.trace_live(n, nu, last, tr), x)

def starts_sig_of(+n: Nat, +nu: Nat, +last: Nat,
    +tr: Trace.LassoTrace<n, nu, last>, +x: FinLib.At(nu)) -> Lifetime.Sig(last):
  +lv: Lifetime.Sig(last) = live_sig_of(n, nu, last, tr, x)
  +lp: FinLib.At(1n+last) = Trace.trace_loop(n, nu, last, tr)
  Lifetime.sig_and(last, lv, Lifetime.sig_not(last, previous_sig(last, lp, lv)))

def ends_sig_of(+n: Nat, +nu: Nat, +last: Nat,
    +tr: Trace.LassoTrace<n, nu, last>, +x: FinLib.At(nu)) -> Lifetime.Sig(last):
  +lv: Lifetime.Sig(last) = live_sig_of(n, nu, last, tr, x)
  +lp: FinLib.At(1n+last) = Trace.trace_loop(n, nu, last, tr)
  Lifetime.sig_and(last, lv, Lifetime.sig_not(last, Lifetime.next_sig(last, lp, lv)))

def mask_if_live_b(+nu: Nat, +is_l: Bool, +x: FinLib.At(nu)) -> FinLib.Vec(Bool, nu):
  match is_l:
    case False{}: Lifetime.vec_const(nu, False{})
    case True{}: Environment.singleton_mask(nu, x)

def mask_if_live(+nu: Nat, +lv: FinLib.Vec(Bool, nu), +x: FinLib.At(nu)) -> FinLib.Vec(Bool, nu):
  mask_if_live_b(nu, FinLib.get(Bool, nu, lv, x), x)

def this_live_dom_go(+nu: Nat, +m: Nat,
    +lvs: FinLib.Vec(FinLib.Vec(Bool, nu), m), +x: FinLib.At(nu)) ->
    FinLib.Vec(FinLib.Vec(Bool, nu), m):
  match m:
    case 0n: FinLib.VNil{}
    case 1n+mp:
      match lvs:
        case FinLib.Cell{lv, tl}:
          FinLib.Cell{mask_if_live(nu, lv, x), this_live_dom_go(nu, mp, tl, x)}

def this_parent_mask(+nu: Nat, +lv: FinLib.Vec(Bool, nu),
    +mp: Maybe<&2, FinLib.At(nu)>) -> FinLib.Vec(Bool, nu):
  match mp:
    case None{}: Lifetime.vec_const(nu, False{})
    case Some{p}: mask_if_live(nu, lv, p)

def this_parent_dom_go(+nu: Nat, +m: Nat,
    +lvs: FinLib.Vec(FinLib.Vec(Bool, nu), m), +mp: Maybe<&2, FinLib.At(nu)>) ->
    FinLib.Vec(FinLib.Vec(Bool, nu), m):
  match m:
    case 0n: FinLib.VNil{}
    case 1n+mp2:
      match lvs:
        case FinLib.Cell{lv, tl}:
          FinLib.Cell{this_parent_mask(nu, lv, mp), this_parent_dom_go(nu, mp2, tl, mp)}

def decl_live_dom_go(+nu: Nat, +m: Nat,
    +hd_mask: FinLib.Vec(Bool, nu), +lvs: FinLib.Vec(FinLib.Vec(Bool, nu), m)) ->
    FinLib.Vec(FinLib.Vec(Bool, nu), m):
  match m:
    case 0n: FinLib.VNil{}
    case 1n+mp:
      match lvs:
        case FinLib.Cell{lv, tl}:
          FinLib.Cell{Lifetime.vec_and(nu, hd_mask, lv), decl_live_dom_go(nu, mp, hd_mask, tl)}

def deref_row_live_b(+n: Nat, +nu: Nat, +is_l: Bool, +d: FinLib.At(n), +h: FinLib.At(nu),
    +lv: FinLib.Vec(Bool, nu),
    +dr: FinLib.Vec(FinLib.Vec(FinLib.Vec(Bool, nu), nu), n)) -> FinLib.Vec(Bool, nu):
  match is_l:
    case False{}: Lifetime.vec_const(nu, False{})
    case True{}:
      Lifetime.vec_and(nu,
        FinLib.get(FinLib.Vec(Bool, nu), nu,
          FinLib.get(FinLib.Vec(FinLib.Vec(Bool, nu), nu), n, dr, d), h),
        lv)

def deref_row_live(+n: Nat, +nu: Nat, +d: FinLib.At(n), +h: FinLib.At(nu),
    +lv: FinLib.Vec(Bool, nu),
    +dr: FinLib.Vec(FinLib.Vec(FinLib.Vec(Bool, nu), nu), n)) -> FinLib.Vec(Bool, nu):
  deref_row_live_b(n, nu, FinLib.get(Bool, nu, lv, h), d, h, lv, dr)

def current_deref_dom_go(+n: Nat, +nu: Nat, +d: FinLib.At(n), +h: FinLib.At(nu),
    +m: Nat, +lvs: FinLib.Vec(FinLib.Vec(Bool, nu), m),
    +drs: FinLib.Vec(FinLib.Vec(FinLib.Vec(FinLib.Vec(Bool, nu), nu), n), m)) ->
    FinLib.Vec(FinLib.Vec(Bool, nu), m):
  match m:
    case 0n: FinLib.VNil{}
    case 1n+mp:
      match lvs drs:
        case FinLib.Cell{lv, tl_lv} FinLib.Cell{dr, tl_dr}:
          FinLib.Cell{deref_row_live(n, nu, d, h, lv, dr),
            current_deref_dom_go(n, nu, d, h, mp, tl_lv, tl_dr)}

def parent_step_b(+nu: Nat, +in_s: Bool, +lv: FinLib.Vec(Bool, nu),
    +mp: Maybe<&2, FinLib.At(nu)>, +rest: FinLib.Vec(Bool, nu)) -> FinLib.Vec(Bool, nu):
  match in_s:
    case False{}: rest
    case True{}: Lifetime.vec_or(nu, this_parent_mask(nu, lv, mp), rest)

def parent_image_slot(+nu: Nat, +par_vec: FinLib.Vec(Maybe<&2, FinLib.At(nu)>, nu),
    +lv: FinLib.Vec(Bool, nu), +k: Nat,
    +dm: FinLib.Vec(Bool, k), +ps: FinLib.Vec(Maybe<&2, FinLib.At(nu)>, k)) ->
    FinLib.Vec(Bool, nu):
  match k:
    case 0n: Lifetime.vec_const(nu, False{})
    case 1n+kp:
      match dm ps:
        case FinLib.Cell{in_s, t_dm} FinLib.Cell{mp, t_ps}:
          parent_step_b(nu, in_s, lv, mp,
            parent_image_slot(nu, par_vec, lv, kp, t_dm, t_ps))

def parent_of_dom_go(+nu: Nat, +par_vec: FinLib.Vec(Maybe<&2, FinLib.At(nu)>, nu),
    +m: Nat, +dms: FinLib.Vec(FinLib.Vec(Bool, nu), m),
    +lvs: FinLib.Vec(FinLib.Vec(Bool, nu), m)) -> FinLib.Vec(FinLib.Vec(Bool, nu), m):
  match m:
    case 0n: FinLib.VNil{}
    case 1n+mp:
      match dms lvs:
        case FinLib.Cell{dm, t_dm} FinLib.Cell{lv, t_lv}:
          FinLib.Cell{parent_image_slot(nu, par_vec, lv, nu, dm, par_vec),
            parent_of_dom_go(nu, par_vec, mp, t_dm, t_lv)}

def deref_step_b(+nu: Nat, +active: Bool, +row: FinLib.Vec(Bool, nu),
    +lv: FinLib.Vec(Bool, nu), +rest: FinLib.Vec(Bool, nu)) -> FinLib.Vec(Bool, nu):
  match active:
    case False{}: rest
    case True{}: Lifetime.vec_or(nu, Lifetime.vec_and(nu, row, lv), rest)

def deref_image_slot(+nu: Nat, +lv: FinLib.Vec(Bool, nu),
    +k: Nat, +dm: FinLib.Vec(Bool, k), +lv_src: FinLib.Vec(Bool, k),
    +rows: FinLib.Vec(FinLib.Vec(Bool, nu), k)) -> FinLib.Vec(Bool, nu):
  match k:
    case 0n: Lifetime.vec_const(nu, False{})
    case 1n+kp:
      match dm lv_src rows:
        case FinLib.Cell{in_s, t_dm} FinLib.Cell{src_l, t_lv} FinLib.Cell{row, t_rows}:
          deref_step_b(nu, Bool.and(in_s, src_l), row, lv,
            deref_image_slot(nu, lv, kp, t_dm, t_lv, t_rows))

def deref_of_dom_go(+n: Nat, +nu: Nat, +d: FinLib.At(n), +m: Nat,
    +dms: FinLib.Vec(FinLib.Vec(Bool, nu), m),
    +lvs: FinLib.Vec(FinLib.Vec(Bool, nu), m),
    +drs: FinLib.Vec(FinLib.Vec(FinLib.Vec(FinLib.Vec(Bool, nu), nu), n), m)) ->
    FinLib.Vec(FinLib.Vec(Bool, nu), m):
  match m:
    case 0n: FinLib.VNil{}
    case 1n+mp:
      match dms lvs drs:
        case FinLib.Cell{dm, t_dm} FinLib.Cell{lv, t_lv} FinLib.Cell{dr, t_dr}:
          FinLib.Cell{
            deref_image_slot(nu, lv, nu, dm, lv,
              FinLib.get(FinLib.Vec(FinLib.Vec(Bool, nu), nu), n, dr, d)),
            deref_of_dom_go(n, nu, d, mp, t_dm, t_lv, t_dr)}

def zip_dom_or(+nu: Nat, +m: Nat,
    +xs: FinLib.Vec(FinLib.Vec(Bool, nu), m),
    +ys: FinLib.Vec(FinLib.Vec(Bool, nu), m)) -> FinLib.Vec(FinLib.Vec(Bool, nu), m):
  match m:
    case 0n: FinLib.VNil{}
    case 1n+mp:
      match xs ys:
        case FinLib.Cell{hx, tx} FinLib.Cell{hy, ty}:
          FinLib.Cell{Lifetime.vec_or(nu, hx, hy), zip_dom_or(nu, mp, tx, ty)}

def zip_dom_and(+nu: Nat, +m: Nat,
    +xs: FinLib.Vec(FinLib.Vec(Bool, nu), m),
    +ys: FinLib.Vec(FinLib.Vec(Bool, nu), m)) -> FinLib.Vec(FinLib.Vec(Bool, nu), m):
  match m:
    case 0n: FinLib.VNil{}
    case 1n+mp:
      match xs ys:
        case FinLib.Cell{hx, tx} FinLib.Cell{hy, ty}:
          FinLib.Cell{Lifetime.vec_and(nu, hx, hy), zip_dom_and(nu, mp, tx, ty)}

def zip_dom_diff(+nu: Nat, +m: Nat,
    +xs: FinLib.Vec(FinLib.Vec(Bool, nu), m),
    +ys: FinLib.Vec(FinLib.Vec(Bool, nu), m)) -> FinLib.Vec(FinLib.Vec(Bool, nu), m):
  match m:
    case 0n: FinLib.VNil{}
    case 1n+mp:
      match xs ys:
        case FinLib.Cell{hx, tx} FinLib.Cell{hy, ty}:
          FinLib.Cell{Lifetime.vec_and(nu, hx, Lifetime.vec_not(nu, hy)),
            zip_dom_diff(nu, mp, tx, ty)}

def eval_decl_live_opt(+n: Nat, +nu: Nat, +last: Nat,
    +tr: Trace.LassoTrace<n, nu, last>, +md: Maybe<&2, FinLib.At(n)>) ->
    FinLib.Vec(FinLib.Vec(Bool, nu), 1n+last):
  match md:
    case None{}:
      vec_repeat(FinLib.Vec(Bool, nu), 1n+last, Lifetime.vec_const(nu, False{}))
    case Some{d_at}:
      decl_live_dom_go(nu, 1n+last,
        FinLib.get(FinLib.Vec(Bool, nu), n, Trace.ids_head(n, nu, Trace.trace_ids(n, nu, last, tr)), d_at),
        Trace.trace_live(n, nu, last, tr))

def eval_current_deref_opt(+n: Nat, +nu: Nat, +last: Nat,
    +tr: Trace.LassoTrace<n, nu, last>,
    +md: Maybe<&2, FinLib.At(n)>, +mh: Maybe<&2, FinLib.At(nu)>) ->
    FinLib.Vec(FinLib.Vec(Bool, nu), 1n+last):
  match md mh:
    case Some{d_at} Some{h_at}:
      current_deref_dom_go(n, nu, d_at, h_at, 1n+last,
        Trace.trace_live(n, nu, last, tr), Trace.trace_deref(n, nu, last, tr))
    case _ _:
      vec_repeat(FinLib.Vec(Bool, nu), 1n+last, Lifetime.vec_const(nu, False{}))

def eval_deref_of_opt(+n: Nat, +nu: Nat, +last: Nat,
    +tr: Trace.LassoTrace<n, nu, last>, +md: Maybe<&2, FinLib.At(n)>,
    +dms: FinLib.Vec(FinLib.Vec(Bool, nu), 1n+last)) ->
    FinLib.Vec(FinLib.Vec(Bool, nu), 1n+last):
  match md:
    case None{}:
      vec_repeat(FinLib.Vec(Bool, nu), 1n+last, Lifetime.vec_const(nu, False{}))
    case Some{d_at}:
      deref_of_dom_go(n, nu, d_at, 1n+last, dms,
        Trace.trace_live(n, nu, last, tr), Trace.trace_deref(n, nu, last, tr))

# [impl->req~behavioral-environments~1]
def eval_dom_sig(+n: Nat, +nu: Nat, +last: Nat,
    +ctx: ObsCtx<n, nu, last>, +env: Environment.ListEnv<nu>, +d: DomRef) ->
    FinLib.Vec(FinLib.Vec(Bool, nu), 1n+last):
  match d:
    case DEmpty{}:
      vec_repeat(FinLib.Vec(Bool, nu), 1n+last, Lifetime.vec_const(nu, False{}))
    case DInTable{id}:
      nth_dom(nu, last, obs_dom_tbl(n, nu, last, ctx), id)
    case DThisSingleton{}:
      vec_repeat(FinLib.Vec(Bool, nu), 1n+last,
        Environment.singleton_mask(nu, Environment.list_env_this(nu, env)))
    case DThisLive{}:
      this_live_dom_go(nu, 1n+last,
        Trace.trace_live(n, nu, last, obs_trace(n, nu, last, ctx)),
        Environment.list_env_this(nu, env))
    case DThisParent{}:
      +tr: Trace.LassoTrace<n, nu, last> = obs_trace(n, nu, last, ctx)
      this_parent_dom_go(nu, 1n+last, Trace.trace_live(n, nu, last, tr),
        FinLib.get(Maybe<&2, FinLib.At(nu)>, nu,
          Trace.ids_parent(n, nu, Trace.trace_ids(n, nu, last, tr)),
          Environment.list_env_this(nu, env)))
    case DLocal{idx}:
      vec_repeat(FinLib.Vec(Bool, nu), 1n+last, Environment.lookup_list_env(nu, env, idx))
    case DDeclLive{decl}:
      eval_decl_live_opt(n, nu, last, obs_trace(n, nu, last, ctx), nat_to_at(n, decl))
    case DCurrentDeref{decl, head}:
      eval_current_deref_opt(n, nu, last, obs_trace(n, nu, last, ctx),
        nat_to_at(n, decl), nat_to_at(nu, head))
    case DParentOf{sub}:
      +tr: Trace.LassoTrace<n, nu, last> = obs_trace(n, nu, last, ctx)
      parent_of_dom_go(nu, Trace.ids_parent(n, nu, Trace.trace_ids(n, nu, last, tr)), 1n+last,
        eval_dom_sig(n, nu, last, ctx, env, sub), Trace.trace_live(n, nu, last, tr))
    case DDerefOf{decl, sub}:
      eval_deref_of_opt(n, nu, last, obs_trace(n, nu, last, ctx), nat_to_at(n, decl),
        eval_dom_sig(n, nu, last, ctx, env, sub))
    case DUnion{a, b}:
      zip_dom_or(nu, 1n+last,
        eval_dom_sig(n, nu, last, ctx, env, a),
        eval_dom_sig(n, nu, last, ctx, env, b))
    case DInter{a, b}:
      zip_dom_and(nu, 1n+last,
        eval_dom_sig(n, nu, last, ctx, env, a),
        eval_dom_sig(n, nu, last, ctx, env, b))
    case DDiff{a, b}:
      zip_dom_diff(nu, 1n+last,
        eval_dom_sig(n, nu, last, ctx, env, a),
        eval_dom_sig(n, nu, last, ctx, env, b))

def local_live_sig_go(+nu: Nat, +m: Nat,
    +mask: FinLib.Vec(Bool, nu), +lvs: FinLib.Vec(FinLib.Vec(Bool, nu), m)) -> FinLib.Vec(Bool, m):
  match m:
    case 0n: FinLib.VNil{}
    case 1n+mp:
      match lvs:
        case FinLib.Cell{lv, tl}:
          FinLib.Cell{FinLib.vec_any_true(nu, Lifetime.vec_and(nu, mask, lv)),
            local_live_sig_go(nu, mp, mask, tl)}

def mask_has_opt(+nu: Nat, +mask: FinLib.Vec(Bool, nu), +mi: Maybe<&2, FinLib.At(nu)>) -> Bool:
  match mi:
    case None{}: False{}
    case Some{i}: FinLib.get(Bool, nu, mask, i)

def mask_has_nat(+nu: Nat, +mask: FinLib.Vec(Bool, nu), +obj: Nat) -> Bool:
  mask_has_opt(nu, mask, nat_to_at(nu, obj))

def dom_inhabited_sig(+nu: Nat, +m: Nat,
    +dms: FinLib.Vec(FinLib.Vec(Bool, nu), m)) -> FinLib.Vec(Bool, m):
  match m:
    case 0n: FinLib.VNil{}
    case 1n+mp:
      match dms:
        case FinLib.Cell{dm, tl}:
          FinLib.Cell{FinLib.vec_any_true(nu, dm), dom_inhabited_sig(nu, mp, tl)}

def dom_eq_sig(+nu: Nat, +m: Nat,
    +xs: FinLib.Vec(FinLib.Vec(Bool, nu), m),
    +ys: FinLib.Vec(FinLib.Vec(Bool, nu), m)) -> FinLib.Vec(Bool, m):
  match m:
    case 0n: FinLib.VNil{}
    case 1n+mp:
      match xs ys:
        case FinLib.Cell{hx, tx} FinLib.Cell{hy, ty}:
          FinLib.Cell{vec_bool_eq(nu, hx, hy), dom_eq_sig(nu, mp, tx, ty)}

def dom_subset_sig(+nu: Nat, +m: Nat,
    +xs: FinLib.Vec(FinLib.Vec(Bool, nu), m),
    +ys: FinLib.Vec(FinLib.Vec(Bool, nu), m)) -> FinLib.Vec(Bool, m):
  match m:
    case 0n: FinLib.VNil{}
    case 1n+mp:
      match xs ys:
        case FinLib.Cell{hx, tx} FinLib.Cell{hy, ty}:
          FinLib.Cell{FinLib.vec_all_true(nu, Lifetime.vec_imp(nu, hx, hy)),
            dom_subset_sig(nu, mp, tx, ty)}

# [impl->req~behavioral-environments~1]
def eval_atom_sig(+n: Nat, +nu: Nat, +last: Nat,
    +ctx: ObsCtx<n, nu, last>, +env: Environment.ListEnv<nu>, +a: AtomRef) -> Lifetime.Sig(last):
  match a:
    case AConstFalse{}: Lifetime.sig_const(last, False{})
    case AConstTrue{}: Lifetime.sig_const(last, True{})
    case AInTable{id}: nth_sig(last, obs_atom_tbl(n, nu, last, ctx), id)
    case AIsLiveThis{}:
      live_sig_of(n, nu, last, obs_trace(n, nu, last, ctx), Environment.list_env_this(nu, env))
    case AIsLiveLocal{idx}:
      local_live_sig_go(nu, 1n+last, Environment.lookup_list_env(nu, env, idx),
        Trace.trace_live(n, nu, last, obs_trace(n, nu, last, ctx)))
    case AStartsThis{}:
      starts_sig_of(n, nu, last, obs_trace(n, nu, last, ctx), Environment.list_env_this(nu, env))
    case AEndsThis{}:
      ends_sig_of(n, nu, last, obs_trace(n, nu, last, ctx), Environment.list_env_this(nu, env))
    case AParentPresent{}:
      Environment.parent_present_sig(n, nu, last, obs_trace(n, nu, last, ctx),
        Environment.list_env_this(nu, env))
    case ALocalHasObj{idx, obj}:
      Lifetime.sig_const(last, mask_has_nat(nu, Environment.lookup_list_env(nu, env, idx), obj))
    case AInhabited{d}:
      dom_inhabited_sig(nu, 1n+last, eval_dom_sig(n, nu, last, ctx, env, d))
    case ADomEq{da, db}:
      dom_eq_sig(nu, 1n+last,
        eval_dom_sig(n, nu, last, ctx, env, da),
        eval_dom_sig(n, nu, last, ctx, env, db))
    case ADomSubset{da, db}:
      dom_subset_sig(nu, 1n+last,
        eval_dom_sig(n, nu, last, ctx, env, da),
        eval_dom_sig(n, nu, last, ctx, env, db))

# ---------------------------------------------------------------------------
# Batch signal vector combinators (shared across Source, Norm, and Core eval)
# ---------------------------------------------------------------------------

def map_atom_sig(+n: Nat, +nu: Nat, +last: Nat, +ctx: ObsCtx<n, nu, last>,
    +m: Nat, +envs: FinLib.Vec(Environment.ListEnv<nu>, m), +a: AtomRef) ->
    FinLib.Vec(Lifetime.Sig(last), m):
  match m:
    case 0n: FinLib.VNil{}
    case 1n+mp:
      match envs:
        case FinLib.Cell{e, tl}:
          FinLib.Cell{eval_atom_sig(n, nu, last, ctx, e, a),
            map_atom_sig(n, nu, last, ctx, mp, tl, a)}

def map_sig_not(+last: Nat, +m: Nat, +xs: FinLib.Vec(Lifetime.Sig(last), m)) ->
    FinLib.Vec(Lifetime.Sig(last), m):
  match m:
    case 0n: FinLib.VNil{}
    case 1n+mp:
      match xs:
        case FinLib.Cell{hx, tx}:
          FinLib.Cell{Lifetime.sig_not(last, hx), map_sig_not(last, mp, tx)}

def zip_sig_and(+last: Nat, +m: Nat,
    +xs: FinLib.Vec(Lifetime.Sig(last), m),
    +ys: FinLib.Vec(Lifetime.Sig(last), m)) -> FinLib.Vec(Lifetime.Sig(last), m):
  match m:
    case 0n: FinLib.VNil{}
    case 1n+mp:
      match xs ys:
        case FinLib.Cell{hx, tx} FinLib.Cell{hy, ty}:
          FinLib.Cell{Lifetime.sig_and(last, hx, hy), zip_sig_and(last, mp, tx, ty)}

def zip_sig_or(+last: Nat, +m: Nat,
    +xs: FinLib.Vec(Lifetime.Sig(last), m),
    +ys: FinLib.Vec(Lifetime.Sig(last), m)) -> FinLib.Vec(Lifetime.Sig(last), m):
  match m:
    case 0n: FinLib.VNil{}
    case 1n+mp:
      match xs ys:
        case FinLib.Cell{hx, tx} FinLib.Cell{hy, ty}:
          FinLib.Cell{Lifetime.sig_or(last, hx, hy), zip_sig_or(last, mp, tx, ty)}

def map_next_sig(+last: Nat, +loop: FinLib.At(1n+last), +m: Nat,
    +xs: FinLib.Vec(Lifetime.Sig(last), m)) -> FinLib.Vec(Lifetime.Sig(last), m):
  match m:
    case 0n: FinLib.VNil{}
    case 1n+mp:
      match xs:
        case FinLib.Cell{hx, tx}:
          FinLib.Cell{Lifetime.next_sig(last, loop, hx), map_next_sig(last, loop, mp, tx)}

def zip_until_sig(+last: Nat, +loop: FinLib.At(1n+last), +m: Nat,
    +xs: FinLib.Vec(Lifetime.Sig(last), m),
    +ys: FinLib.Vec(Lifetime.Sig(last), m)) -> FinLib.Vec(Lifetime.Sig(last), m):
  match m:
    case 0n: FinLib.VNil{}
    case 1n+mp:
      match xs ys:
        case FinLib.Cell{hx, tx} FinLib.Cell{hy, ty}:
          FinLib.Cell{Lifetime.until_sig(last, loop, hx, hy),
            zip_until_sig(last, loop, mp, tx, ty)}

def zip_weak_until_sig(+last: Nat, +loop: FinLib.At(1n+last), +m: Nat,
    +xs: FinLib.Vec(Lifetime.Sig(last), m),
    +ys: FinLib.Vec(Lifetime.Sig(last), m)) -> FinLib.Vec(Lifetime.Sig(last), m):
  match m:
    case 0n: FinLib.VNil{}
    case 1n+mp:
      match xs ys:
        case FinLib.Cell{hx, tx} FinLib.Cell{hy, ty}:
          FinLib.Cell{Lifetime.weak_until_sig(last, loop, hx, hy),
            zip_weak_until_sig(last, loop, mp, tx, ty)}

def map_previous_sig(+last: Nat, +loop: FinLib.At(1n+last), +m: Nat,
    +xs: FinLib.Vec(Lifetime.Sig(last), m)) -> FinLib.Vec(Lifetime.Sig(last), m):
  match m:
    case 0n: FinLib.VNil{}
    case 1n+mp:
      match xs:
        case FinLib.Cell{hx, tx}:
          FinLib.Cell{previous_sig(last, loop, hx), map_previous_sig(last, loop, mp, tx)}

def zip_since_sig(+last: Nat, +loop: FinLib.At(1n+last), +m: Nat,
    +xs: FinLib.Vec(Lifetime.Sig(last), m),
    +ys: FinLib.Vec(Lifetime.Sig(last), m)) -> FinLib.Vec(Lifetime.Sig(last), m):
  match m:
    case 0n: FinLib.VNil{}
    case 1n+mp:
      match xs ys:
        case FinLib.Cell{hx, tx} FinLib.Cell{hy, ty}:
          FinLib.Cell{since_sig(last, loop, hx, hy), zip_since_sig(last, loop, mp, tx, ty)}

def map_life_next_sig(+n: Nat, +nu: Nat, +last: Nat,
    +tr: Trace.LassoTrace<n, nu, last>, +m: Nat,
    +envs: FinLib.Vec(Environment.ListEnv<nu>, m),
    +xs: FinLib.Vec(Lifetime.Sig(last), m)) -> FinLib.Vec(Lifetime.Sig(last), m):
  match m:
    case 0n: FinLib.VNil{}
    case 1n+mp:
      match envs xs:
        case FinLib.Cell{e, te} FinLib.Cell{hx, tx}:
          FinLib.Cell{
            Lifetime.life_next_sig(last, Trace.trace_loop(n, nu, last, tr),
              Environment.parent_present_sig(n, nu, last, tr, Environment.list_env_this(nu, e)),
              hx),
            map_life_next_sig(n, nu, last, tr, mp, te, tx)}

def map_life_eventually_sig(+n: Nat, +nu: Nat, +last: Nat,
    +tr: Trace.LassoTrace<n, nu, last>, +m: Nat,
    +envs: FinLib.Vec(Environment.ListEnv<nu>, m),
    +xs: FinLib.Vec(Lifetime.Sig(last), m)) -> FinLib.Vec(Lifetime.Sig(last), m):
  match m:
    case 0n: FinLib.VNil{}
    case 1n+mp:
      match envs xs:
        case FinLib.Cell{e, te} FinLib.Cell{hx, tx}:
          FinLib.Cell{
            Lifetime.life_eventually_sig(last, Trace.trace_loop(n, nu, last, tr),
              Environment.parent_present_sig(n, nu, last, tr, Environment.list_env_this(nu, e)),
              hx),
            map_life_eventually_sig(n, nu, last, tr, mp, te, tx)}

def map_life_always_sig(+n: Nat, +nu: Nat, +last: Nat,
    +tr: Trace.LassoTrace<n, nu, last>, +m: Nat,
    +envs: FinLib.Vec(Environment.ListEnv<nu>, m),
    +xs: FinLib.Vec(Lifetime.Sig(last), m)) -> FinLib.Vec(Lifetime.Sig(last), m):
  match m:
    case 0n: FinLib.VNil{}
    case 1n+mp:
      match envs xs:
        case FinLib.Cell{e, te} FinLib.Cell{hx, tx}:
          FinLib.Cell{
            Lifetime.life_always_sig(last, Trace.trace_loop(n, nu, last, tr),
              Environment.parent_present_sig(n, nu, last, tr, Environment.list_env_this(nu, e)),
              hx),
            map_life_always_sig(n, nu, last, tr, mp, te, tx)}

def zip_life_until_sig(+n: Nat, +nu: Nat, +last: Nat,
    +tr: Trace.LassoTrace<n, nu, last>, +m: Nat,
    +envs: FinLib.Vec(Environment.ListEnv<nu>, m),
    +xs: FinLib.Vec(Lifetime.Sig(last), m),
    +ys: FinLib.Vec(Lifetime.Sig(last), m)) -> FinLib.Vec(Lifetime.Sig(last), m):
  match m:
    case 0n: FinLib.VNil{}
    case 1n+mp:
      match envs xs ys:
        case FinLib.Cell{e, te} FinLib.Cell{hx, tx} FinLib.Cell{hy, ty}:
          FinLib.Cell{
            Lifetime.life_until_sig(last, Trace.trace_loop(n, nu, last, tr),
              Environment.parent_present_sig(n, nu, last, tr, Environment.list_env_this(nu, e)),
              hx, hy),
            zip_life_until_sig(n, nu, last, tr, mp, te, tx, ty)}

def zip_life_weak_until_sig(+n: Nat, +nu: Nat, +last: Nat,
    +tr: Trace.LassoTrace<n, nu, last>, +m: Nat,
    +envs: FinLib.Vec(Environment.ListEnv<nu>, m),
    +xs: FinLib.Vec(Lifetime.Sig(last), m),
    +ys: FinLib.Vec(Lifetime.Sig(last), m)) -> FinLib.Vec(Lifetime.Sig(last), m):
  match m:
    case 0n: FinLib.VNil{}
    case 1n+mp:
      match envs xs ys:
        case FinLib.Cell{e, te} FinLib.Cell{hx, tx} FinLib.Cell{hy, ty}:
          FinLib.Cell{
            Lifetime.life_weak_until_sig(last, Trace.trace_loop(n, nu, last, tr),
              Environment.parent_present_sig(n, nu, last, tr, Environment.list_env_this(nu, e)),
              hx, hy),
            zip_life_weak_until_sig(n, nu, last, tr, mp, te, tx, ty)}

def map_life_previous_sig(+n: Nat, +nu: Nat, +last: Nat,
    +tr: Trace.LassoTrace<n, nu, last>, +m: Nat,
    +envs: FinLib.Vec(Environment.ListEnv<nu>, m),
    +xs: FinLib.Vec(Lifetime.Sig(last), m)) -> FinLib.Vec(Lifetime.Sig(last), m):
  match m:
    case 0n: FinLib.VNil{}
    case 1n+mp:
      match envs xs:
        case FinLib.Cell{e, te} FinLib.Cell{hx, tx}:
          FinLib.Cell{
            life_previous_sig(last, Trace.trace_loop(n, nu, last, tr),
              Environment.parent_present_sig(n, nu, last, tr, Environment.list_env_this(nu, e)),
              hx),
            map_life_previous_sig(n, nu, last, tr, mp, te, tx)}

def map_life_weak_previous_sig(+n: Nat, +nu: Nat, +last: Nat,
    +tr: Trace.LassoTrace<n, nu, last>, +m: Nat,
    +envs: FinLib.Vec(Environment.ListEnv<nu>, m),
    +xs: FinLib.Vec(Lifetime.Sig(last), m)) -> FinLib.Vec(Lifetime.Sig(last), m):
  match m:
    case 0n: FinLib.VNil{}
    case 1n+mp:
      match envs xs:
        case FinLib.Cell{e, te} FinLib.Cell{hx, tx}:
          FinLib.Cell{
            life_weak_previous_sig(last, Trace.trace_loop(n, nu, last, tr),
              Environment.parent_present_sig(n, nu, last, tr, Environment.list_env_this(nu, e)),
              hx),
            map_life_weak_previous_sig(n, nu, last, tr, mp, te, tx)}

def map_life_once_sig(+n: Nat, +nu: Nat, +last: Nat,
    +tr: Trace.LassoTrace<n, nu, last>, +m: Nat,
    +envs: FinLib.Vec(Environment.ListEnv<nu>, m),
    +xs: FinLib.Vec(Lifetime.Sig(last), m)) -> FinLib.Vec(Lifetime.Sig(last), m):
  match m:
    case 0n: FinLib.VNil{}
    case 1n+mp:
      match envs xs:
        case FinLib.Cell{e, te} FinLib.Cell{hx, tx}:
          FinLib.Cell{
            life_once_sig(last, Trace.trace_loop(n, nu, last, tr),
              Environment.parent_present_sig(n, nu, last, tr, Environment.list_env_this(nu, e)),
              hx),
            map_life_once_sig(n, nu, last, tr, mp, te, tx)}

def map_life_historically_sig(+n: Nat, +nu: Nat, +last: Nat,
    +tr: Trace.LassoTrace<n, nu, last>, +m: Nat,
    +envs: FinLib.Vec(Environment.ListEnv<nu>, m),
    +xs: FinLib.Vec(Lifetime.Sig(last), m)) -> FinLib.Vec(Lifetime.Sig(last), m):
  match m:
    case 0n: FinLib.VNil{}
    case 1n+mp:
      match envs xs:
        case FinLib.Cell{e, te} FinLib.Cell{hx, tx}:
          FinLib.Cell{
            life_historically_sig(last, Trace.trace_loop(n, nu, last, tr),
              Environment.parent_present_sig(n, nu, last, tr, Environment.list_env_this(nu, e)),
              hx),
            map_life_historically_sig(n, nu, last, tr, mp, te, tx)}

def zip_life_since_sig(+n: Nat, +nu: Nat, +last: Nat,
    +tr: Trace.LassoTrace<n, nu, last>, +m: Nat,
    +envs: FinLib.Vec(Environment.ListEnv<nu>, m),
    +xs: FinLib.Vec(Lifetime.Sig(last), m),
    +ys: FinLib.Vec(Lifetime.Sig(last), m)) -> FinLib.Vec(Lifetime.Sig(last), m):
  match m:
    case 0n: FinLib.VNil{}
    case 1n+mp:
      match envs xs ys:
        case FinLib.Cell{e, te} FinLib.Cell{hx, tx} FinLib.Cell{hy, ty}:
          FinLib.Cell{
            life_since_sig(last, Trace.trace_loop(n, nu, last, tr),
              Environment.parent_present_sig(n, nu, last, tr, Environment.list_env_this(nu, e)),
              hx, hy),
            zip_life_since_sig(n, nu, last, tr, mp, te, tx, ty)}

def zip_life_triggered_sig(+n: Nat, +nu: Nat, +last: Nat,
    +tr: Trace.LassoTrace<n, nu, last>, +m: Nat,
    +envs: FinLib.Vec(Environment.ListEnv<nu>, m),
    +xs: FinLib.Vec(Lifetime.Sig(last), m),
    +ys: FinLib.Vec(Lifetime.Sig(last), m)) -> FinLib.Vec(Lifetime.Sig(last), m):
  match m:
    case 0n: FinLib.VNil{}
    case 1n+mp:
      match envs xs ys:
        case FinLib.Cell{e, te} FinLib.Cell{hx, tx} FinLib.Cell{hy, ty}:
          FinLib.Cell{
            life_triggered_sig(last, Trace.trace_loop(n, nu, last, tr),
              Environment.parent_present_sig(n, nu, last, tr, Environment.list_env_this(nu, e)),
              hx, hy),
            zip_life_triggered_sig(n, nu, last, tr, mp, te, tx, ty)}

def map_initially_sig(+n: Nat, +nu: Nat, +last: Nat,
    +tr: Trace.LassoTrace<n, nu, last>, +m: Nat,
    +envs: FinLib.Vec(Environment.ListEnv<nu>, m),
    +xs: FinLib.Vec(Lifetime.Sig(last), m)) -> FinLib.Vec(Lifetime.Sig(last), m):
  match m:
    case 0n: FinLib.VNil{}
    case 1n+mp:
      match envs xs:
        case FinLib.Cell{e, te} FinLib.Cell{hx, tx}:
          FinLib.Cell{
            Lifetime.sig_imp(last,
              starts_sig_of(n, nu, last, tr, Environment.list_env_this(nu, e)), hx),
            map_initially_sig(n, nu, last, tr, mp, te, tx)}

def map_finally_sig(+n: Nat, +nu: Nat, +last: Nat,
    +tr: Trace.LassoTrace<n, nu, last>, +m: Nat,
    +envs: FinLib.Vec(Environment.ListEnv<nu>, m),
    +xs: FinLib.Vec(Lifetime.Sig(last), m)) -> FinLib.Vec(Lifetime.Sig(last), m):
  match m:
    case 0n: FinLib.VNil{}
    case 1n+mp:
      match envs xs:
        case FinLib.Cell{e, te} FinLib.Cell{hx, tx}:
          FinLib.Cell{
            Lifetime.sig_imp(last,
              ends_sig_of(n, nu, last, tr, Environment.list_env_this(nu, e)), hx),
            map_finally_sig(n, nu, last, tr, mp, te, tx)}

# ---------------------------------------------------------------------------
# Binder flattening / unflattening for FLetSet and FQuant (100% Data-first)
# ---------------------------------------------------------------------------

def let_envs_one(+nu: Nat, +e: Environment.ListEnv<nu>, +k: Nat,
    +dms: FinLib.Vec(FinLib.Vec(Bool, nu), k)) -> FinLib.Vec(Environment.ListEnv<nu>, k):
  match k:
    case 0n: FinLib.VNil{}
    case 1n+kp:
      match dms:
        case FinLib.Cell{dm, tl}:
          FinLib.Cell{Environment.push_list_env(nu, e, dm), let_envs_one(nu, e, kp, tl)}

def flat_let_envs(+n: Nat, +nu: Nat, +last: Nat,
    +ctx: ObsCtx<n, nu, last>, +dom: DomRef, +m: Nat,
    +envs: FinLib.Vec(Environment.ListEnv<nu>, m)) ->
    FinLib.Vec(Environment.ListEnv<nu>, Nat.mul(m, 1n+last)):
  match m:
    case 0n: FinLib.VNil{}
    case 1n+mp:
      match envs:
        case FinLib.Cell{e, tl}:
          vec_append(Environment.ListEnv<nu>, 1n+last, Nat.mul(mp, 1n+last),
            let_envs_one(nu, e, 1n+last, eval_dom_sig(n, nu, last, ctx, e, dom)),
            flat_let_envs(n, nu, last, ctx, dom, mp, tl))

def diag_sig_go(+last: Nat, +k: Nat,
    +sigs: FinLib.Vec(Lifetime.Sig(last), k),
    +idxs: FinLib.Vec(FinLib.At(1n+last), k)) -> FinLib.Vec(Bool, k):
  match k:
    case 0n: FinLib.VNil{}
    case 1n+kp:
      match sigs idxs:
        case FinLib.Cell{sg, t_sg} FinLib.Cell{ix, t_ix}:
          FinLib.Cell{FinLib.get(Bool, 1n+last, sg, ix), diag_sig_go(last, kp, t_sg, t_ix)}

def diag_sig(+last: Nat, +sigs: FinLib.Vec(Lifetime.Sig(last), 1n+last)) -> Lifetime.Sig(last):
  diag_sig_go(last, 1n+last, sigs, FinLib.indices(1n+last))

def unflat_let_sigs(+last: Nat, +m: Nat,
    +sigs: FinLib.Vec(Lifetime.Sig(last), Nat.mul(m, 1n+last))) ->
    FinLib.Vec(Lifetime.Sig(last), m):
  match m:
    case 0n: FinLib.VNil{}
    case 1n+mp:
      FinLib.Cell{
        diag_sig(last, vec_take(Lifetime.Sig(last), 1n+last, Nat.mul(mp, 1n+last), sigs)),
        unflat_let_sigs(last, mp,
          vec_drop(Lifetime.Sig(last), 1n+last, Nat.mul(mp, 1n+last), sigs))}

def quant_envs_one(+nu: Nat, +e: Environment.ListEnv<nu>, +k: Nat,
    +us: FinLib.Vec(FinLib.At(nu), k)) -> FinLib.Vec(Environment.ListEnv<nu>, k):
  match k:
    case 0n: FinLib.VNil{}
    case 1n+kp:
      match us:
        case FinLib.Cell{u, tl}:
          FinLib.Cell{Environment.push_list_singleton(nu, e, u), quant_envs_one(nu, e, kp, tl)}

def flat_quant_envs(+nu: Nat, +m: Nat,
    +envs: FinLib.Vec(Environment.ListEnv<nu>, m)) ->
    FinLib.Vec(Environment.ListEnv<nu>, Nat.mul(m, nu)):
  match m:
    case 0n: FinLib.VNil{}
    case 1n+mp:
      match envs:
        case FinLib.Cell{e, tl}:
          vec_append(Environment.ListEnv<nu>, nu, Nat.mul(mp, nu),
            quant_envs_one(nu, e, nu, FinLib.indices(nu)),
            flat_quant_envs(nu, mp, tl))

def col_at_slot(+last: Nat, +k: Nat,
    +sigs: FinLib.Vec(Lifetime.Sig(last), k), +s: FinLib.At(1n+last)) -> FinLib.Vec(Bool, k):
  match k:
    case 0n: FinLib.VNil{}
    case 1n+kp:
      match sigs:
        case FinLib.Cell{sg, tl}:
          FinLib.Cell{FinLib.get(Bool, 1n+last, sg, s), col_at_slot(last, kp, tl, s)}

# [impl->req~behavioral-signed-normalization~1]
def quant_eval_mask(+nu: Nat, +q: QuantKind,
    +dm: FinLib.Vec(Bool, nu), +bm: FinLib.Vec(Bool, nu)) -> Bool:
  match q:
    case QAll{}: FinLib.vec_all_true(nu, Lifetime.vec_imp(nu, dm, bm))
    case QSome{}: FinLib.vec_any_true(nu, Lifetime.vec_and(nu, dm, bm))
    case QNo{}: Bool.not(FinLib.vec_any_true(nu, Lifetime.vec_and(nu, dm, bm)))
    case QOne{}: NatLib.nat_eq(FinLib.count_true(nu, Lifetime.vec_and(nu, dm, bm)), 1n)
    case QLone{}: NatLib.is_le(FinLib.count_true(nu, Lifetime.vec_and(nu, dm, bm)), 1n)

def reduce_quant_go(+nu: Nat, +last: Nat, +q: QuantKind,
    +body_sigs: FinLib.Vec(Lifetime.Sig(last), nu), +k: Nat,
    +dms: FinLib.Vec(FinLib.Vec(Bool, nu), k),
    +idxs: FinLib.Vec(FinLib.At(1n+last), k)) -> FinLib.Vec(Bool, k):
  match k:
    case 0n: FinLib.VNil{}
    case 1n+kp:
      match dms idxs:
        case FinLib.Cell{dm, t_dm} FinLib.Cell{ix, t_ix}:
          FinLib.Cell{
            quant_eval_mask(nu, q, dm, col_at_slot(last, nu, body_sigs, ix)),
            reduce_quant_go(nu, last, q, body_sigs, kp, t_dm, t_ix)}

def unflat_quant_sigs(+n: Nat, +nu: Nat, +last: Nat,
    +ctx: ObsCtx<n, nu, last>, +q: QuantKind, +dom: DomRef, +m: Nat,
    +envs: FinLib.Vec(Environment.ListEnv<nu>, m),
    +sigs: FinLib.Vec(Lifetime.Sig(last), Nat.mul(m, nu))) ->
    FinLib.Vec(Lifetime.Sig(last), m):
  match m:
    case 0n: FinLib.VNil{}
    case 1n+mp:
      match envs:
        case FinLib.Cell{e, tl}:
          FinLib.Cell{
            reduce_quant_go(nu, last, q,
              vec_take(Lifetime.Sig(last), nu, Nat.mul(mp, nu), sigs),
              1n+last, eval_dom_sig(n, nu, last, ctx, e, dom), FinLib.indices(1n+last)),
            unflat_quant_sigs(n, nu, last, ctx, q, dom, mp, tl,
              vec_drop(Lifetime.Sig(last), nu, Nat.mul(mp, nu), sigs))}

# ---------------------------------------------------------------------------
# 1. Classical raw evaluator (used inside one/lone counting barriers)
# ---------------------------------------------------------------------------

# [impl->req~behavioral-formula-denotation~1]
# [impl->req~behavioral-past-formulas~1]
def raw_eval_sig_vec(+n: Nat, +nu: Nat, +last: Nat, +ctx: ObsCtx<n, nu, last>,
    +f: SourceFormula, +m: Nat, +envs: FinLib.Vec(Environment.ListEnv<nu>, m)) ->
    FinLib.Vec(Lifetime.Sig(last), m):
  match f:
    case FAtom{a}: map_atom_sig(n, nu, last, ctx, m, envs, a)
    case FTruth{}: vec_repeat(Lifetime.Sig(last), m, Lifetime.sig_const(last, True{}))
    case FNot{p}: map_sig_not(last, m, raw_eval_sig_vec(n, nu, last, ctx, p, m, envs))
    case FAnd{p, q}:
      zip_sig_and(last, m,
        raw_eval_sig_vec(n, nu, last, ctx, p, m, envs),
        raw_eval_sig_vec(n, nu, last, ctx, q, m, envs))
    case FOr{p, q}:
      zip_sig_or(last, m,
        raw_eval_sig_vec(n, nu, last, ctx, p, m, envs),
        raw_eval_sig_vec(n, nu, last, ctx, q, m, envs))
    case FImplies{p, q}:
      zip_sig_or(last, m,
        map_sig_not(last, m, raw_eval_sig_vec(n, nu, last, ctx, p, m, envs)),
        raw_eval_sig_vec(n, nu, last, ctx, q, m, envs))
    case FIff{p, q}:
      +sp: FinLib.Vec(Lifetime.Sig(last), m) = raw_eval_sig_vec(n, nu, last, ctx, p, m, envs)
      +sq: FinLib.Vec(Lifetime.Sig(last), m) = raw_eval_sig_vec(n, nu, last, ctx, q, m, envs)
      zip_sig_and(last, m,
        zip_sig_or(last, m, map_sig_not(last, m, sp), sq),
        zip_sig_or(last, m, map_sig_not(last, m, sq), sp))
    case FXor{p, q}:
      +sp: FinLib.Vec(Lifetime.Sig(last), m) = raw_eval_sig_vec(n, nu, last, ctx, p, m, envs)
      +sq: FinLib.Vec(Lifetime.Sig(last), m) = raw_eval_sig_vec(n, nu, last, ctx, q, m, envs)
      map_sig_not(last, m,
        zip_sig_and(last, m,
          zip_sig_or(last, m, map_sig_not(last, m, sp), sq),
          zip_sig_or(last, m, map_sig_not(last, m, sq), sp)))
    case FIte{c, p, q}:
      +sc: FinLib.Vec(Lifetime.Sig(last), m) = raw_eval_sig_vec(n, nu, last, ctx, c, m, envs)
      zip_sig_and(last, m,
        zip_sig_or(last, m, map_sig_not(last, m, sc),
          raw_eval_sig_vec(n, nu, last, ctx, p, m, envs)),
        zip_sig_or(last, m, sc,
          raw_eval_sig_vec(n, nu, last, ctx, q, m, envs)))
    case FNext{p}:
      map_life_next_sig(n, nu, last, obs_trace(n, nu, last, ctx), m, envs,
        raw_eval_sig_vec(n, nu, last, ctx, p, m, envs))
    case FEventually{p}:
      map_life_eventually_sig(n, nu, last, obs_trace(n, nu, last, ctx), m, envs,
        raw_eval_sig_vec(n, nu, last, ctx, p, m, envs))
    case FAlways{p}:
      map_life_always_sig(n, nu, last, obs_trace(n, nu, last, ctx), m, envs,
        raw_eval_sig_vec(n, nu, last, ctx, p, m, envs))
    case FUntil{p, q}:
      zip_life_until_sig(n, nu, last, obs_trace(n, nu, last, ctx), m, envs,
        raw_eval_sig_vec(n, nu, last, ctx, p, m, envs),
        raw_eval_sig_vec(n, nu, last, ctx, q, m, envs))
    case FWeakUntil{p, q}:
      zip_life_weak_until_sig(n, nu, last, obs_trace(n, nu, last, ctx), m, envs,
        raw_eval_sig_vec(n, nu, last, ctx, p, m, envs),
        raw_eval_sig_vec(n, nu, last, ctx, q, m, envs))
    case FPrevious{p}:
      map_life_previous_sig(n, nu, last, obs_trace(n, nu, last, ctx), m, envs,
        raw_eval_sig_vec(n, nu, last, ctx, p, m, envs))
    case FWeakPrevious{p}:
      map_life_weak_previous_sig(n, nu, last, obs_trace(n, nu, last, ctx), m, envs,
        raw_eval_sig_vec(n, nu, last, ctx, p, m, envs))
    case FOnce{p}:
      map_life_once_sig(n, nu, last, obs_trace(n, nu, last, ctx), m, envs,
        raw_eval_sig_vec(n, nu, last, ctx, p, m, envs))
    case FHistorically{p}:
      map_life_historically_sig(n, nu, last, obs_trace(n, nu, last, ctx), m, envs,
        raw_eval_sig_vec(n, nu, last, ctx, p, m, envs))
    case FSince{p, q}:
      zip_life_since_sig(n, nu, last, obs_trace(n, nu, last, ctx), m, envs,
        raw_eval_sig_vec(n, nu, last, ctx, p, m, envs),
        raw_eval_sig_vec(n, nu, last, ctx, q, m, envs))
    case FTriggered{p, q}:
      zip_life_triggered_sig(n, nu, last, obs_trace(n, nu, last, ctx), m, envs,
        raw_eval_sig_vec(n, nu, last, ctx, p, m, envs),
        raw_eval_sig_vec(n, nu, last, ctx, q, m, envs))
    case FInitially{p}:
      map_initially_sig(n, nu, last, obs_trace(n, nu, last, ctx), m, envs,
        raw_eval_sig_vec(n, nu, last, ctx, p, m, envs))
    case FFinally{p}:
      map_finally_sig(n, nu, last, obs_trace(n, nu, last, ctx), m, envs,
        raw_eval_sig_vec(n, nu, last, ctx, p, m, envs))
    case FQuant{q, dom, body}:
      unflat_quant_sigs(n, nu, last, ctx, q, dom, m, envs,
        raw_eval_sig_vec(n, nu, last, ctx, body, Nat.mul(m, nu), flat_quant_envs(nu, m, envs)))
    case FLetSet{dom, body}:
      unflat_let_sigs(last, m,
        raw_eval_sig_vec(n, nu, last, ctx, body, Nat.mul(m, 1n+last),
          flat_let_envs(n, nu, last, ctx, dom, m, envs)))

def raw_eval_sig(+n: Nat, +nu: Nat, +last: Nat, +ctx: ObsCtx<n, nu, last>,
    +env: Environment.ListEnv<nu>, +f: SourceFormula) -> Lifetime.Sig(last):
  vec1_head(Lifetime.Sig(last),
    raw_eval_sig_vec(n, nu, last, ctx, f, 1n, FinLib.Cell{env, FinLib.VNil{}}))

# ---------------------------------------------------------------------------
# 2. Independent signed source evaluator (matches Clafer/Behavioral/Denotation.lean)
# ---------------------------------------------------------------------------

def apply_sign_vec(+last: Nat, +sign: Bool, +m: Nat,
    +xs: FinLib.Vec(Lifetime.Sig(last), m)) -> FinLib.Vec(Lifetime.Sig(last), m):
  match sign:
    case True{}: xs
    case False{}: map_sig_not(last, m, xs)

# [impl->req~behavioral-signed-normalization~1]
# [impl->req~behavioral-formula-denotation~1]
# [impl->req~behavioral-past-formulas~1]
def eval_sig_vec(+n: Nat, +nu: Nat, +last: Nat, +ctx: ObsCtx<n, nu, last>,
    +f: SourceFormula, +sign: Bool, +m: Nat,
    +envs: FinLib.Vec(Environment.ListEnv<nu>, m)) -> FinLib.Vec(Lifetime.Sig(last), m):
  match f:
    case FAtom{a}:
      apply_sign_vec(last, sign, m, map_atom_sig(n, nu, last, ctx, m, envs, a))
    case FTruth{}:
      vec_repeat(Lifetime.Sig(last), m, Lifetime.sig_const(last, sign))
    case FNot{p}:
      eval_sig_vec(n, nu, last, ctx, p, Bool.not(sign), m, envs)
    case FAnd{p, q}:
      match sign:
        case True{}:
          zip_sig_and(last, m,
            eval_sig_vec(n, nu, last, ctx, p, True{}, m, envs),
            eval_sig_vec(n, nu, last, ctx, q, True{}, m, envs))
        case False{}:
          zip_sig_or(last, m,
            eval_sig_vec(n, nu, last, ctx, p, False{}, m, envs),
            eval_sig_vec(n, nu, last, ctx, q, False{}, m, envs))
    case FOr{p, q}:
      match sign:
        case True{}:
          zip_sig_or(last, m,
            eval_sig_vec(n, nu, last, ctx, p, True{}, m, envs),
            eval_sig_vec(n, nu, last, ctx, q, True{}, m, envs))
        case False{}:
          zip_sig_and(last, m,
            eval_sig_vec(n, nu, last, ctx, p, False{}, m, envs),
            eval_sig_vec(n, nu, last, ctx, q, False{}, m, envs))
    case FImplies{p, q}:
      match sign:
        case True{}:
          zip_sig_or(last, m,
            eval_sig_vec(n, nu, last, ctx, p, False{}, m, envs),
            eval_sig_vec(n, nu, last, ctx, q, True{}, m, envs))
        case False{}:
          zip_sig_and(last, m,
            eval_sig_vec(n, nu, last, ctx, p, True{}, m, envs),
            eval_sig_vec(n, nu, last, ctx, q, False{}, m, envs))
    case FIff{p, q}:
      match sign:
        case True{}:
          zip_sig_and(last, m,
            zip_sig_or(last, m,
              eval_sig_vec(n, nu, last, ctx, p, False{}, m, envs),
              eval_sig_vec(n, nu, last, ctx, q, True{}, m, envs)),
            zip_sig_or(last, m,
              eval_sig_vec(n, nu, last, ctx, q, False{}, m, envs),
              eval_sig_vec(n, nu, last, ctx, p, True{}, m, envs)))
        case False{}:
          zip_sig_or(last, m,
            zip_sig_and(last, m,
              eval_sig_vec(n, nu, last, ctx, p, True{}, m, envs),
              eval_sig_vec(n, nu, last, ctx, q, False{}, m, envs)),
            zip_sig_and(last, m,
              eval_sig_vec(n, nu, last, ctx, q, True{}, m, envs),
              eval_sig_vec(n, nu, last, ctx, p, False{}, m, envs)))
    case FXor{p, q}:
      match sign:
        case True{}:
          zip_sig_or(last, m,
            zip_sig_and(last, m,
              eval_sig_vec(n, nu, last, ctx, p, True{}, m, envs),
              eval_sig_vec(n, nu, last, ctx, q, False{}, m, envs)),
            zip_sig_and(last, m,
              eval_sig_vec(n, nu, last, ctx, p, False{}, m, envs),
              eval_sig_vec(n, nu, last, ctx, q, True{}, m, envs)))
        case False{}:
          zip_sig_and(last, m,
            zip_sig_or(last, m,
              eval_sig_vec(n, nu, last, ctx, p, False{}, m, envs),
              eval_sig_vec(n, nu, last, ctx, q, True{}, m, envs)),
            zip_sig_or(last, m,
              eval_sig_vec(n, nu, last, ctx, p, True{}, m, envs),
              eval_sig_vec(n, nu, last, ctx, q, False{}, m, envs)))
    case FIte{c, p, q}:
      match sign:
        case True{}:
          zip_sig_and(last, m,
            zip_sig_or(last, m,
              eval_sig_vec(n, nu, last, ctx, c, False{}, m, envs),
              eval_sig_vec(n, nu, last, ctx, p, True{}, m, envs)),
            zip_sig_or(last, m,
              eval_sig_vec(n, nu, last, ctx, c, True{}, m, envs),
              eval_sig_vec(n, nu, last, ctx, q, True{}, m, envs)))
        case False{}:
          zip_sig_or(last, m,
            zip_sig_and(last, m,
              eval_sig_vec(n, nu, last, ctx, c, True{}, m, envs),
              eval_sig_vec(n, nu, last, ctx, p, False{}, m, envs)),
            zip_sig_and(last, m,
              eval_sig_vec(n, nu, last, ctx, c, False{}, m, envs),
              eval_sig_vec(n, nu, last, ctx, q, False{}, m, envs)))
    case FNext{p}:
      map_life_next_sig(n, nu, last, obs_trace(n, nu, last, ctx), m, envs,
        eval_sig_vec(n, nu, last, ctx, p, sign, m, envs))
    case FEventually{p}:
      match sign:
        case True{}:
          map_life_eventually_sig(n, nu, last, obs_trace(n, nu, last, ctx), m, envs,
            eval_sig_vec(n, nu, last, ctx, p, True{}, m, envs))
        case False{}:
          map_life_always_sig(n, nu, last, obs_trace(n, nu, last, ctx), m, envs,
            eval_sig_vec(n, nu, last, ctx, p, False{}, m, envs))
    case FAlways{p}:
      match sign:
        case True{}:
          map_life_always_sig(n, nu, last, obs_trace(n, nu, last, ctx), m, envs,
            eval_sig_vec(n, nu, last, ctx, p, True{}, m, envs))
        case False{}:
          map_life_eventually_sig(n, nu, last, obs_trace(n, nu, last, ctx), m, envs,
            eval_sig_vec(n, nu, last, ctx, p, False{}, m, envs))
    case FUntil{p, q}:
      match sign:
        case True{}:
          zip_life_until_sig(n, nu, last, obs_trace(n, nu, last, ctx), m, envs,
            eval_sig_vec(n, nu, last, ctx, p, True{}, m, envs),
            eval_sig_vec(n, nu, last, ctx, q, True{}, m, envs))
        case False{}:
          +sq: FinLib.Vec(Lifetime.Sig(last), m) =
            eval_sig_vec(n, nu, last, ctx, q, False{}, m, envs)
          zip_life_weak_until_sig(n, nu, last, obs_trace(n, nu, last, ctx), m, envs, sq,
            zip_sig_and(last, m, eval_sig_vec(n, nu, last, ctx, p, False{}, m, envs), sq))
    case FWeakUntil{p, q}:
      match sign:
        case True{}:
          zip_life_weak_until_sig(n, nu, last, obs_trace(n, nu, last, ctx), m, envs,
            eval_sig_vec(n, nu, last, ctx, p, True{}, m, envs),
            eval_sig_vec(n, nu, last, ctx, q, True{}, m, envs))
        case False{}:
          +sq: FinLib.Vec(Lifetime.Sig(last), m) =
            eval_sig_vec(n, nu, last, ctx, q, False{}, m, envs)
          zip_life_until_sig(n, nu, last, obs_trace(n, nu, last, ctx), m, envs, sq,
            zip_sig_and(last, m, eval_sig_vec(n, nu, last, ctx, p, False{}, m, envs), sq))
    case FPrevious{p}:
      match sign:
        case True{}:
          map_life_previous_sig(n, nu, last, obs_trace(n, nu, last, ctx), m, envs,
            eval_sig_vec(n, nu, last, ctx, p, True{}, m, envs))
        case False{}:
          map_life_weak_previous_sig(n, nu, last, obs_trace(n, nu, last, ctx), m, envs,
            eval_sig_vec(n, nu, last, ctx, p, False{}, m, envs))
    case FWeakPrevious{p}:
      match sign:
        case True{}:
          map_life_weak_previous_sig(n, nu, last, obs_trace(n, nu, last, ctx), m, envs,
            eval_sig_vec(n, nu, last, ctx, p, True{}, m, envs))
        case False{}:
          map_life_previous_sig(n, nu, last, obs_trace(n, nu, last, ctx), m, envs,
            eval_sig_vec(n, nu, last, ctx, p, False{}, m, envs))
    case FOnce{p}:
      match sign:
        case True{}:
          map_life_once_sig(n, nu, last, obs_trace(n, nu, last, ctx), m, envs,
            eval_sig_vec(n, nu, last, ctx, p, True{}, m, envs))
        case False{}:
          map_life_historically_sig(n, nu, last, obs_trace(n, nu, last, ctx), m, envs,
            eval_sig_vec(n, nu, last, ctx, p, False{}, m, envs))
    case FHistorically{p}:
      match sign:
        case True{}:
          map_life_historically_sig(n, nu, last, obs_trace(n, nu, last, ctx), m, envs,
            eval_sig_vec(n, nu, last, ctx, p, True{}, m, envs))
        case False{}:
          map_life_once_sig(n, nu, last, obs_trace(n, nu, last, ctx), m, envs,
            eval_sig_vec(n, nu, last, ctx, p, False{}, m, envs))
    case FSince{p, q}:
      match sign:
        case True{}:
          zip_life_since_sig(n, nu, last, obs_trace(n, nu, last, ctx), m, envs,
            eval_sig_vec(n, nu, last, ctx, p, True{}, m, envs),
            eval_sig_vec(n, nu, last, ctx, q, True{}, m, envs))
        case False{}:
          zip_life_triggered_sig(n, nu, last, obs_trace(n, nu, last, ctx), m, envs,
            eval_sig_vec(n, nu, last, ctx, p, False{}, m, envs),
            eval_sig_vec(n, nu, last, ctx, q, False{}, m, envs))
    case FTriggered{p, q}:
      match sign:
        case True{}:
          zip_life_triggered_sig(n, nu, last, obs_trace(n, nu, last, ctx), m, envs,
            eval_sig_vec(n, nu, last, ctx, p, True{}, m, envs),
            eval_sig_vec(n, nu, last, ctx, q, True{}, m, envs))
        case False{}:
          zip_life_since_sig(n, nu, last, obs_trace(n, nu, last, ctx), m, envs,
            eval_sig_vec(n, nu, last, ctx, p, False{}, m, envs),
            eval_sig_vec(n, nu, last, ctx, q, False{}, m, envs))
    case FInitially{p}:
      map_initially_sig(n, nu, last, obs_trace(n, nu, last, ctx), m, envs,
        eval_sig_vec(n, nu, last, ctx, p, sign, m, envs))
    case FFinally{p}:
      map_finally_sig(n, nu, last, obs_trace(n, nu, last, ctx), m, envs,
        eval_sig_vec(n, nu, last, ctx, p, sign, m, envs))
    case FQuant{q, dom, body}:
      match q:
        case QAll{}:
          match sign:
            case True{}:
              unflat_quant_sigs(n, nu, last, ctx, QAll{}, dom, m, envs,
                eval_sig_vec(n, nu, last, ctx, body, True{}, Nat.mul(m, nu),
                  flat_quant_envs(nu, m, envs)))
            case False{}:
              unflat_quant_sigs(n, nu, last, ctx, QSome{}, dom, m, envs,
                eval_sig_vec(n, nu, last, ctx, body, False{}, Nat.mul(m, nu),
                  flat_quant_envs(nu, m, envs)))
        case QSome{}:
          match sign:
            case True{}:
              unflat_quant_sigs(n, nu, last, ctx, QSome{}, dom, m, envs,
                eval_sig_vec(n, nu, last, ctx, body, True{}, Nat.mul(m, nu),
                  flat_quant_envs(nu, m, envs)))
            case False{}:
              unflat_quant_sigs(n, nu, last, ctx, QAll{}, dom, m, envs,
                eval_sig_vec(n, nu, last, ctx, body, False{}, Nat.mul(m, nu),
                  flat_quant_envs(nu, m, envs)))
        case QNo{}:
          match sign:
            case True{}:
              unflat_quant_sigs(n, nu, last, ctx, QAll{}, dom, m, envs,
                eval_sig_vec(n, nu, last, ctx, body, False{}, Nat.mul(m, nu),
                  flat_quant_envs(nu, m, envs)))
            case False{}:
              unflat_quant_sigs(n, nu, last, ctx, QSome{}, dom, m, envs,
                eval_sig_vec(n, nu, last, ctx, body, True{}, Nat.mul(m, nu),
                  flat_quant_envs(nu, m, envs)))
        case QOne{}:
          apply_sign_vec(last, sign, m,
            unflat_quant_sigs(n, nu, last, ctx, QOne{}, dom, m, envs,
              raw_eval_sig_vec(n, nu, last, ctx, body, Nat.mul(m, nu),
                flat_quant_envs(nu, m, envs))))
        case QLone{}:
          apply_sign_vec(last, sign, m,
            unflat_quant_sigs(n, nu, last, ctx, QLone{}, dom, m, envs,
              raw_eval_sig_vec(n, nu, last, ctx, body, Nat.mul(m, nu),
                flat_quant_envs(nu, m, envs))))
    case FLetSet{dom, body}:
      unflat_let_sigs(last, m,
        eval_sig_vec(n, nu, last, ctx, body, sign, Nat.mul(m, 1n+last),
          flat_let_envs(n, nu, last, ctx, dom, m, envs)))

# [impl->req~behavioral-formula-denotation~1]
# [impl->req~behavioral-signed-normalization~1]
def eval_sig(+n: Nat, +nu: Nat, +last: Nat, +ctx: ObsCtx<n, nu, last>,
    +sign: Bool, +env: Environment.ListEnv<nu>, +f: SourceFormula) -> Lifetime.Sig(last):
  vec1_head(Lifetime.Sig(last),
    eval_sig_vec(n, nu, last, ctx, f, sign, 1n, FinLib.Cell{env, FinLib.VNil{}}))

def eval_at(+n: Nat, +nu: Nat, +last: Nat, +ctx: ObsCtx<n, nu, last>,
    +sign: Bool, +env: Environment.ListEnv<nu>, +f: SourceFormula, +t: Nat) -> Bool:
  Lifetime.sig_at(last, Trace.trace_loop(n, nu, last, obs_trace(n, nu, last, ctx)),
    eval_sig(n, nu, last, ctx, sign, env, f), t)

# ---------------------------------------------------------------------------
# 3. Ordinary infinite-time core evaluator (matches Clafer/Behavioral/Lowering.lean)
# ---------------------------------------------------------------------------

# [impl->req~behavioral-signed-normalization~1]
# [impl->req~behavioral-past-formulas~1]
def core_eval_sig_vec(+n: Nat, +nu: Nat, +last: Nat, +ctx: ObsCtx<n, nu, last>,
    +c: CoreFormula, +m: Nat, +envs: FinLib.Vec(Environment.ListEnv<nu>, m)) ->
    FinLib.Vec(Lifetime.Sig(last), m):
  match c:
    case CAtom{a}: map_atom_sig(n, nu, last, ctx, m, envs, a)
    case CTruth{}: vec_repeat(Lifetime.Sig(last), m, Lifetime.sig_const(last, True{}))
    case CNot{p}: map_sig_not(last, m, core_eval_sig_vec(n, nu, last, ctx, p, m, envs))
    case CAnd{p, q}:
      zip_sig_and(last, m,
        core_eval_sig_vec(n, nu, last, ctx, p, m, envs),
        core_eval_sig_vec(n, nu, last, ctx, q, m, envs))
    case COr{p, q}:
      zip_sig_or(last, m,
        core_eval_sig_vec(n, nu, last, ctx, p, m, envs),
        core_eval_sig_vec(n, nu, last, ctx, q, m, envs))
    case CNext{p}:
      map_next_sig(last, Trace.trace_loop(n, nu, last, obs_trace(n, nu, last, ctx)), m,
        core_eval_sig_vec(n, nu, last, ctx, p, m, envs))
    case CUntil{p, q}:
      zip_until_sig(last, Trace.trace_loop(n, nu, last, obs_trace(n, nu, last, ctx)), m,
        core_eval_sig_vec(n, nu, last, ctx, p, m, envs),
        core_eval_sig_vec(n, nu, last, ctx, q, m, envs))
    case CWeakUntil{p, q}:
      zip_weak_until_sig(last, Trace.trace_loop(n, nu, last, obs_trace(n, nu, last, ctx)), m,
        core_eval_sig_vec(n, nu, last, ctx, p, m, envs),
        core_eval_sig_vec(n, nu, last, ctx, q, m, envs))
    case CPrevious{p}:
      map_previous_sig(last, Trace.trace_loop(n, nu, last, obs_trace(n, nu, last, ctx)), m,
        core_eval_sig_vec(n, nu, last, ctx, p, m, envs))
    case CSince{p, q}:
      zip_since_sig(last, Trace.trace_loop(n, nu, last, obs_trace(n, nu, last, ctx)), m,
        core_eval_sig_vec(n, nu, last, ctx, p, m, envs),
        core_eval_sig_vec(n, nu, last, ctx, q, m, envs))
    case CQuant{q, dom, body}:
      unflat_quant_sigs(n, nu, last, ctx, q, dom, m, envs,
        core_eval_sig_vec(n, nu, last, ctx, body, Nat.mul(m, nu), flat_quant_envs(nu, m, envs)))
    case CLetSet{dom, body}:
      unflat_let_sigs(last, m,
        core_eval_sig_vec(n, nu, last, ctx, body, Nat.mul(m, 1n+last),
          flat_let_envs(n, nu, last, ctx, dom, m, envs)))

# [impl->req~behavioral-signed-normalization~1]
def core_eval_sig(+n: Nat, +nu: Nat, +last: Nat, +ctx: ObsCtx<n, nu, last>,
    +env: Environment.ListEnv<nu>, +c: CoreFormula) -> Lifetime.Sig(last):
  vec1_head(Lifetime.Sig(last),
    core_eval_sig_vec(n, nu, last, ctx, c, 1n, FinLib.Cell{env, FinLib.VNil{}}))

def core_eval_at(+n: Nat, +nu: Nat, +last: Nat, +ctx: ObsCtx<n, nu, last>,
    +env: Environment.ListEnv<nu>, +c: CoreFormula, +t: Nat) -> Bool:
  Lifetime.sig_at(last, Trace.trace_loop(n, nu, last, obs_trace(n, nu, last, ctx)),
    core_eval_sig(n, nu, last, ctx, env, c), t)

# ---------------------------------------------------------------------------
# Formula polarity laws (double_negation, persistent_eventually_consistent)
# ---------------------------------------------------------------------------

# [proof->req~behavioral-signed-normalization~1]
def double_negation(+n: Nat, +nu: Nat, +last: Nat,
    +ctx: ObsCtx<n, nu, last>, +sign: Bool,
    +env: Environment.ListEnv<nu>, +f: SourceFormula) ->
    {eval_sig(n, nu, last, ctx, sign, env, FNot{FNot{f}}) ==
     eval_sig(n, nu, last, ctx, sign, env, f) : Lifetime.Sig(last)}:
  match sign:
    case False{}: {==}
    case True{}: {==}

def always_within_const_true(+last: Nat, +loop: FinLib.At(1n+last),
    +fuel: Nat, +t: Nat) ->
    {Lifetime.always_within(last, loop, Lifetime.sig_const(last, True{}), fuel, t) ==
     True{} : Bool}:
  match fuel:
    case 0n: Lifetime.sig_at_const(last, loop, True{}, t)
    case 1n+f:
      Logic.and_join(
        Lifetime.sig_at(last, loop, Lifetime.sig_const(last, True{}), t),
        Lifetime.always_within(last, loop, Lifetime.sig_const(last, True{}), f, 1n+t),
        Lifetime.sig_at_const(last, loop, True{}, t),
        always_within_const_true(last, loop, f, 1n+t))

def bool_and_not_self(+b: Bool) -> {Bool.and(Bool.not(b), b) == False{} : Bool}:
  match b:
    case False{}: {==}
    case True{}: {==}

# [proof->req~behavioral-signed-normalization~1]
# [proof->req~behavioral-formula-denotation~1]
def persistent_eventually_consistent(+n: Nat, +nu: Nat, +last: Nat,
    +ctx: ObsCtx<n, nu, last>, +env: Environment.ListEnv<nu>,
    +a: AtomRef, +t: Nat,
    hp: {Environment.parent_present_sig(n, nu, last, obs_trace(n, nu, last, ctx),
           Environment.list_env_this(nu, env)) ==
         Lifetime.sig_const(last, True{}) : Lifetime.Sig(last)}) ->
    {Bool.and(
       Lifetime.sig_at(last, Trace.trace_loop(n, nu, last, obs_trace(n, nu, last, ctx)),
         eval_sig(n, nu, last, ctx, True{}, env, FEventually{FAtom{a}}), t),
       Lifetime.sig_at(last, Trace.trace_loop(n, nu, last, obs_trace(n, nu, last, ctx)),
         eval_sig(n, nu, last, ctx, True{}, env, FNot{FEventually{FAtom{a}}}), t)) ==
     False{} : Bool}:
  +tr: Trace.LassoTrace<n, nu, last> = obs_trace(n, nu, last, ctx)
  +lp: FinLib.At(1n+last) = Trace.trace_loop(n, nu, last, tr)
  +P: Lifetime.Sig(last) =
    Environment.parent_present_sig(n, nu, last, tr, Environment.list_env_this(nu, env))
  +asig: Lifetime.Sig(last) = eval_atom_sig(n, nu, last, ctx, env, a)
  +halways: {Lifetime.always_at(last, lp, P, t) == True{} : Bool} =
    Equal.trans(Bool,
      Lifetime.always_at(last, lp, P, t),
      Lifetime.always_at(last, lp, Lifetime.sig_const(last, True{}), t),
      True{},
      Equal.cong(Lifetime.Sig(last), Bool, s => Lifetime.always_at(last, lp, s, t),
        P, Lifetime.sig_const(last, True{}), hp),
      always_within_const_true(last, lp, last, t))
  +he_pos: {Lifetime.sig_at(last, lp, Lifetime.life_eventually_sig(last, lp, P, asig), t) ==
            Bool.not(Lifetime.life_always(last, lp, P, Lifetime.sig_not(last, asig), t)) : Bool} =
    Equal.trans(Bool,
      Lifetime.sig_at(last, lp, Lifetime.life_eventually_sig(last, lp, P, asig), t),
      Lifetime.life_eventually(last, lp, P, asig, t),
      Bool.not(Lifetime.life_always(last, lp, P, Lifetime.sig_not(last, asig), t)),
      Lifetime.sig_at_life_eventually_sig(last, lp, P, asig, t),
      Lifetime.persistent_eventually_duality(last, lp, P, asig, t, halways))
  +he_neg: {Lifetime.sig_at(last, lp,
              Lifetime.life_always_sig(last, lp, P, Lifetime.sig_not(last, asig)), t) ==
            Lifetime.life_always(last, lp, P, Lifetime.sig_not(last, asig), t) : Bool} =
    Lifetime.sig_at_life_always_sig(last, lp, P, Lifetime.sig_not(last, asig), t)
  Equal.trans(Bool,
    Bool.and(
      Lifetime.sig_at(last, lp, Lifetime.life_eventually_sig(last, lp, P, asig), t),
      Lifetime.sig_at(last, lp,
        Lifetime.life_always_sig(last, lp, P, Lifetime.sig_not(last, asig)), t)),
    Bool.and(
      Bool.not(Lifetime.life_always(last, lp, P, Lifetime.sig_not(last, asig), t)),
      Lifetime.life_always(last, lp, P, Lifetime.sig_not(last, asig), t)),
    False{},
    Lifetime.bool_and_congr(
      Lifetime.sig_at(last, lp, Lifetime.life_eventually_sig(last, lp, P, asig), t),
      Bool.not(Lifetime.life_always(last, lp, P, Lifetime.sig_not(last, asig), t)),
      Lifetime.sig_at(last, lp,
        Lifetime.life_always_sig(last, lp, P, Lifetime.sig_not(last, asig)), t),
      Lifetime.life_always(last, lp, P, Lifetime.sig_not(last, asig), t),
      he_pos, he_neg),
    bool_and_not_self(Lifetime.life_always(last, lp, P, Lifetime.sig_not(last, asig), t)))
