import Base
import ../../../Common/Logic.bend as Logic
import ../../../Common/Nat.bend as NatLib

# Clafer/Behavioral/CapacityBounds: clean Data-first Bend 2 companion for
# temporal per-parent capacity bounds under T1 trace-wide scopes (#432).
# Covers:
#   1. Static `final`-chain capacity `min(scope, hi)` and trace-level constant-lane
#      `EverLive <= 1` theorem over arbitrary traces (`final_lane_ever_live_le_one`).
#   2. Constructive pigeonhole capacity `S - (M - 1) * l`, general multi-parent
#      list pigeonhole theorem (`pigeonhole_list_sound`), and exact saturation `S = M * 1`.
#   3. Canonical 1-slot-per-parent single-leaf collapse (`0..1` optional and `1..1`
#      mandatory single leaves) with monotone `EverLive` shrinkage, universal
#      single-slot impossibility of two distinct births (`single_slot_blocks_two_waits`),
#      and global-scope elimination boundary (`K <= S`).

# ---------------------------------------------------------------------------
# 1. Arithmetic helpers and static / pigeonhole capacity bounds
# ---------------------------------------------------------------------------

# [impl->req~behavioral-k-induction~1]
def nat_sub(+a: Nat, +b: Nat) -> Nat:
  match a b:
    case 0n _: 0n
    case 1n+ap 0n: 1n+ap
    case 1n+ap 1n+bp: nat_sub(ap, bp)

def nat_min(+a: Nat, +b: Nat) -> Nat:
  match a b:
    case 0n _: 0n
    case 1n+ap 0n: 0n
    case 1n+ap 1n+bp: 1n+nat_min(ap, bp)

def bool_to_nat(b: Bool) -> Nat:
  match b:
    case False{}: 0n
    case True{}: 1n

def bool_add_zero_le_one(+b: Bool) -> NatLib.Le(Nat.add(bool_to_nat(b), 0n), 1n):
  match b:
    case False{}: {==}
    case True{}: {==}

def bool_zero_add_le_one(+b: Bool) -> NatLib.Le(Nat.add(0n, bool_to_nat(b)), 1n):
  match b:
    case False{}: {==}
    case True{}: {==}

def bool_pair_add_le_two(+a: Bool, +b: Bool) ->
    NatLib.Le(Nat.add(Nat.add(bool_to_nat(a), 0n), Nat.add(bool_to_nat(b), 0n)), 2n):
  match a b:
    case False{} False{}: {==}
    case False{} True{}: {==}
    case True{} False{}: {==}
    case True{} True{}: {==}

def bool_or_add_le(+a: Bool, +b: Bool) ->
    NatLib.Le(Nat.add(bool_to_nat(Bool.or(a, b)), 0n), Nat.add(bool_to_nat(a), bool_to_nat(b))):
  match a b:
    case False{} False{}: {==}
    case False{} True{}: {==}
    case True{} False{}: {==}
    case True{} True{}: {==}

def le_succ_self(+n: Nat) -> NatLib.Le(n, 1n+n):
  match n:
    case 0n: {==}
    case 1n+np: le_succ_self(np)

def add_le_add_nat(+a: Nat, +b: Nat, +c: Nat, +d: Nat,
    hab: NatLib.Le(a, b), hcd: NatLib.Le(c, d)) ->
    NatLib.Le(Nat.add(a, c), Nat.add(b, d)):
  match a b:
    case 0n 0n: hcd
    case 0n 1n+bp:
      NatLib.le_trans(c, Nat.add(bp, d), 1n+Nat.add(bp, d),
        add_le_add_nat(0n, bp, c, d, {==}, hcd),
        le_succ_self(Nat.add(bp, d)))
    case 1n+ap 0n: Logic.false_eq_true_absurd(hab, NatLib.Le(1n+Nat.add(ap, c), d))
    case 1n+ap 1n+bp: add_le_add_nat(ap, bp, c, d, hab, hcd)

# Theorem 1 bound: static `final` under static parent chain -> min(scope, hi).
# [impl->req~behavioral-k-induction~1]
def static_cap(+scope: Nat, +hi: Nat) -> Nat:
  nat_min(scope, hi)

# Theorem 2 bound: pigeonhole for M live parents at t = 0 with >= l children each.
# [impl->req~behavioral-k-induction~1]
def pigeonhole_cap(+scope: Nat, +m_parents: Nat, +low: Nat) -> Nat:
  nat_sub(scope, Nat.mul(nat_sub(m_parents, 1n), low))

# Sharper pigeonhole bound for any parent outside the initial M-parent set P0.
def pigeonhole_outside_cap(+scope: Nat, +m_parents: Nat, +low: Nat) -> Nat:
  nat_sub(scope, Nat.mul(m_parents, low))

# [proof->req~behavioral-k-induction~1]
def static_cap_sound(+x: Nat, +scope: Nat, +hi: Nat,
    hs: NatLib.Le(x, scope), hh: NatLib.Le(x, hi)) ->
    NatLib.Le(x, static_cap(scope, hi)):
  match x scope hi:
    case 0n _ _: {==}
    case 1n+xp 0n _: Logic.false_eq_true_absurd(hs, NatLib.Le(1n+xp, nat_min(0n, hi)))
    case 1n+xp 1n+sp 0n: Logic.false_eq_true_absurd(hh, NatLib.Le(1n+xp, nat_min(1n+sp, 0n)))
    case 1n+xp 1n+sp 1n+hp: static_cap_sound(xp, sp, hp, hs, hh)

# Constructive pigeonhole inequality: if `others + p_used <= scope`, then
# `p_used <= scope - others` for arbitrary `Nat`.
# [proof->req~behavioral-k-induction~1]
def pigeonhole_add_sub_sound(+others: Nat, +scope: Nat, +p_used: Nat,
    h: NatLib.Le(Nat.add(others, p_used), scope)) ->
    NatLib.Le(p_used, nat_sub(scope, others)):
  match others scope:
    case 0n 0n: h
    case 0n 1n+sp: h
    case 1n+op 0n:
      Logic.false_eq_true_absurd(h, NatLib.Le(p_used, 0n))
    case 1n+op 1n+sp:
      pigeonhole_add_sub_sound(op, sp, p_used, h)

def nat_mul_one_r(+n: Nat) -> {Nat.mul(n, 1n) == n : Nat}:
  match n:
    case 0n: {==}
    case 1n+np: Equal.cong(Nat, Nat, x => 1n+x, Nat.mul(np, 1n), np, nat_mul_one_r(np))

def nat_sub_self(+n: Nat) -> {nat_sub(n, n) == 0n : Nat}:
  match n:
    case 0n: {==}
    case 1n+np: nat_sub_self(np)

def nat_sub_succ_self(+n: Nat) -> {nat_sub(1n+n, n) == 1n : Nat}:
  match n:
    case 0n: {==}
    case 1n+np: nat_sub_succ_self(np)

def nat_sub_zero_r(+n: Nat) -> {nat_sub(n, 0n) == n : Nat}:
  match n:
    case 0n: {==}
    case 1n+np: {==}

# Exact-saturation corollary (`S = M = 1 + k`, `l = 1`): every initial parent
# has per-parent capacity 1 and every non-initial parent has capacity 0.
# [proof->req~behavioral-k-induction~1]
def pigeonhole_saturated_one(+k: Nat) ->
    {pigeonhole_cap(1n+k, 1n+k, 1n) == 1n : Nat}:
  %Equal.sym(Nat, nat_sub(k, 0n), k, nat_sub_zero_r(k)) :
    {nat_sub(1n+k, Nat.mul(_, 1n)) == 1n : Nat}
  %Equal.sym(Nat, Nat.mul(k, 1n), k, nat_mul_one_r(k)) :
    {nat_sub(1n+k, _) == 1n : Nat}
  nat_sub_succ_self(k)

# [proof->req~behavioral-k-induction~1]
def pigeonhole_saturated_outside_zero(+k: Nat) ->
    {pigeonhole_outside_cap(1n+k, 1n+k, 1n) == 0n : Nat}:
  %Equal.sym(Nat, Nat.mul(1n+k, 1n), 1n+k, nat_mul_one_r(1n+k)) :
    {nat_sub(1n+k, _) == 0n : Nat}
  nat_sub_self(1n+k)

# ---------------------------------------------------------------------------
# 2. Trace-level Theorem 1: static `final` single-child trace has EverLive <= 1
# ---------------------------------------------------------------------------

# [impl->req~behavioral-k-induction~1]
type LaneChoice is Data:
  NoLane{}
  Lane0{}
  Lane1{}

def lane_eq(+a: LaneChoice, +b: LaneChoice) -> Bool:
  match a b:
    case NoLane{} NoLane{}: True{}
    case Lane0{} Lane0{}: True{}
    case Lane1{} Lane1{}: True{}
    case _ _: False{}

def all_lanes_eq(+target: LaneChoice, +tr: List<&2, LaneChoice>) -> Bool:
  match tr:
    case Nil{}: True{}
    case x <> rest: Bool.and(lane_eq(target, x), all_lanes_eq(target, rest))

# A trace satisfies `final` under an always-alive parent when every step agrees
# with the initial step `t = 0`.
# [impl->req~behavioral-k-induction~1]
def is_final_lane_trace(+tr: List<&2, LaneChoice>) -> Bool:
  match tr:
    case Nil{}: True{}
    case x <> rest: all_lanes_eq(x, rest)

def is_lane0(x: LaneChoice) -> Bool:
  match x:
    case Lane0{}: True{}
    case _: False{}

def is_lane1(x: LaneChoice) -> Bool:
  match x:
    case Lane1{}: True{}
    case _: False{}

def seen_lane0(tr: List<&2, LaneChoice>) -> Bool:
  match tr:
    case Nil{}: False{}
    case x <> rest: Bool.or(is_lane0(x), seen_lane0(rest))

def seen_lane1(tr: List<&2, LaneChoice>) -> Bool:
  match tr:
    case Nil{}: False{}
    case x <> rest: Bool.or(is_lane1(x), seen_lane1(rest))

# [impl->req~behavioral-k-induction~1]
def ever_live_lanes(+tr: List<&2, LaneChoice>) -> Nat:
  Nat.add(bool_to_nat(seen_lane0(tr)), bool_to_nat(seen_lane1(tr)))

def all_no_lane_blocks_lane1(+tr: List<&2, LaneChoice>,
    h: {all_lanes_eq(NoLane{}, tr) == True{} : Bool}) ->
    {seen_lane1(tr) == False{} : Bool}:
  match tr:
    case Nil{}: {==}
    case x <> rest:
      match x:
        case NoLane{}: all_no_lane_blocks_lane1(rest, h)
        case Lane0{}: Logic.false_eq_true_absurd(h, {seen_lane1(Lane0{} <> rest) == False{} : Bool})
        case Lane1{}: Logic.false_eq_true_absurd(h, {seen_lane1(Lane1{} <> rest) == False{} : Bool})

def all_lane0_blocks_lane1(+tr: List<&2, LaneChoice>,
    h: {all_lanes_eq(Lane0{}, tr) == True{} : Bool}) ->
    {seen_lane1(tr) == False{} : Bool}:
  match tr:
    case Nil{}: {==}
    case x <> rest:
      match x:
        case NoLane{}: Logic.false_eq_true_absurd(h, {seen_lane1(NoLane{} <> rest) == False{} : Bool})
        case Lane0{}: all_lane0_blocks_lane1(rest, h)
        case Lane1{}: Logic.false_eq_true_absurd(h, {seen_lane1(Lane1{} <> rest) == False{} : Bool})

def all_lane1_blocks_lane0(+tr: List<&2, LaneChoice>,
    h: {all_lanes_eq(Lane1{}, tr) == True{} : Bool}) ->
    {seen_lane0(tr) == False{} : Bool}:
  match tr:
    case Nil{}: {==}
    case x <> rest:
      match x:
        case NoLane{}: Logic.false_eq_true_absurd(h, {seen_lane0(NoLane{} <> rest) == False{} : Bool})
        case Lane0{}: Logic.false_eq_true_absurd(h, {seen_lane0(Lane0{} <> rest) == False{} : Bool})
        case Lane1{}: all_lane1_blocks_lane0(rest, h)

# Universal trace-level Theorem 1: every `final` trace over `LaneChoice` uses
# at most 1 ever-live lane identity across all time steps.
# [proof->req~behavioral-k-induction~1]
def final_lane_ever_live_le_one(+tr: List<&2, LaneChoice>,
    h: {is_final_lane_trace(tr) == True{} : Bool}) ->
    NatLib.Le(ever_live_lanes(tr), 1n):
  match tr:
    case Nil{}: {==}
    case x <> rest:
      match x:
        case NoLane{}:
          %Equal.sym(Bool, seen_lane1(rest), False{}, all_no_lane_blocks_lane1(rest, h)) :
            NatLib.Le(Nat.add(bool_to_nat(seen_lane0(rest)), bool_to_nat(_)), 1n)
          bool_add_zero_le_one(seen_lane0(rest))
        case Lane0{}:
          %Equal.sym(Bool, seen_lane1(rest), False{}, all_lane0_blocks_lane1(rest, h)) :
            NatLib.Le(Nat.add(1n, bool_to_nat(_)), 1n)
          {==}
        case Lane1{}:
          %Equal.sym(Bool, seen_lane0(rest), False{}, all_lane1_blocks_lane0(rest, h)) :
            NatLib.Le(Nat.add(bool_to_nat(_), 1n), 1n)
          {==}

# ---------------------------------------------------------------------------
# 3. Trace/list-level Theorem 2: multi-parent pigeonhole and 5-vehicle traces
# ---------------------------------------------------------------------------

# [impl->req~behavioral-k-induction~1]
def list_len(xs: List<&2, Nat>) -> Nat:
  match xs:
    case Nil{}: 0n
    case _ <> rest: 1n+list_len(rest)

def sum_nats(xs: List<&2, Nat>) -> Nat:
  match xs:
    case Nil{}: 0n
    case x <> rest: Nat.add(x, sum_nats(rest))

def all_ge(+xs: List<&2, Nat>, +low: Nat) -> Bool:
  match xs:
    case Nil{}: True{}
    case x <> rest: Bool.and(NatLib.is_le(low, x), all_ge(rest, low))

def all_le(+xs: List<&2, Nat>, +hi: Nat) -> Bool:
  match xs:
    case Nil{}: True{}
    case x <> rest: Bool.and(NatLib.is_le(x, hi), all_le(rest, hi))

def sum_ge_mul_len(+xs: List<&2, Nat>, +low: Nat,
    +h: {all_ge(xs, low) == True{} : Bool}) ->
    NatLib.Le(Nat.mul(list_len(xs), low), sum_nats(xs)):
  match xs:
    case Nil{}: {==}
    case x <> rest:
      add_le_add_nat(
        low, x,
        Nat.mul(list_len(rest), low), sum_nats(rest),
        Logic.and_left(NatLib.is_le(low, x), all_ge(rest, low), h),
        sum_ge_mul_len(rest, low, Logic.and_right(NatLib.is_le(low, x), all_ge(rest, low), h)))

# Universal multi-parent pigeonhole theorem: if `others` lists the disjoint
# per-parent `EverLiveUnder` counts of all other live initial parents (each `>= low`)
# and `sum_nats(others) + p_used <= scope`, then `p_used <= scope - len(others) * low`.
# [proof->req~behavioral-k-induction~1]
def pigeonhole_list_sound(+others: List<&2, Nat>, +p_used: Nat, +scope: Nat, +low: Nat,
    +hge: {all_ge(others, low) == True{} : Bool},
    htot: NatLib.Le(Nat.add(sum_nats(others), p_used), scope)) ->
    NatLib.Le(p_used, nat_sub(scope, Nat.mul(list_len(others), low))):
  pigeonhole_add_sub_sound(
    Nat.mul(list_len(others), low),
    scope,
    p_used,
    NatLib.le_trans(
      Nat.add(Nat.mul(list_len(others), low), p_used),
      Nat.add(sum_nats(others), p_used),
      scope,
      add_le_add_nat(
        Nat.mul(list_len(others), low), sum_nats(others),
        p_used, p_used,
        sum_ge_mul_len(others, low, hge),
        NatLib.le_refl(p_used)),
      htot))

# Concrete 5-vehicle phase traces for ADS-5 (each vehicle chooses one of 3 phase
# identities at each step, modeling `phase 1..1` under `vehicle 5..5`).
# [impl->req~behavioral-k-induction~1]
type PhaseChoice is Data:
  Ph0{}
  Ph1{}
  Ph2{}

type Step5 is Data:
  Step5{v0: PhaseChoice, v1: PhaseChoice, v2: PhaseChoice, v3: PhaseChoice, v4: PhaseChoice}

def is_ph0(p: PhaseChoice) -> Bool:
  match p:
    case Ph0{}: True{}
    case _: False{}

def is_ph1(p: PhaseChoice) -> Bool:
  match p:
    case Ph1{}: True{}
    case _: False{}

def is_ph2(p: PhaseChoice) -> Bool:
  match p:
    case Ph2{}: True{}
    case _: False{}

def seen_ph0(tr: List<&2, PhaseChoice>) -> Bool:
  match tr:
    case Nil{}: False{}
    case x <> rest: Bool.or(is_ph0(x), seen_ph0(rest))

def seen_ph1(tr: List<&2, PhaseChoice>) -> Bool:
  match tr:
    case Nil{}: False{}
    case x <> rest: Bool.or(is_ph1(x), seen_ph1(rest))

def seen_ph2(tr: List<&2, PhaseChoice>) -> Bool:
  match tr:
    case Nil{}: False{}
    case x <> rest: Bool.or(is_ph2(x), seen_ph2(rest))

def ever_live_phase(+tr: List<&2, PhaseChoice>) -> Nat:
  Nat.add(bool_to_nat(seen_ph0(tr)),
    Nat.add(bool_to_nat(seen_ph1(tr)), bool_to_nat(seen_ph2(tr))))

def proj_v0(tr: List<&2, Step5>) -> List<&2, PhaseChoice>:
  match tr:
    case Nil{}: Nil{}
    case Step5{v0, _, _, _, _} <> rest: v0 <> proj_v0(rest)

def proj_v1(tr: List<&2, Step5>) -> List<&2, PhaseChoice>:
  match tr:
    case Nil{}: Nil{}
    case Step5{_, v1, _, _, _} <> rest: v1 <> proj_v1(rest)

def proj_v2(tr: List<&2, Step5>) -> List<&2, PhaseChoice>:
  match tr:
    case Nil{}: Nil{}
    case Step5{_, _, v2, _, _} <> rest: v2 <> proj_v2(rest)

def proj_v3(tr: List<&2, Step5>) -> List<&2, PhaseChoice>:
  match tr:
    case Nil{}: Nil{}
    case Step5{_, _, _, v3, _} <> rest: v3 <> proj_v3(rest)

def proj_v4(tr: List<&2, Step5>) -> List<&2, PhaseChoice>:
  match tr:
    case Nil{}: Nil{}
    case Step5{_, _, _, _, v4} <> rest: v4 <> proj_v4(rest)

def phase_counts5(+tr: List<&2, Step5>) -> List<&2, Nat>:
  [ ever_live_phase(proj_v0(tr)),
    ever_live_phase(proj_v1(tr)),
    ever_live_phase(proj_v2(tr)),
    ever_live_phase(proj_v3(tr)),
    ever_live_phase(proj_v4(tr)) ]

# ---------------------------------------------------------------------------
# 4. Single-leaf (`0..1` / `1..1`) collapse under 2 `xor phase` parents
# ---------------------------------------------------------------------------

# Each `xor phase` selects either one of two `waiting` candidate slots (`Wait0`,
# `Wait1`) or the sibling `active` branch (`Act`).
# [impl->req~behavioral-k-induction~1]
type ChildSlot is Data:
  Wait0{}
  Wait1{}
  Act{}

type Step2 is Data:
  Step2{c0: ChildSlot, c1: ChildSlot}

def collapse_slot(c: ChildSlot) -> ChildSlot:
  match c:
    case Wait0{}: Wait0{}
    case Wait1{}: Wait0{}
    case Act{}: Act{}

def collapse_step(st: Step2) -> Step2:
  match st:
    case Step2{c0, c1}: Step2{collapse_slot(c0), collapse_slot(c1)}

# [impl->req~behavioral-k-induction~1]
def collapse_trace(tr: List<&2, Step2>) -> List<&2, Step2>:
  match tr:
    case Nil{}: Nil{}
    case st <> rest: collapse_step(st) <> collapse_trace(rest)

def has_wait(c: ChildSlot) -> Bool:
  match c:
    case Wait0{}: True{}
    case Wait1{}: True{}
    case Act{}: False{}

def is_wait0(c: ChildSlot) -> Bool:
  match c:
    case Wait0{}: True{}
    case Wait1{}: False{}
    case Act{}: False{}

def is_wait1(c: ChildSlot) -> Bool:
  match c:
    case Wait0{}: False{}
    case Wait1{}: True{}
    case Act{}: False{}

def step_wait_count(st: Step2) -> Nat:
  match st:
    case Step2{c0, c1}: Nat.add(bool_to_nat(has_wait(c0)), bool_to_nat(has_wait(c1)))

def trace_wait_counts_eq(+a: List<&2, Step2>, +b: List<&2, Step2>) -> Bool:
  match a b:
    case Nil{} Nil{}: True{}
    case sa <> ra sb <> rb:
      Bool.and(NatLib.nat_eq(step_wait_count(sa), step_wait_count(sb)),
        trace_wait_counts_eq(ra, rb))
    case _ _: False{}

def step_c0(st: Step2) -> ChildSlot:
  match st:
    case Step2{c0, _}: c0

def step_c1(st: Step2) -> ChildSlot:
  match st:
    case Step2{_, c1}: c1

def seen_wait0_p0(tr: List<&2, Step2>) -> Bool:
  match tr:
    case Nil{}: False{}
    case st <> rest: Bool.or(is_wait0(step_c0(st)), seen_wait0_p0(rest))

def seen_wait1_p0(tr: List<&2, Step2>) -> Bool:
  match tr:
    case Nil{}: False{}
    case st <> rest: Bool.or(is_wait1(step_c0(st)), seen_wait1_p0(rest))

def seen_wait0_p1(tr: List<&2, Step2>) -> Bool:
  match tr:
    case Nil{}: False{}
    case st <> rest: Bool.or(is_wait0(step_c1(st)), seen_wait0_p1(rest))

def seen_wait1_p1(tr: List<&2, Step2>) -> Bool:
  match tr:
    case Nil{}: False{}
    case st <> rest: Bool.or(is_wait1(step_c1(st)), seen_wait1_p1(rest))

# Per-parent and trace-wide `EverLive` cardinality for `waiting`.
# [impl->req~behavioral-k-induction~1]
def ever_live_p0(+tr: List<&2, Step2>) -> Nat:
  Nat.add(bool_to_nat(seen_wait0_p0(tr)), bool_to_nat(seen_wait1_p0(tr)))

def ever_live_p1(+tr: List<&2, Step2>) -> Nat:
  Nat.add(bool_to_nat(seen_wait0_p1(tr)), bool_to_nat(seen_wait1_p1(tr)))

def ever_live_total(+tr: List<&2, Step2>) -> Nat:
  Nat.add(ever_live_p0(tr), ever_live_p1(tr))

# Identity-observing predicate (Soundness Boundary A): parent 0 births BOTH
# distinct `waiting` atoms (`Wait0` and `Wait1`) along the trace.
# [impl->req~behavioral-k-induction~1]
def births_two_waits_p0(+tr: List<&2, Step2>) -> Bool:
  Bool.and(seen_wait0_p0(tr), seen_wait1_p0(tr))

# ---------------------------------------------------------------------------
# 5. Kernel-checked BendTT laws for `collapse_trace` and Boundary A
# ---------------------------------------------------------------------------

# [proof->req~behavioral-k-induction~1]
def collapse_preserves_has_wait(+c: ChildSlot) ->
    {has_wait(collapse_slot(c)) == has_wait(c) : Bool}:
  match c:
    case Wait0{}: {==}
    case Wait1{}: {==}
    case Act{}: {==}

# [proof->req~behavioral-k-induction~1]
def collapse_preserves_step_count(+st: Step2) ->
    {step_wait_count(collapse_step(st)) == step_wait_count(st) : Nat}:
  match st:
    case Step2{c0, c1}:
      match c0 c1:
        case Wait0{} Wait0{}: {==}
        case Wait0{} Wait1{}: {==}
        case Wait0{} Act{}: {==}
        case Wait1{} Wait0{}: {==}
        case Wait1{} Wait1{}: {==}
        case Wait1{} Act{}: {==}
        case Act{} Wait0{}: {==}
        case Act{} Wait1{}: {==}
        case Act{} Act{}: {==}

def is_wait1_collapse(+c: ChildSlot) -> {is_wait1(collapse_slot(c)) == False{} : Bool}:
  match c:
    case Wait0{}: {==}
    case Wait1{}: {==}
    case Act{}: {==}

def is_wait0_collapse(+c: ChildSlot) ->
    {is_wait0(collapse_slot(c)) == Bool.or(is_wait0(c), is_wait1(c)) : Bool}:
  match c:
    case Wait0{}: {==}
    case Wait1{}: {==}
    case Act{}: {==}

def bool_or_assoc_4(+a: Bool, +b: Bool, +c: Bool, +d: Bool) ->
    {Bool.or(Bool.or(a, b), Bool.or(c, d)) == Bool.or(Bool.or(a, c), Bool.or(b, d)) : Bool}:
  match a b c d:
    case False{} False{} False{} False{}: {==}
    case False{} False{} False{} True{}: {==}
    case False{} False{} True{} False{}: {==}
    case False{} False{} True{} True{}: {==}
    case False{} True{} False{} False{}: {==}
    case False{} True{} False{} True{}: {==}
    case False{} True{} True{} False{}: {==}
    case False{} True{} True{} True{}: {==}
    case True{} False{} False{} False{}: {==}
    case True{} False{} False{} True{}: {==}
    case True{} False{} True{} False{}: {==}
    case True{} False{} True{} True{}: {==}
    case True{} True{} False{} False{}: {==}
    case True{} True{} False{} True{}: {==}
    case True{} True{} True{} False{}: {==}
    case True{} True{} True{} True{}: {==}

def collapse_seen_wait1_p0_false(+tr: List<&2, Step2>) ->
    {seen_wait1_p0(collapse_trace(tr)) == False{} : Bool}:
  match tr:
    case Nil{}: {==}
    case Step2{c0, c1} <> rest:
      %Equal.sym(Bool, is_wait1(collapse_slot(c0)), False{}, is_wait1_collapse(c0)) :
        {Bool.or(_, seen_wait1_p0(collapse_trace(rest))) == False{} : Bool}
      collapse_seen_wait1_p0_false(rest)

def collapse_seen_wait1_p1_false(+tr: List<&2, Step2>) ->
    {seen_wait1_p1(collapse_trace(tr)) == False{} : Bool}:
  match tr:
    case Nil{}: {==}
    case Step2{c0, c1} <> rest:
      %Equal.sym(Bool, is_wait1(collapse_slot(c1)), False{}, is_wait1_collapse(c1)) :
        {Bool.or(_, seen_wait1_p1(collapse_trace(rest))) == False{} : Bool}
      collapse_seen_wait1_p1_false(rest)

def collapse_seen_wait0_p0_eq(+tr: List<&2, Step2>) ->
    {seen_wait0_p0(collapse_trace(tr)) == Bool.or(seen_wait0_p0(tr), seen_wait1_p0(tr)) : Bool}:
  match tr:
    case Nil{}: {==}
    case Step2{c0, c1} <> rest:
      %Equal.sym(Bool, is_wait0(collapse_slot(c0)), Bool.or(is_wait0(c0), is_wait1(c0)),
        is_wait0_collapse(c0)) :
        {Bool.or(_, seen_wait0_p0(collapse_trace(rest))) ==
         Bool.or(Bool.or(is_wait0(c0), seen_wait0_p0(rest)),
                 Bool.or(is_wait1(c0), seen_wait1_p0(rest))) : Bool}
      %Equal.sym(Bool, seen_wait0_p0(collapse_trace(rest)),
        Bool.or(seen_wait0_p0(rest), seen_wait1_p0(rest)),
        collapse_seen_wait0_p0_eq(rest)) :
        {Bool.or(Bool.or(is_wait0(c0), is_wait1(c0)), _) ==
         Bool.or(Bool.or(is_wait0(c0), seen_wait0_p0(rest)),
                 Bool.or(is_wait1(c0), seen_wait1_p0(rest))) : Bool}
      bool_or_assoc_4(is_wait0(c0), is_wait1(c0), seen_wait0_p0(rest), seen_wait1_p0(rest))

def collapse_seen_wait0_p1_eq(+tr: List<&2, Step2>) ->
    {seen_wait0_p1(collapse_trace(tr)) == Bool.or(seen_wait0_p1(tr), seen_wait1_p1(tr)) : Bool}:
  match tr:
    case Nil{}: {==}
    case Step2{c0, c1} <> rest:
      %Equal.sym(Bool, is_wait0(collapse_slot(c1)), Bool.or(is_wait0(c1), is_wait1(c1)),
        is_wait0_collapse(c1)) :
        {Bool.or(_, seen_wait0_p1(collapse_trace(rest))) ==
         Bool.or(Bool.or(is_wait0(c1), seen_wait0_p1(rest)),
                 Bool.or(is_wait1(c1), seen_wait1_p1(rest))) : Bool}
      %Equal.sym(Bool, seen_wait0_p1(collapse_trace(rest)),
        Bool.or(seen_wait0_p1(rest), seen_wait1_p1(rest)),
        collapse_seen_wait0_p1_eq(rest)) :
        {Bool.or(Bool.or(is_wait0(c1), is_wait1(c1)), _) ==
         Bool.or(Bool.or(is_wait0(c1), seen_wait0_p1(rest)),
                 Bool.or(is_wait1(c1), seen_wait1_p1(rest))) : Bool}
      bool_or_assoc_4(is_wait0(c1), is_wait1(c1), seen_wait0_p1(rest), seen_wait1_p1(rest))

# [proof->req~behavioral-k-induction~1]
def collapse_single_slot_p0(+tr: List<&2, Step2>) ->
    NatLib.Le(ever_live_p0(collapse_trace(tr)), 1n):
  %Equal.sym(Bool, seen_wait1_p0(collapse_trace(tr)), False{}, collapse_seen_wait1_p0_false(tr)) :
    NatLib.Le(Nat.add(bool_to_nat(seen_wait0_p0(collapse_trace(tr))), bool_to_nat(_)), 1n)
  bool_add_zero_le_one(seen_wait0_p0(collapse_trace(tr)))

# [proof->req~behavioral-k-induction~1]
def collapse_single_slot_p1(+tr: List<&2, Step2>) ->
    NatLib.Le(ever_live_p1(collapse_trace(tr)), 1n):
  %Equal.sym(Bool, seen_wait1_p1(collapse_trace(tr)), False{}, collapse_seen_wait1_p1_false(tr)) :
    NatLib.Le(Nat.add(bool_to_nat(seen_wait0_p1(collapse_trace(tr))), bool_to_nat(_)), 1n)
  bool_add_zero_le_one(seen_wait0_p1(collapse_trace(tr)))

# [proof->req~behavioral-k-induction~1]
def collapse_ever_live_le_two(+tr: List<&2, Step2>) ->
    NatLib.Le(ever_live_total(collapse_trace(tr)), 2n):
  %Equal.sym(Bool, seen_wait1_p0(collapse_trace(tr)), False{}, collapse_seen_wait1_p0_false(tr)) :
    NatLib.Le(Nat.add(Nat.add(bool_to_nat(seen_wait0_p0(collapse_trace(tr))), bool_to_nat(_)),
              ever_live_p1(collapse_trace(tr))), 2n)
  %Equal.sym(Bool, seen_wait1_p1(collapse_trace(tr)), False{}, collapse_seen_wait1_p1_false(tr)) :
    NatLib.Le(Nat.add(Nat.add(bool_to_nat(seen_wait0_p0(collapse_trace(tr))), 0n),
              Nat.add(bool_to_nat(seen_wait0_p1(collapse_trace(tr))), bool_to_nat(_))), 2n)
  bool_pair_add_le_two(seen_wait0_p0(collapse_trace(tr)), seen_wait0_p1(collapse_trace(tr)))

def collapse_p0_shrinks(+tr: List<&2, Step2>) ->
    NatLib.Le(ever_live_p0(collapse_trace(tr)), ever_live_p0(tr)):
  %Equal.sym(Bool, seen_wait1_p0(collapse_trace(tr)), False{}, collapse_seen_wait1_p0_false(tr)) :
    NatLib.Le(Nat.add(bool_to_nat(seen_wait0_p0(collapse_trace(tr))), bool_to_nat(_)), ever_live_p0(tr))
  %Equal.sym(Bool, seen_wait0_p0(collapse_trace(tr)),
    Bool.or(seen_wait0_p0(tr), seen_wait1_p0(tr)), collapse_seen_wait0_p0_eq(tr)) :
    NatLib.Le(Nat.add(bool_to_nat(_), 0n), ever_live_p0(tr))
  bool_or_add_le(seen_wait0_p0(tr), seen_wait1_p0(tr))

def collapse_p1_shrinks(+tr: List<&2, Step2>) ->
    NatLib.Le(ever_live_p1(collapse_trace(tr)), ever_live_p1(tr)):
  %Equal.sym(Bool, seen_wait1_p1(collapse_trace(tr)), False{}, collapse_seen_wait1_p1_false(tr)) :
    NatLib.Le(Nat.add(bool_to_nat(seen_wait0_p1(collapse_trace(tr))), bool_to_nat(_)), ever_live_p1(tr))
  %Equal.sym(Bool, seen_wait0_p1(collapse_trace(tr)),
    Bool.or(seen_wait0_p1(tr), seen_wait1_p1(tr)), collapse_seen_wait0_p1_eq(tr)) :
    NatLib.Le(Nat.add(bool_to_nat(_), 0n), ever_live_p1(tr))
  bool_or_add_le(seen_wait0_p1(tr), seen_wait1_p1(tr))

# Monotone `EverLive` shrinkage: collapsing a single leaf never increases total
# trace-wide identities (`WithinScope` preservation).
# [proof->req~behavioral-k-induction~1]
def collapse_ever_live_shrinks(+tr: List<&2, Step2>) ->
    NatLib.Le(ever_live_total(collapse_trace(tr)), ever_live_total(tr)):
  add_le_add_nat(
    ever_live_p0(collapse_trace(tr)), ever_live_p0(tr),
    ever_live_p1(collapse_trace(tr)), ever_live_p1(tr),
    collapse_p0_shrinks(tr), collapse_p1_shrinks(tr))

def single_slot_bool_blocks(+b0: Bool, +b1: Bool,
    h: NatLib.Le(Nat.add(bool_to_nat(b0), bool_to_nat(b1)), 1n)) ->
    {Bool.and(b0, b1) == False{} : Bool}:
  match b0 b1:
    case False{} _: {==}
    case True{} False{}: {==}
    case True{} True{}: Logic.false_eq_true_absurd(h, {True{} == False{} : Bool})

# Universal Boundary A impossibility law: NO trace satisfying `ever_live_p0(tr) <= 1`
# can satisfy the identity-observing predicate `births_two_waits_p0(tr)`.
# [proof->req~behavioral-k-induction~1]
def single_slot_blocks_two_waits(+tr: List<&2, Step2>,
    h: NatLib.Le(ever_live_p0(tr), 1n)) ->
    {births_two_waits_p0(tr) == False{} : Bool}:
  single_slot_bool_blocks(seen_wait0_p0(tr), seen_wait1_p0(tr), h)
