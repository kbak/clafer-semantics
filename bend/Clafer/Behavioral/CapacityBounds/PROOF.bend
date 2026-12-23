import Base
import ../../../Common/Nat.bend as NatLib
import ./CapacityBounds.bend as CB
import ./Candidate.bend as Candidate
import ./Comparison.bend as Comparison
import ./LAWS.bend as Laws

def Laws.static_cap_sound(x, scope, hi, hs, hh):
  CB.static_cap_sound(x, scope, hi, hs, hh)

def Laws.final_lane_ever_live_le_one(tr, h):
  CB.final_lane_ever_live_le_one(tr, h)

def Laws.pigeonhole_add_sub_sound(others, scope, p_used, h):
  CB.pigeonhole_add_sub_sound(others, scope, p_used, h)

def Laws.pigeonhole_list_sound(others, p_used, scope, low, hge, htot):
  CB.pigeonhole_list_sound(others, p_used, scope, low, hge, htot)

def Laws.pigeonhole_saturated_one(k):
  CB.pigeonhole_saturated_one(k)

def Laws.pigeonhole_saturated_outside_zero(k):
  CB.pigeonhole_saturated_outside_zero(k)

def Laws.collapse_preserves_has_wait(c):
  CB.collapse_preserves_has_wait(c)

def Laws.collapse_preserves_step_count(st):
  CB.collapse_preserves_step_count(st)

def Laws.collapse_single_slot_p0(tr):
  CB.collapse_single_slot_p0(tr)

def Laws.collapse_single_slot_p1(tr):
  CB.collapse_single_slot_p1(tr)

def Laws.collapse_ever_live_le_two(tr):
  CB.collapse_ever_live_le_two(tr)

def Laws.collapse_ever_live_shrinks(tr):
  CB.collapse_ever_live_shrinks(tr)

def Laws.single_slot_blocks_two_waits(tr, h):
  CB.single_slot_blocks_two_waits(tr, h)

def Laws.candidate_collapse_slot_sound(c):
  match c:
    case CB.Wait0{}: {==}
    case CB.Wait1{}: {==}
    case CB.Act{}: {==}

def step2_congr(+a1: CB.ChildSlot, +a2: CB.ChildSlot,
    +b1: CB.ChildSlot, +b2: CB.ChildSlot,
    ha: {a1 == a2 : CB.ChildSlot}, hb: {b1 == b2 : CB.ChildSlot}) ->
    {CB.Step2{a1, b1} == CB.Step2{a2, b2} : CB.Step2}:
  %ha : {CB.Step2{a1, b1} == CB.Step2{_, b2} : CB.Step2}
  %hb : {CB.Step2{a1, b1} == CB.Step2{a1, _} : CB.Step2}
  {==}

def cons_step2_congr(+s1: CB.Step2, +s2: CB.Step2,
    +r1: List<&2, CB.Step2>, +r2: List<&2, CB.Step2>,
    hs: {s1 == s2 : CB.Step2}, hr: {r1 == r2 : List<&2, CB.Step2>}) ->
    {s1 <> r1 == s2 <> r2 : List<&2, CB.Step2>}:
  %hs : {s1 <> r1 == _ <> r2 : List<&2, CB.Step2>}
  %hr : {s1 <> r1 == s1 <> _ : List<&2, CB.Step2>}
  {==}

def slot_eq_from_cases(+c: CB.ChildSlot,
    h0: {Candidate.collapse_slot(CB.Wait0{}) == CB.collapse_slot(CB.Wait0{}) : CB.ChildSlot},
    h1: {Candidate.collapse_slot(CB.Wait1{}) == CB.collapse_slot(CB.Wait1{}) : CB.ChildSlot},
    ha: {Candidate.collapse_slot(CB.Act{}) == CB.collapse_slot(CB.Act{}) : CB.ChildSlot}) ->
    {Candidate.collapse_slot(c) == CB.collapse_slot(c) : CB.ChildSlot}:
  match c:
    case CB.Wait0{}: h0
    case CB.Wait1{}: h1
    case CB.Act{}: ha

def candidate_collapse_trace_eq(+tr: List<&2, CB.Step2>,
    +h0: {Candidate.collapse_slot(CB.Wait0{}) == CB.collapse_slot(CB.Wait0{}) : CB.ChildSlot},
    +h1: {Candidate.collapse_slot(CB.Wait1{}) == CB.collapse_slot(CB.Wait1{}) : CB.ChildSlot},
    +ha: {Candidate.collapse_slot(CB.Act{}) == CB.collapse_slot(CB.Act{}) : CB.ChildSlot}) ->
    {Candidate.collapse_trace(tr) == CB.collapse_trace(tr) : List<&2, CB.Step2>}:
  match tr:
    case Nil{}: {==}
    case CB.Step2{c0, c1} <> rest:
      cons_step2_congr(
        Candidate.collapse_step(CB.Step2{c0, c1}),
        CB.collapse_step(CB.Step2{c0, c1}),
        Candidate.collapse_trace(rest),
        CB.collapse_trace(rest),
        step2_congr(
          Candidate.collapse_slot(c0), CB.collapse_slot(c0),
          Candidate.collapse_slot(c1), CB.collapse_slot(c1),
          slot_eq_from_cases(c0, h0, h1, ha),
          slot_eq_from_cases(c1, h0, h1, ha)),
        candidate_collapse_trace_eq(rest, h0, h1, ha))

def Laws.candidate_collapse_single_slot(tr):
  %Equal.sym(List<&2, CB.Step2>, Candidate.collapse_trace(tr), CB.collapse_trace(tr),
    candidate_collapse_trace_eq(tr,
      Laws.candidate_collapse_slot_sound(CB.Wait0{}),
      Laws.candidate_collapse_slot_sound(CB.Wait1{}),
      Laws.candidate_collapse_slot_sound(CB.Act{}))) :
    NatLib.Le(CB.ever_live_p0(_), 1n)
  CB.collapse_single_slot_p0(tr)

def Laws.drop_scope_when_k_gt_s_rejected():
  {==}

def Laws.observations():
  {==}

def main() -> List<&2, Nat>:
  Comparison.main()
