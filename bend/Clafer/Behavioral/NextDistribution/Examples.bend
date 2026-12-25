import Base
import ../../../Common/Int.bend as IntLib
import ./NextDistribution.bend as ND

# Concrete finite-trace fixtures matching `Clafer/Behavioral/NextDistributionExamples.lean`.

# 1. Mutable `let` trace (models cycling t = 3 -> 4, parent alive, let_val changes 6 -> 5).
def mutable_let_trace() -> ND.Trace:
  ND.Trace{
    True{},
    ND.Step{True{}, True{}, Some{True{}}, Some{True{}}, Some{6n}, ND.Dom2{3n, 4n}},
    ND.Step{True{}, False{}, Some{True{}}, Some{True{}}, Some{5n}, ND.Dom0{}},
    ND.Step{True{}, False{}, Some{True{}}, Some{True{}}, Some{5n}, ND.Dom0{}},
    ND.Step{True{}, False{}, Some{True{}}, Some{True{}}, Some{5n}, ND.Dom0{}}
  }

# 2. Parent-death trace (models cycling source t = 0, 1, 2, 3: parent alive at 0, 1, dead at 2;
#    at t = 1 let_val is None{}; at t = 2 q_atom is None{}; extent 2 is {3, 4} at 0, empty at 1).
def parent_death_trace() -> ND.Trace:
  ND.Trace{
    False{},
    ND.Step{True{}, True{}, Some{True{}}, Some{True{}}, Some{6n}, ND.Dom2{3n, 4n}},
    ND.Step{True{}, False{}, Some{False{}}, Some{True{}}, None{}, ND.Dom0{}},
    ND.Step{False{}, False{}, Some{False{}}, None{}, None{}, ND.Dom0{}},
    ND.Step{True{}, True{}, Some{False{}}, Some{True{}}, Some{6n}, ND.Dom2{3n, 4n}}
  }

# 3. Permanent-parent trace where `p` holds only at t = 0 and `q` is always False
#    (matches `atZeroAndNever` under `machine`).
def at_zero_and_never_trace() -> ND.Trace:
  ND.Trace{
    True{},
    ND.Step{True{}, True{}, Some{True{}}, Some{False{}}, Some{5n}, ND.Dom1{5n}},
    ND.Step{True{}, False{}, Some{False{}}, Some{False{}}, Some{5n}, ND.Dom1{5n}},
    ND.Step{True{}, False{}, Some{False{}}, Some{False{}}, Some{5n}, ND.Dom1{5n}},
    ND.Step{True{}, False{}, Some{False{}}, Some{False{}}, Some{5n}, ND.Dom1{5n}}
  }

# 4. Permanent-parent trace where `p` always holds and `q` holds only at t < 2
#    (matches `alwaysP_qBefore2` under `machine`).
def always_p_q_before2_trace() -> ND.Trace:
  ND.Trace{
    True{},
    ND.Step{True{}, True{}, Some{True{}}, Some{True{}}, Some{5n}, ND.Dom1{5n}},
    ND.Step{True{}, False{}, Some{True{}}, Some{True{}}, Some{5n}, ND.Dom1{5n}},
    ND.Step{True{}, False{}, Some{True{}}, Some{False{}}, Some{5n}, ND.Dom1{5n}},
    ND.Step{True{}, False{}, Some{True{}}, Some{False{}}, Some{5n}, ND.Dom1{5n}}
  }

# 5. Permanent-parent partial trace where `p` is False at t = 1 and `q` is None{} at t = 2
#    (matches `partialQMissingAt2` under `machine`).
def partial_q_missing2_trace() -> ND.Trace:
  ND.Trace{
    True{},
    ND.Step{True{}, True{}, Some{True{}}, Some{True{}}, Some{5n}, ND.Dom1{5n}},
    ND.Step{True{}, False{}, Some{False{}}, Some{True{}}, Some{5n}, ND.Dom1{5n}},
    ND.Step{True{}, False{}, Some{False{}}, None{}, Some{5n}, ND.Dom1{5n}},
    ND.Step{True{}, False{}, Some{False{}}, Some{True{}}, Some{5n}, ND.Dom1{5n}}
  }

# Key test formulas.
def form_let_next_eq6() -> ND.Form:
  ND.FLetDom{ND.FNext{ND.FVarEq{6n}}}

def form_next_let_eq6() -> ND.Form:
  ND.FNext{ND.FLetDom{ND.FVarEq{6n}}}

def form_all_next_false() -> ND.Form:
  ND.FAllDom{ND.FNext{ND.FNot{ND.FTruth{}}}}

def form_next_all_false() -> ND.Form:
  ND.FNext{ND.FAllDom{ND.FNot{ND.FTruth{}}}}

def form_some_next_true() -> ND.Form:
  ND.FSomeDom{ND.FNext{ND.FTruth{}}}

def form_next_some_true() -> ND.Form:
  ND.FNext{ND.FSomeDom{ND.FTruth{}}}

def form_ev_or_next() -> ND.Form:
  ND.f_or(ND.FEvent{ND.FAtomP{}}, ND.FNext{ND.FAtomQ{}})

def form_next_ev_or() -> ND.Form:
  ND.FNext{ND.f_or(ND.FEvent{ND.FAtomP{}}, ND.FAtomQ{})}

def form_next_always_imp() -> ND.Form:
  ND.f_imp(ND.FNext{ND.FAlways{ND.FAtomP{}}}, ND.FNext{ND.FAlways{ND.FAtomQ{}}})

def form_next_of_always_imp() -> ND.Form:
  ND.FNext{ND.f_imp(ND.FAlways{ND.FAtomP{}}, ND.FAlways{ND.FAtomQ{}})}

def form_double_next_imp() -> ND.Form:
  ND.f_imp(ND.FNext{ND.FNext{ND.FAlways{ND.FAtomP{}}}},
    ND.FNext{ND.FNext{ND.FEvent{ND.FAtomQ{}}}})

def form_iff_next() -> ND.Form:
  ND.f_iff(ND.FNext{ND.FAlways{ND.FAtomP{}}}, ND.FNext{ND.FEvent{ND.FAtomQ{}}})

def form_xor_next() -> ND.Form:
  ND.f_xor(ND.FNext{ND.FAlways{ND.FAtomP{}}}, ND.FNext{ND.FEvent{ND.FAtomQ{}}})

def form_ite_next() -> ND.Form:
  ND.FIte{ND.FNext{ND.FAtomP{}}, ND.FNext{ND.FAlways{ND.FAtomP{}}},
    ND.FNext{ND.FEvent{ND.FAtomQ{}}}}

# 6. Frame-constant always-defined `let` trace with parent death at t = 2
#    (matches `partialQMissingAt2` with `domain = some {5}` at every step while
#    parent is live at t = 0, 1 and dead at t = 2 with `q = None{}`).
def const_let_parent_death_trace() -> ND.Trace:
  ND.Trace{
    False{},
    ND.Step{True{}, True{}, Some{True{}}, Some{True{}}, Some{5n}, ND.Dom1{5n}},
    ND.Step{True{}, False{}, Some{False{}}, Some{True{}}, Some{5n}, ND.Dom1{5n}},
    ND.Step{False{}, False{}, Some{False{}}, None{}, Some{5n}, ND.Dom1{5n}},
    ND.Step{True{}, True{}, Some{False{}}, Some{True{}}, Some{5n}, ND.Dom1{5n}}
  }

# Occurrence-bag bindings mirroring `let s = (1 ++ 1)`, `let s = (2 ++ 2)`, `let s = 5`.
def bag_one_plus_one() -> List<&2, IntLib.Integer>:
  [IntLib.of_nat(1n), IntLib.of_nat(1n)]

def bag_two_plus_two() -> List<&2, IntLib.Integer>:
  [IntLib.of_nat(2n), IntLib.of_nat(2n)]

def occ_bind_one_plus_one() -> ND.OccBinding:
  ND.OccBind{ND.dedup_bag(bag_one_plus_one()), Some{bag_one_plus_one()}}

def occ_bind_two_plus_two() -> ND.OccBinding:
  ND.OccBind{ND.dedup_bag(bag_two_plus_two()), Some{bag_two_plus_two()}}

def occ_bind_five() -> ND.OccBinding:
  ND.OccBind{[IntLib.of_nat(5n)], None{}}
