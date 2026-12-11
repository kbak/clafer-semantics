import Base
import ../../../Common/Nat.bend as NatLib
import ../../../Common/Fin.bend as FinLib
import ../../Core/Syntax.bend as Syntax
import ../../Core/MCS.bend as MCS
import ../../Verification/Examples.bend as VerifExamples
import ./Trace.bend as Trace
import ./Snapshot.bend as Snapshot
import ./Lifetime.bend as Lifetime

# Canonical finite behavioral witnesses mirroring:
#   Clafer/Behavioral/Examples.lean
#   Clafer/Behavioral/PastExamples.lean
# Does NOT import Candidate.bend so mutant-bundle verification stays independent.

# ---------------------------------------------------------------------------
# Finite index, vector, mask, and matrix helpers (100% Data-first)
# ---------------------------------------------------------------------------

def f1_0() -> FinLib.At(1n):
  FinLib.ZeroIndex{}

def f3_0() -> FinLib.At(3n):
  FinLib.ZeroIndex{}

def f3_1() -> FinLib.At(3n):
  FinLib.NextIndex{FinLib.ZeroIndex{}}

def f3_2() -> FinLib.At(3n):
  FinLib.NextIndex{FinLib.NextIndex{FinLib.ZeroIndex{}}}

def f4_0() -> FinLib.At(4n):
  FinLib.ZeroIndex{}

def f4_1() -> FinLib.At(4n):
  FinLib.NextIndex{FinLib.ZeroIndex{}}

def f4_2() -> FinLib.At(4n):
  FinLib.NextIndex{FinLib.NextIndex{FinLib.ZeroIndex{}}}

def f4_3() -> FinLib.At(4n):
  FinLib.NextIndex{FinLib.NextIndex{FinLib.NextIndex{FinLib.ZeroIndex{}}}}

def f8_0() -> FinLib.At(8n):
  FinLib.ZeroIndex{}

def f8_1() -> FinLib.At(8n):
  FinLib.NextIndex{FinLib.ZeroIndex{}}

def f8_2() -> FinLib.At(8n):
  FinLib.NextIndex{FinLib.NextIndex{FinLib.ZeroIndex{}}}

def f8_3() -> FinLib.At(8n):
  FinLib.NextIndex{FinLib.NextIndex{FinLib.NextIndex{FinLib.ZeroIndex{}}}}

def f8_4() -> FinLib.At(8n):
  FinLib.NextIndex{FinLib.NextIndex{FinLib.NextIndex{FinLib.NextIndex{FinLib.ZeroIndex{}}}}}

def f8_5() -> FinLib.At(8n):
  FinLib.NextIndex{FinLib.NextIndex{FinLib.NextIndex{FinLib.NextIndex{FinLib.NextIndex{FinLib.ZeroIndex{}}}}}}

def f8_6() -> FinLib.At(8n):
  FinLib.NextIndex{FinLib.NextIndex{FinLib.NextIndex{FinLib.NextIndex{FinLib.NextIndex{FinLib.NextIndex{FinLib.ZeroIndex{}}}}}}}

def f8_7() -> FinLib.At(8n):
  FinLib.NextIndex{FinLib.NextIndex{FinLib.NextIndex{FinLib.NextIndex{FinLib.NextIndex{FinLib.NextIndex{FinLib.NextIndex{FinLib.ZeroIndex{}}}}}}}}

def vec1(-A: Data, +a: A) -> FinLib.Vec(A, 1n):
  FinLib.Cell{a, FinLib.VNil{}}

def vec3(-A: Data, +a: A, +b: A, +c: A) -> FinLib.Vec(A, 3n):
  FinLib.Cell{a, FinLib.Cell{b, FinLib.Cell{c, FinLib.VNil{}}}}

def vec4(-A: Data, +a: A, +b: A, +c: A, +d: A) -> FinLib.Vec(A, 4n):
  FinLib.Cell{a, vec3(A, b, c, d)}

def vec8(-A: Data, +a: A, +b: A, +c: A, +d: A, +e: A, +f: A, +g: A, +h: A) -> FinLib.Vec(A, 8n):
  FinLib.Cell{a, FinLib.Cell{b, FinLib.Cell{c, FinLib.Cell{d, vec4(A, e, f, g, h)}}}}

def z8() -> FinLib.Vec(Bool, 8n):
  vec8(Bool, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{})

def mat0_8() -> FinLib.Vec(FinLib.Vec(Bool, 8n), 8n):
  vec8(FinLib.Vec(Bool, 8n), z8(), z8(), z8(), z8(), z8(), z8(), z8(), z8())

def mats0_4_8() -> FinLib.Vec(FinLib.Vec(FinLib.Vec(Bool, 8n), 8n), 4n):
  vec4(FinLib.Vec(FinLib.Vec(Bool, 8n), 8n), mat0_8(), mat0_8(), mat0_8(), mat0_8())

# ---------------------------------------------------------------------------
# 1. Clafer.Behavioral.Examples: model, pool, cycling, orphan, dangling
# ---------------------------------------------------------------------------

# Root (0), machine (1), bag reference (2 -> 3), target (3).
# [impl->req~behavioral-traces~1]
def model() -> MCS.EffectiveCore<4n>:
  MCS.EffectiveCore{
    MCS.Family{
      f4_0(),
      vec4(Maybe<&2, FinLib.At(4n)>, None{}, Some{f4_0()}, Some{f4_1()}, Some{f4_0()}),
      vec4(MCS.ReferenceTo<4n>, MCS.RefBasic{}, MCS.RefBasic{}, MCS.RefBagTo{f4_3()}, MCS.RefBasic{}),
      vec4(Maybe<&2, FinLib.At(4n)>, None{}, None{}, None{}, None{}),
      vec4(Syntax.Origin, Syntax.SyntheticRoot{}, Syntax.User{}, Syntax.User{}, Syntax.User{}),
      vec4(Bool, False{}, False{}, False{}, False{}),
      vec4(String, "Sing", "C", "C", "C"),
      vec4(NatLib.Range,
        NatLib.unrestricted(), NatLib.unrestricted(),
        NatLib.unrestricted(), NatLib.unrestricted())
    },
    vec4(Nat, 0n, 1n, 2n, 3n),
    vec4(NatLib.Range,
      NatLib.unrestricted(), NatLib.unrestricted(),
      NatLib.unrestricted(), NatLib.unrestricted())
  }

# Shared static identity pool over 8 objects:
#   directType: 0->0, {1,2,7}->1, {3,4}->2, {5,6}->3
#   parent:     0->None, {3,4}->Some 1, {1,2,5,6,7}->Some 0
# [impl->req~behavioral-identities~1]
def pool() -> Trace.Identities<4n, 8n>:
  Trace.Identities{
    f8_0(),
    vec4(FinLib.Vec(Bool, 8n),
      vec8(Bool, True{},  False{}, False{}, False{}, False{}, False{}, False{}, False{}),
      vec8(Bool, False{}, True{},  True{},  False{}, False{}, False{}, False{}, True{}),
      vec8(Bool, False{}, False{}, False{}, True{},  True{},  False{}, False{}, False{}),
      vec8(Bool, False{}, False{}, False{}, False{}, False{}, True{},  True{},  False{})),
    vec8(Maybe<&2, FinLib.At(8n)>,
      None{}, Some{f8_0()}, Some{f8_0()}, Some{f8_1()},
      Some{f8_1()}, Some{f8_0()}, Some{f8_0()}, Some{f8_0()})
  }

def phase_live_0() -> FinLib.Vec(Bool, 8n):
  vec8(Bool, True{}, True{}, False{}, True{}, True{}, True{}, True{}, False{})

def phase_live_1() -> FinLib.Vec(Bool, 8n):
  vec8(Bool, True{}, True{}, False{}, False{}, False{}, True{}, True{}, False{})

def phase_live_2() -> FinLib.Vec(Bool, 8n):
  vec8(Bool, True{}, False{}, True{}, False{}, False{}, True{}, True{}, False{})

def phase_live_3() -> FinLib.Vec(Bool, 8n):
  vec8(Bool, True{}, True{}, False{}, True{}, True{}, True{}, True{}, False{})

def row_target_5() -> FinLib.Vec(Bool, 8n):
  vec8(Bool, False{}, False{}, False{}, False{}, False{}, True{}, False{}, False{})

def row_target_6() -> FinLib.Vec(Bool, 8n):
  vec8(Bool, False{}, False{}, False{}, False{}, False{}, False{}, True{}, False{})

def row_target_7() -> FinLib.Vec(Bool, 8n):
  vec8(Bool, False{}, False{}, False{}, False{}, False{}, False{}, False{}, True{})

def phase_deref_0() -> FinLib.Vec(FinLib.Vec(FinLib.Vec(Bool, 8n), 8n), 4n):
  vec4(FinLib.Vec(FinLib.Vec(Bool, 8n), 8n),
    mat0_8(),
    mat0_8(),
    vec8(FinLib.Vec(Bool, 8n),
      z8(), z8(), z8(), row_target_5(), row_target_5(), z8(), z8(), z8()),
    mat0_8())

def phase_deref_3() -> FinLib.Vec(FinLib.Vec(FinLib.Vec(Bool, 8n), 8n), 4n):
  vec4(FinLib.Vec(FinLib.Vec(Bool, 8n), 8n),
    mat0_8(),
    mat0_8(),
    vec8(FinLib.Vec(Bool, 8n),
      z8(), z8(), z8(), row_target_6(), row_target_6(), z8(), z8(), z8()),
    mat0_8())

# 4-slot looping trace (t % 4): heads 3,4 end after phase 0 and reappear at phase 3
# with unchanged parent 1 and deref target updated from 5 to 6; parent 2 replaces 1 at phase 2.
# [impl->req~behavioral-traces~1]
def cycling() -> Trace.LassoTrace<4n, 8n, 3n>:
  Trace.LassoTrace{
    pool(),
    f4_0(),
    vec4(FinLib.Vec(Bool, 8n),
      phase_live_0(), phase_live_1(), phase_live_2(), phase_live_3()),
    vec4(FinLib.Vec(FinLib.Vec(FinLib.Vec(Bool, 8n), 8n), 4n),
      phase_deref_0(), mats0_4_8(), mats0_4_8(), phase_deref_3())
  }

# Orphan witness: child 3 remains live at phase 2 while its fixed parent 1 is absent.
# [utest->req~behavioral-identities~1]
def orphan() -> Trace.LassoTrace<4n, 8n, 3n>:
  Trace.LassoTrace{
    pool(),
    f4_0(),
    vec4(FinLib.Vec(Bool, 8n),
      phase_live_0(),
      phase_live_1(),
      vec8(Bool, True{}, False{}, True{}, True{}, False{}, True{}, True{}, False{}),
      phase_live_3()),
    vec4(FinLib.Vec(FinLib.Vec(FinLib.Vec(Bool, 8n), 8n), 4n),
      phase_deref_0(), mats0_4_8(), mats0_4_8(), phase_deref_3())
  }

# Dangling dereference witness: absent head 3 dereferences unused target 7 at phase 1.
# [utest->req~behavioral-traces~1]
def dangling() -> Trace.LassoTrace<4n, 8n, 3n>:
  Trace.LassoTrace{
    pool(),
    f4_0(),
    vec4(FinLib.Vec(Bool, 8n),
      phase_live_0(), phase_live_1(), phase_live_2(), phase_live_3()),
    vec4(FinLib.Vec(FinLib.Vec(FinLib.Vec(Bool, 8n), 8n), 4n),
      phase_deref_0(),
      vec4(FinLib.Vec(FinLib.Vec(Bool, 8n), 8n),
        mat0_8(),
        mat0_8(),
        vec8(FinLib.Vec(Bool, 8n),
          z8(), z8(), z8(), row_target_7(), z8(), z8(), z8(), z8()),
        mat0_8()),
      mats0_4_8(),
      phase_deref_3())
  }

# ---------------------------------------------------------------------------
# 2. ConstantBag and ConstantInheritance (reusing ../../Verification/Examples)
# ---------------------------------------------------------------------------

# [impl->req~behavioral-snapshot-bridge~1]
def constant_bag_ids() -> Trace.Identities<3n, 4n>:
  Trace.Identities{
    f4_0(),
    VerifExamples.bag_head(),
    vec4(Maybe<&2, FinLib.At(4n)>, None{}, Some{f4_0()}, Some{f4_0()}, Some{f4_0()})
  }

# [impl->req~behavioral-snapshot-bridge~1]
def constant_bag_trace() -> Trace.LassoTrace<3n, 4n, 0n>:
  Snapshot.constant_trace(3n, 4n, VerifExamples.refs_bag(), VerifExamples.cand_bag())

# [impl->req~behavioral-snapshot-bridge~1]
def constant_inheritance_ids() -> Trace.Identities<6n, 4n>:
  Trace.Identities{
    f4_0(),
    VerifExamples.nested_head(),
    vec4(Maybe<&2, FinLib.At(4n)>, None{}, Some{f4_0()}, Some{f4_0()}, Some{f4_1()})
  }

# [impl->req~behavioral-snapshot-bridge~1]
def constant_inheritance_trace() -> Trace.LassoTrace<6n, 4n, 0n>:
  Snapshot.constant_trace(6n, 4n, VerifExamples.core_inheritance(), VerifExamples.cand_nested())

# ---------------------------------------------------------------------------
# 3. PastExamples and Lifetime parent-gap signals (100% Data-first)
# ---------------------------------------------------------------------------

# 3-slot lasso with loop = 2 (slot_at maps 0 -> 0, 1 -> 1, t >= 2 -> 2):
# represents every predicate over {0, 1, >=2} in PastExamples.lean exactly for all t : Nat.
def past_loop() -> FinLib.At(3n):
  f3_2()

def sig3_true() -> Lifetime.Sig(2n):
  vec3(Bool, True{}, True{}, True{})

def sig3_false() -> Lifetime.Sig(2n):
  vec3(Bool, False{}, False{}, False{})

def sig3_eq0() -> Lifetime.Sig(2n):
  vec3(Bool, True{}, False{}, False{})

def sig3_ne0() -> Lifetime.Sig(2n):
  vec3(Bool, False{}, True{}, True{})

def sig3_eq1() -> Lifetime.Sig(2n):
  vec3(Bool, False{}, True{}, False{})

def sig3_ne1() -> Lifetime.Sig(2n):
  vec3(Bool, True{}, False{}, True{})

def sig3_ge2() -> Lifetime.Sig(2n):
  vec3(Bool, False{}, False{}, True{})

# 4-slot parent-gap witness (loop = 0, last = 3n):
#   P(t) = (t % 4 != 2) = [True, True, False, True]
#   a(t) = (t % 4 != 3) = [True, True, True, False]
# Parent-bounded `always` at t=0 stops at the gap t=2 (True);
# naive global `always (P -> a)` inspects t=3 after rebirth and returns False.
# [utest->req~behavioral-formula-denotation~1]
def gap_parent_sig() -> Lifetime.Sig(3n):
  vec4(Bool, True{}, True{}, False{}, True{})

# [utest->req~behavioral-formula-denotation~1]
def gap_prop_sig() -> Lifetime.Sig(3n):
  vec4(Bool, True{}, True{}, True{}, False{})

# Single-state self-looping lasso matching Clafer.Behavioral.PastExamples.singleState:
# clock(1) == clock(2), yet nested previous(previous(True)) separates t=1 from t=2.
def sig1_true() -> Lifetime.Sig(0n):
  vec1(Bool, True{})

# [utest->req~behavioral-past-foundation~1]
def single_state_trace() -> Trace.LassoTrace<1n, 1n, 0n>:
  Trace.LassoTrace{
    Trace.Identities{
      f1_0(),
      vec1(FinLib.Vec(Bool, 1n), vec1(Bool, True{})),
      vec1(Maybe<&2, FinLib.At(1n)>, None{})
    },
    f1_0(),
    vec1(FinLib.Vec(Bool, 1n), vec1(Bool, True{})),
    vec1(FinLib.Vec(FinLib.Vec(FinLib.Vec(Bool, 1n), 1n), 1n),
      vec1(FinLib.Vec(FinLib.Vec(Bool, 1n), 1n),
        vec1(FinLib.Vec(Bool, 1n), vec1(Bool, False{}))))
  }
