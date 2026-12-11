import Base
import ../../../Common/Nat.bend as NatLib
import ../../../Common/Int.bend as IntLib
import ../../../Common/Fin.bend as FinLib
import ../../Core/Syntax.bend as Syntax
import ../../Core/MCS.bend as MCS
import ../../Core/Groups.bend as Groups
import ../../Verification/Semantics.bend as Semantics
import ../TracesLifetime/Trace.bend as Trace
import ../TracesLifetime/Snapshot.bend as Snapshot
import ../TracesLifetime/Lifetime.bend as Lifetime
import ../TracesLifetime/Examples.bend as TracesExamples
import ../FormulasIntegers/Environment.bend as Environment
import ../FormulasIntegers/Formula.bend as Formula
import ../FormulasIntegers/Integers.bend as Integers
import ../FormulasIntegers/Examples.bend as FormulaExamples
import ./References.bend as Refs
import ./Structural.bend as Structural
import ./Primitives.bend as Primitives
import ./Partial.bend as Partial

# Canonical finite behavioral observation witnesses mirroring:
#   Clafer/Behavioral/ReferenceObservationExamples.lean
#   Clafer/Behavioral/InheritedReferenceExamples.lean
#   Clafer/Behavioral/StructuralExamples.lean
#   Clafer/Behavioral/StructuralBindingExamples.lean
#   Clafer/Behavioral/ConcreteInheritanceExamples.lean
#   Clafer/Behavioral/PrimitiveExpressionExamples.lean
#   Clafer/Behavioral/PartialExamples.lean
#   Clafer/Behavioral/LetCaptureExamples.lean
#   Clafer/Behavioral/AnchorExamples.lean
# Does NOT import Candidate.bend so mutant-bundle verification stays independent.

# ---------------------------------------------------------------------------
# Small finite index, vector, and zero-matrix helpers (100% Data-first)
# ---------------------------------------------------------------------------

def f2_0() -> FinLib.At(2n):
  FinLib.ZeroIndex{}

def f2_1() -> FinLib.At(2n):
  FinLib.NextIndex{FinLib.ZeroIndex{}}

def f5_0() -> FinLib.At(5n):
  FinLib.ZeroIndex{}

def f5_1() -> FinLib.At(5n):
  FinLib.NextIndex{FinLib.ZeroIndex{}}

def f5_2() -> FinLib.At(5n):
  FinLib.NextIndex{FinLib.NextIndex{FinLib.ZeroIndex{}}}

def f5_3() -> FinLib.At(5n):
  FinLib.NextIndex{FinLib.NextIndex{FinLib.NextIndex{FinLib.ZeroIndex{}}}}

def f5_4() -> FinLib.At(5n):
  FinLib.NextIndex{FinLib.NextIndex{FinLib.NextIndex{FinLib.NextIndex{FinLib.ZeroIndex{}}}}}

def f6_5() -> FinLib.At(6n):
  FinLib.NextIndex{f5_4()}

def f7_0() -> FinLib.At(7n):
  FinLib.ZeroIndex{}

def f7_1() -> FinLib.At(7n):
  FinLib.NextIndex{FinLib.ZeroIndex{}}

def f7_2() -> FinLib.At(7n):
  FinLib.NextIndex{FinLib.NextIndex{FinLib.ZeroIndex{}}}

def f7_3() -> FinLib.At(7n):
  FinLib.NextIndex{FinLib.NextIndex{FinLib.NextIndex{FinLib.ZeroIndex{}}}}

def f7_4() -> FinLib.At(7n):
  FinLib.NextIndex{FinLib.NextIndex{FinLib.NextIndex{FinLib.NextIndex{FinLib.ZeroIndex{}}}}}

def f7_5() -> FinLib.At(7n):
  FinLib.NextIndex{FinLib.NextIndex{FinLib.NextIndex{FinLib.NextIndex{FinLib.NextIndex{FinLib.ZeroIndex{}}}}}}

def f7_6() -> FinLib.At(7n):
  FinLib.NextIndex{FinLib.NextIndex{FinLib.NextIndex{FinLib.NextIndex{FinLib.NextIndex{FinLib.NextIndex{FinLib.ZeroIndex{}}}}}}}

def vec5(-A: Data, +a: A, +b: A, +c: A, +d: A, +e: A) -> FinLib.Vec(A, 5n):
  FinLib.Cell{a, TracesExamples.vec4(A, b, c, d, e)}

def vec7(-A: Data, +a: A, +b: A, +c: A, +d: A, +e: A, +f: A, +g: A) -> FinLib.Vec(A, 7n):
  FinLib.Cell{a, FormulaExamples.vec6(A, b, c, d, e, f, g)}

def z4() -> FinLib.Vec(Bool, 4n):
  TracesExamples.vec4(Bool, False{}, False{}, False{}, False{})

def z5() -> FinLib.Vec(Bool, 5n):
  vec5(Bool, False{}, False{}, False{}, False{}, False{})

def z6() -> FinLib.Vec(Bool, 6n):
  FormulaExamples.vec6(Bool, False{}, False{}, False{}, False{}, False{}, False{})

def z7() -> FinLib.Vec(Bool, 7n):
  vec7(Bool, False{}, False{}, False{}, False{}, False{}, False{}, False{})

def mat0_5() -> FinLib.Vec(FinLib.Vec(Bool, 5n), 5n):
  vec5(FinLib.Vec(Bool, 5n), z5(), z5(), z5(), z5(), z5())

def mat0_6() -> FinLib.Vec(FinLib.Vec(Bool, 6n), 6n):
  FormulaExamples.vec6(FinLib.Vec(Bool, 6n), z6(), z6(), z6(), z6(), z6(), z6())

def mat0_7() -> FinLib.Vec(FinLib.Vec(Bool, 7n), 7n):
  vec7(FinLib.Vec(Bool, 7n), z7(), z7(), z7(), z7(), z7(), z7(), z7())

# ---------------------------------------------------------------------------
# 1. ReferenceObservationExamples: swapped assignments and finite integer refs
# ---------------------------------------------------------------------------

def swapped_deref_mat(+swap: Bool) -> FinLib.Vec(FinLib.Vec(Bool, 5n), 5n):
  match swap:
    case False{}:
      vec5(FinLib.Vec(Bool, 5n),
        z5(),
        vec5(Bool, False{}, False{}, False{}, True{}, False{}),
        vec5(Bool, False{}, False{}, False{}, False{}, True{}),
        z5(), z5())
    case True{}:
      vec5(FinLib.Vec(Bool, 5n),
        z5(),
        vec5(Bool, False{}, False{}, False{}, False{}, True{}),
        vec5(Bool, False{}, False{}, False{}, True{}, False{}),
        z5(), z5())

# Swapping the two head->target assignments preserves heads and target image
# while distinguishing the head-preserving assignment list.
# [utest->req~behavioral-snapshot-bridge~1]
# [utest->req~behavioral-reference-atoms~1]
def swapped_obs(+swap: Bool) -> Refs.ObsConfig<1n, 5n>:
  Refs.ObsConfig{
    f5_0(),
    Snapshot.all_true(5n),
    Groups.RelConfig{
      TracesExamples.vec1(FinLib.Vec(Bool, 5n), Snapshot.all_true(5n)),
      TracesExamples.vec1(FinLib.Vec(FinLib.Vec(Bool, 5n), 5n),
        vec5(FinLib.Vec(Bool, 5n),
          vec5(Bool, False{}, True{}, True{}, False{}, False{}),
          z5(), z5(), z5(), z5())),
      TracesExamples.vec1(FinLib.Vec(FinLib.Vec(Bool, 5n), 5n),
        swapped_deref_mat(swap))
    }
  }

def z_neg37() -> IntLib.Integer:
  IntLib.Negative{36n}

# Finite observation witness over integer target -37 (two heads, one target).
# [utest->req~behavioral-snapshot-bridge~1]
def int_refs_obs() -> Refs.ObsConfig<1n, 4n>:
  +row_t3: FinLib.Vec(Bool, 4n) =
    TracesExamples.vec4(Bool, False{}, False{}, False{}, True{})
  Refs.ObsConfig{
    TracesExamples.f4_0(),
    Snapshot.all_true(4n),
    Groups.RelConfig{
      TracesExamples.vec1(FinLib.Vec(Bool, 4n), Snapshot.all_true(4n)),
      TracesExamples.vec1(FinLib.Vec(FinLib.Vec(Bool, 4n), 4n),
        TracesExamples.vec4(FinLib.Vec(Bool, 4n),
          TracesExamples.vec4(Bool, False{}, True{}, True{}, False{}),
          z4(), z4(), z4())),
      TracesExamples.vec1(FinLib.Vec(FinLib.Vec(Bool, 4n), 4n),
        TracesExamples.vec4(FinLib.Vec(Bool, 4n), z4(), row_t3, row_t3, z4()))
    }
  }

def int_refs_tags() -> FinLib.Vec(Integers.IntTag, 4n):
  TracesExamples.vec4(Integers.IntTag,
    Integers.TNone{}, Integers.TNone{}, Integers.TNone{}, Integers.TInt{z_neg37()})

# ---------------------------------------------------------------------------
# 2. InheritedReferenceExamples: nearest owner and changing inherited target
# ---------------------------------------------------------------------------

# 5-declaration family:
#   0 = root, 1 = abstract bag->3, 2 extends 1 (basic), 3 = target, 4 extends 2 (set->3).
# [utest->req~behavioral-inherited-reference-observation~1]
def inh_family() -> MCS.Family<5n>:
  MCS.Family{
    f5_0(),
    vec5(Maybe<&2, FinLib.At(5n)>,
      None{}, None{}, Some{f5_0()}, Some{f5_0()}, Some{f5_0()}),
    vec5(MCS.ReferenceTo<5n>,
      MCS.RefBasic{}, MCS.RefBagTo{f5_3()}, MCS.RefBasic{}, MCS.RefBasic{}, MCS.RefSetTo{f5_3()}),
    vec5(Maybe<&2, FinLib.At(5n)>,
      None{}, None{}, Some{f5_1()}, None{}, Some{f5_2()}),
    vec5(Syntax.Origin,
      Syntax.SyntheticRoot{}, Syntax.User{}, Syntax.User{}, Syntax.User{}, Syntax.User{}),
    vec5(Bool, False{}, True{}, False{}, False{}, False{}),
    vec5(String, "Sing", "A", "B", "T", "C"),
    vec5(NatLib.Range,
      NatLib.unrestricted(), NatLib.unrestricted(), NatLib.unrestricted(),
      NatLib.unrestricted(), NatLib.unrestricted())
  }

def inh_heads_active(+active: Bool) -> FinLib.Vec(Bool, 5n):
  match active:
    case True{}: vec5(Bool, False{}, True{}, True{}, False{}, False{})
    case False{}: z5()

def inh_deref_mat(+t: Nat) -> FinLib.Vec(FinLib.Vec(Bool, 5n), 5n):
  match t:
    case 0n:
      +r3: FinLib.Vec(Bool, 5n) = vec5(Bool, False{}, False{}, False{}, True{}, False{})
      vec5(FinLib.Vec(Bool, 5n), z5(), r3, r3, z5(), z5())
    case 1n:
      +r4: FinLib.Vec(Bool, 5n) = vec5(Bool, False{}, False{}, False{}, False{}, True{})
      vec5(FinLib.Vec(Bool, 5n), z5(), r4, r4, z5(), z5())
    case _: mat0_5()

def inh_live_mask(+active: Bool) -> FinLib.Vec(Bool, 5n):
  match active:
    case True{}: Snapshot.all_true(5n)
    case False{}: vec5(Bool, True{}, False{}, False{}, True{}, True{})

# At t=0 heads {1,2} target 3; at t=1 they target 4; at t>=2 heads leave live state.
# [utest->req~behavioral-inherited-reference-observation~1]
def inh_state(+t: Nat) -> Refs.ObsConfig<5n, 5n>:
  +active: Bool = NatLib.is_lt(t, 2n)
  +h12: FinLib.Vec(Bool, 5n) = inh_heads_active(active)
  +h0: FinLib.Vec(Bool, 5n) = vec5(Bool, True{}, False{}, False{}, False{}, False{})
  +h34: FinLib.Vec(Bool, 5n) = vec5(Bool, False{}, False{}, False{}, True{}, True{})
  +lv: FinLib.Vec(Bool, 5n) = inh_live_mask(active)
  +c2: FinLib.Vec(FinLib.Vec(Bool, 5n), 5n) =
    vec5(FinLib.Vec(Bool, 5n), h12, z5(), z5(), z5(), z5())
  Refs.ObsConfig{
    f5_0(),
    lv,
    Groups.RelConfig{
      vec5(FinLib.Vec(Bool, 5n), h0, h12, h12, h34, h0),
      vec5(FinLib.Vec(FinLib.Vec(Bool, 5n), 5n), mat0_5(), mat0_5(), c2, mat0_5(), mat0_5()),
      vec5(FinLib.Vec(FinLib.Vec(Bool, 5n), 5n), mat0_5(), inh_deref_mat(t), mat0_5(), mat0_5(), mat0_5())
    }
  }

# ---------------------------------------------------------------------------
# 3. StructuralExamples & StructuralBindingExamples (8 decls, 7 objects, 2 slots)
# ---------------------------------------------------------------------------

def pick_parent3(+nested: Bool) -> Maybe<&2, FinLib.At(8n)>:
  match nested:
    case False{}: Some{TracesExamples.f8_1()}
    case True{}: Some{TracesExamples.f8_2()}

def pick_ref5(+redeclared: Bool) -> MCS.ReferenceTo<8n>:
  match redeclared:
    case False{}: MCS.RefBasic{}
    case True{}: MCS.RefBagTo{TracesExamples.f8_6()}

# Admitted S6 / nested-abstract / inherited-reference structural model.
# [utest->req~behavioral-structural-compatibility~1]
def struct_model(+nested: Bool, +redeclared: Bool) -> Structural.StructCore<8n>:
  Structural.StructCore{
    MCS.EffectiveCore{
      MCS.Family{
        TracesExamples.f8_0(),
        TracesExamples.vec8(Maybe<&2, FinLib.At(8n)>,
          None{}, None{}, Some{TracesExamples.f8_0()}, pick_parent3(nested),
          Some{TracesExamples.f8_2()}, Some{TracesExamples.f8_3()}, Some{TracesExamples.f8_0()}, None{}),
        TracesExamples.vec8(MCS.ReferenceTo<8n>,
          MCS.RefBasic{}, MCS.RefBasic{}, MCS.RefBasic{}, MCS.RefBasic{},
          MCS.RefBasic{}, pick_ref5(redeclared), MCS.RefBasic{}, MCS.RefBagTo{TracesExamples.f8_6()}),
        TracesExamples.vec8(Maybe<&2, FinLib.At(8n)>,
          None{}, None{}, Some{TracesExamples.f8_1()}, None{},
          Some{TracesExamples.f8_3()}, Some{TracesExamples.f8_7()}, None{}, None{}),
        TracesExamples.vec8(Syntax.Origin,
          Syntax.SyntheticRoot{}, Syntax.User{}, Syntax.User{}, Syntax.User{},
          Syntax.User{}, Syntax.User{}, Syntax.User{}, Syntax.User{}),
        TracesExamples.vec8(Bool, False{}, True{}, False{}, True{}, False{}, True{}, False{}, True{}),
        TracesExamples.vec8(String, "Sing", "Sys", "Sub", "Port", "p", "spd", "Val", "R"),
        TracesExamples.vec8(NatLib.Range,
          NatLib.unrestricted(), NatLib.unrestricted(), NatLib.unrestricted(), NatLib.unrestricted(),
          NatLib.unrestricted(), NatLib.unrestricted(), NatLib.unrestricted(), NatLib.unrestricted())
      },
      TracesExamples.vec8(Nat, 0n, 1n, 2n, 3n, 4n, 5n, 6n, 7n),
      TracesExamples.vec8(NatLib.Range,
        NatLib.unrestricted(), NatLib.exact_range(1n), NatLib.exact_range(1n),
        NatLib.exact_range(2n), NatLib.exact_range(2n),
        NatLib.unrestricted(), NatLib.unrestricted(), NatLib.unrestricted())
    },
    TracesExamples.vec8(Bool, False{}, True{}, False{}, True{}, False{}, False{}, False{}, True{})
  }

# Set-reference variant of struct_model(False, False) (rejects duplicate target in fiber).
# [utest->req~behavioral-structural-compatibility~1]
def struct_set_model() -> Structural.StructCore<8n>:
  Structural.StructCore{
    MCS.EffectiveCore{
      MCS.Family{
        TracesExamples.f8_0(),
        TracesExamples.vec8(Maybe<&2, FinLib.At(8n)>,
          None{}, None{}, Some{TracesExamples.f8_0()}, Some{TracesExamples.f8_1()},
          Some{TracesExamples.f8_2()}, Some{TracesExamples.f8_3()}, Some{TracesExamples.f8_0()}, None{}),
        TracesExamples.vec8(MCS.ReferenceTo<8n>,
          MCS.RefBasic{}, MCS.RefBasic{}, MCS.RefBasic{}, MCS.RefBasic{},
          MCS.RefBasic{}, MCS.RefBasic{}, MCS.RefBasic{}, MCS.RefSetTo{TracesExamples.f8_6()}),
        TracesExamples.vec8(Maybe<&2, FinLib.At(8n)>,
          None{}, None{}, Some{TracesExamples.f8_1()}, None{},
          Some{TracesExamples.f8_3()}, Some{TracesExamples.f8_7()}, None{}, None{}),
        TracesExamples.vec8(Syntax.Origin,
          Syntax.SyntheticRoot{}, Syntax.User{}, Syntax.User{}, Syntax.User{},
          Syntax.User{}, Syntax.User{}, Syntax.User{}, Syntax.User{}),
        TracesExamples.vec8(Bool, False{}, True{}, False{}, True{}, False{}, True{}, False{}, True{}),
        TracesExamples.vec8(String, "Sing", "Sys", "Sub", "Port", "p", "spd", "Val", "R"),
        TracesExamples.vec8(NatLib.Range,
          NatLib.unrestricted(), NatLib.unrestricted(), NatLib.unrestricted(), NatLib.unrestricted(),
          NatLib.unrestricted(), NatLib.unrestricted(), NatLib.unrestricted(), NatLib.unrestricted())
      },
      TracesExamples.vec8(Nat, 0n, 1n, 2n, 3n, 4n, 5n, 6n, 7n),
      TracesExamples.vec8(NatLib.Range,
        NatLib.unrestricted(), NatLib.exact_range(1n), NatLib.exact_range(1n),
        NatLib.exact_range(2n), NatLib.exact_range(2n),
        NatLib.unrestricted(), NatLib.unrestricted(), NatLib.unrestricted())
    },
    TracesExamples.vec8(Bool, False{}, True{}, False{}, True{}, False{}, False{}, False{}, True{})
  }

# Tightened group bound on p (1..1 instead of 2..2) rejecting two speed heads.
# [utest->req~behavioral-structural-compatibility~1]
def struct_too_small_group() -> Structural.StructCore<8n>:
  Structural.StructCore{
    MCS.EffectiveCore{
      MCS.Family{
        TracesExamples.f8_0(),
        TracesExamples.vec8(Maybe<&2, FinLib.At(8n)>,
          None{}, None{}, Some{TracesExamples.f8_0()}, Some{TracesExamples.f8_1()},
          Some{TracesExamples.f8_2()}, Some{TracesExamples.f8_3()}, Some{TracesExamples.f8_0()}, None{}),
        TracesExamples.vec8(MCS.ReferenceTo<8n>,
          MCS.RefBasic{}, MCS.RefBasic{}, MCS.RefBasic{}, MCS.RefBasic{},
          MCS.RefBasic{}, MCS.RefBasic{}, MCS.RefBasic{}, MCS.RefBagTo{TracesExamples.f8_6()}),
        TracesExamples.vec8(Maybe<&2, FinLib.At(8n)>,
          None{}, None{}, Some{TracesExamples.f8_1()}, None{},
          Some{TracesExamples.f8_3()}, Some{TracesExamples.f8_7()}, None{}, None{}),
        TracesExamples.vec8(Syntax.Origin,
          Syntax.SyntheticRoot{}, Syntax.User{}, Syntax.User{}, Syntax.User{},
          Syntax.User{}, Syntax.User{}, Syntax.User{}, Syntax.User{}),
        TracesExamples.vec8(Bool, False{}, True{}, False{}, True{}, False{}, True{}, False{}, True{}),
        TracesExamples.vec8(String, "Sing", "Sys", "Sub", "Port", "p", "spd", "Val", "R"),
        TracesExamples.vec8(NatLib.Range,
          NatLib.unrestricted(), NatLib.unrestricted(), NatLib.unrestricted(), NatLib.unrestricted(),
          NatLib.unrestricted(), NatLib.unrestricted(), NatLib.unrestricted(), NatLib.unrestricted())
      },
      TracesExamples.vec8(Nat, 0n, 1n, 2n, 3n, 4n, 5n, 6n, 7n),
      TracesExamples.vec8(NatLib.Range,
        NatLib.unrestricted(), NatLib.exact_range(1n), NatLib.exact_range(1n),
        NatLib.exact_range(2n), NatLib.exact_range(1n),
        NatLib.unrestricted(), NatLib.unrestricted(), NatLib.unrestricted())
    },
    TracesExamples.vec8(Bool, False{}, True{}, False{}, True{}, False{}, False{}, False{}, True{})
  }

def struct_ids() -> Trace.Identities<8n, 7n>:
  +h0: FinLib.Vec(Bool, 7n) = vec7(Bool, True{}, False{}, False{}, False{}, False{}, False{}, False{})
  +h1: FinLib.Vec(Bool, 7n) = vec7(Bool, False{}, True{}, False{}, False{}, False{}, False{}, False{})
  +h2: FinLib.Vec(Bool, 7n) = vec7(Bool, False{}, False{}, True{}, False{}, False{}, False{}, False{})
  +h34: FinLib.Vec(Bool, 7n) = vec7(Bool, False{}, False{}, False{}, True{}, True{}, False{}, False{})
  +h56: FinLib.Vec(Bool, 7n) = vec7(Bool, False{}, False{}, False{}, False{}, False{}, True{}, True{})
  Trace.Identities{
    f7_0(),
    TracesExamples.vec8(FinLib.Vec(Bool, 7n), h0, h1, h1, h2, h2, h34, h56, h34),
    vec7(Maybe<&2, FinLib.At(7n)>,
      None{}, Some{f7_0()}, Some{f7_1()}, Some{f7_2()}, Some{f7_2()}, Some{f7_0()}, Some{f7_0()})
  }

def struct_deref_mat_5() -> FinLib.Vec(FinLib.Vec(Bool, 7n), 7n):
  +r5: FinLib.Vec(Bool, 7n) = vec7(Bool, False{}, False{}, False{}, False{}, False{}, True{}, False{})
  vec7(FinLib.Vec(Bool, 7n), z7(), z7(), z7(), r5, r5, z7(), z7())

def struct_deref_mat_6() -> FinLib.Vec(FinLib.Vec(Bool, 7n), 7n):
  +r6: FinLib.Vec(Bool, 7n) = vec7(Bool, False{}, False{}, False{}, False{}, False{}, False{}, True{})
  vec7(FinLib.Vec(Bool, 7n), z7(), z7(), z7(), r6, r6, z7(), z7())

def pick_mat7(+redeclared: Bool, +m: FinLib.Vec(FinLib.Vec(Bool, 7n), 7n)) ->
    FinLib.Vec(FinLib.Vec(Bool, 7n), 7n):
  match redeclared:
    case False{}: mat0_7()
    case True{}: m

def struct_slot_derefs(+redeclared: Bool, +m: FinLib.Vec(FinLib.Vec(Bool, 7n), 7n)) ->
    FinLib.Vec(FinLib.Vec(FinLib.Vec(Bool, 7n), 7n), 8n):
  TracesExamples.vec8(FinLib.Vec(FinLib.Vec(Bool, 7n), 7n),
    mat0_7(), mat0_7(), mat0_7(), mat0_7(), mat0_7(), pick_mat7(redeclared, m), mat0_7(), m)

# 2-slot trace for StructuralExamples: heads {3,4} target 5 at slot 0 and 6 at slot 1.
# [utest->req~behavioral-structural-compatibility~1]
def struct_trace(+redeclared: Bool) -> Trace.LassoTrace<8n, 7n, 1n>:
  Trace.LassoTrace{
    struct_ids(),
    f2_0(),
    FormulaExamples.vec2(FinLib.Vec(Bool, 7n), Snapshot.all_true(7n), Snapshot.all_true(7n)),
    FormulaExamples.vec2(FinLib.Vec(FinLib.Vec(FinLib.Vec(Bool, 7n), 7n), 8n),
      struct_slot_derefs(redeclared, struct_deref_mat_5()),
      struct_slot_derefs(redeclared, struct_deref_mat_6()))
  }

# Conflicting redeclared reference witness: decl 5 maps {3,4}->6 while owner 7 maps {3,4}->5.
# [utest->req~behavioral-structural-compatibility~1]
# [utest->req~behavioral-reference-atoms~1]
def struct_conflicting() -> Trace.LassoTrace<8n, 7n, 1n>:
  +slot_dr: FinLib.Vec(FinLib.Vec(FinLib.Vec(Bool, 7n), 7n), 8n) =
    TracesExamples.vec8(FinLib.Vec(FinLib.Vec(Bool, 7n), 7n),
      mat0_7(), mat0_7(), mat0_7(), mat0_7(), mat0_7(),
      struct_deref_mat_6(), mat0_7(), struct_deref_mat_5())
  Trace.LassoTrace{
    struct_ids(),
    f2_0(),
    FormulaExamples.vec2(FinLib.Vec(Bool, 7n), Snapshot.all_true(7n), Snapshot.all_true(7n)),
    FormulaExamples.vec2(FinLib.Vec(FinLib.Vec(FinLib.Vec(Bool, 7n), 7n), 8n),
      slot_dr, slot_dr)
  }

# ---------------------------------------------------------------------------
# 4. ConcreteInheritanceExamples: concrete decl 2 extends concrete decl 1
# ---------------------------------------------------------------------------

# [utest->req~behavioral-structural-compatibility~1]
def concrete_inh_model() -> Structural.StructCore<3n>:
  Structural.StructCore{
    MCS.EffectiveCore{
      MCS.Family{
        TracesExamples.f3_0(),
        TracesExamples.vec3(Maybe<&2, FinLib.At(3n)>,
          None{}, Some{TracesExamples.f3_0()}, Some{TracesExamples.f3_0()}),
        TracesExamples.vec3(MCS.ReferenceTo<3n>,
          MCS.RefBasic{}, MCS.RefBasic{}, MCS.RefBasic{}),
        TracesExamples.vec3(Maybe<&2, FinLib.At(3n)>,
          None{}, None{}, Some{TracesExamples.f3_1()}),
        TracesExamples.vec3(Syntax.Origin,
          Syntax.SyntheticRoot{}, Syntax.User{}, Syntax.User{}),
        TracesExamples.vec3(Bool, False{}, False{}, False{}),
        TracesExamples.vec3(String, "Sing", "Base", "Sub"),
        TracesExamples.vec3(NatLib.Range,
          NatLib.unrestricted(), NatLib.unrestricted(), NatLib.unrestricted())
      },
      TracesExamples.vec3(Nat, 0n, 1n, 2n),
      TracesExamples.vec3(NatLib.Range,
        NatLib.unrestricted(), NatLib.unrestricted(), NatLib.unrestricted())
    },
    TracesExamples.vec3(Bool, False{}, False{}, False{})
  }

def concrete_inh_trace() -> Trace.LassoTrace<3n, 2n, 0n>:
  +m0: FinLib.Vec(FinLib.Vec(Bool, 2n), 2n) =
    FormulaExamples.vec2(FinLib.Vec(Bool, 2n),
      FormulaExamples.vec2(Bool, False{}, False{}),
      FormulaExamples.vec2(Bool, False{}, False{}))
  Trace.LassoTrace{
    Trace.Identities{
      f2_0(),
      TracesExamples.vec3(FinLib.Vec(Bool, 2n),
        FormulaExamples.vec2(Bool, True{}, False{}),
        FormulaExamples.vec2(Bool, False{}, True{}),
        FormulaExamples.vec2(Bool, False{}, True{})),
      FormulaExamples.vec2(Maybe<&2, FinLib.At(2n)>, None{}, Some{f2_0()})
    },
    TracesExamples.f1_0(),
    TracesExamples.vec1(FinLib.Vec(Bool, 2n), Snapshot.all_true(2n)),
    TracesExamples.vec1(FinLib.Vec(FinLib.Vec(FinLib.Vec(Bool, 2n), 2n), 3n),
      TracesExamples.vec3(FinLib.Vec(FinLib.Vec(Bool, 2n), 2n), m0, m0, m0))
  }

# ---------------------------------------------------------------------------
# 5. PrimitiveExpressionExamples: integer carrier with two bag reference heads
# ---------------------------------------------------------------------------

# 3 declarations: 0 = root, 1 = bag->2, 2 = primitive int.
# [utest->req~behavioral-reference-atoms~1]
# [utest->req~behavioral-structural-compatibility~1]
def prim_model() -> Structural.StructCore<3n>:
  Structural.StructCore{
    MCS.EffectiveCore{
      MCS.Family{
        TracesExamples.f3_0(),
        TracesExamples.vec3(Maybe<&2, FinLib.At(3n)>,
          None{}, Some{TracesExamples.f3_0()}, Some{TracesExamples.f3_0()}),
        TracesExamples.vec3(MCS.ReferenceTo<3n>,
          MCS.RefBasic{}, MCS.RefBagTo{TracesExamples.f3_2()}, MCS.RefBasic{}),
        TracesExamples.vec3(Maybe<&2, FinLib.At(3n)>, None{}, None{}, None{}),
        TracesExamples.vec3(Syntax.Origin,
          Syntax.SyntheticRoot{}, Syntax.User{}, Syntax.Primitive{Syntax.PInt{}}),
        TracesExamples.vec3(Bool, False{}, False{}, False{}),
        TracesExamples.vec3(String, "Sing", "r", "int"),
        TracesExamples.vec3(NatLib.Range,
          NatLib.unrestricted(), NatLib.unrestricted(), NatLib.unrestricted())
      },
      TracesExamples.vec3(Nat, 0n, 1n, 2n),
      TracesExamples.vec3(NatLib.Range,
        NatLib.unrestricted(), NatLib.unrestricted(), NatLib.unrestricted())
    },
    TracesExamples.vec3(Bool, False{}, False{}, False{})
  }

# 6-object pool: 0 = root, {1,2} = ref heads, 3 = int(3), 4 = int(5), 5 = int(0).
# Slot 0 (t=0): heads {1,2} -> obj 3 (value 3).
# Slot 1 (t>=1, loop=1): heads {1,2} -> obj 4 (value 5).
def prim_trace() -> Trace.LassoTrace<3n, 6n, 1n>:
  +r3: FinLib.Vec(Bool, 6n) = FormulaExamples.vec6(Bool, False{}, False{}, False{}, True{}, False{}, False{})
  +r4: FinLib.Vec(Bool, 6n) = FormulaExamples.vec6(Bool, False{}, False{}, False{}, False{}, True{}, False{})
  +dr0: FinLib.Vec(FinLib.Vec(FinLib.Vec(Bool, 6n), 6n), 3n) =
    TracesExamples.vec3(FinLib.Vec(FinLib.Vec(Bool, 6n), 6n),
      mat0_6(),
      FormulaExamples.vec6(FinLib.Vec(Bool, 6n), z6(), r3, r3, z6(), z6(), z6()),
      mat0_6())
  +dr1: FinLib.Vec(FinLib.Vec(FinLib.Vec(Bool, 6n), 6n), 3n) =
    TracesExamples.vec3(FinLib.Vec(FinLib.Vec(Bool, 6n), 6n),
      mat0_6(),
      FormulaExamples.vec6(FinLib.Vec(Bool, 6n), z6(), r4, r4, z6(), z6(), z6()),
      mat0_6())
  Trace.LassoTrace{
    Trace.Identities{
      FormulaExamples.f6_0(),
      TracesExamples.vec3(FinLib.Vec(Bool, 6n),
        FormulaExamples.vec6(Bool, True{}, False{}, False{}, False{}, False{}, False{}),
        FormulaExamples.vec6(Bool, False{}, True{}, True{}, False{}, False{}, False{}),
        FormulaExamples.vec6(Bool, False{}, False{}, False{}, True{}, True{}, True{})),
      FormulaExamples.vec6(Maybe<&2, FinLib.At(6n)>,
        None{}, Some{FormulaExamples.f6_0()}, Some{FormulaExamples.f6_0()},
        Some{FormulaExamples.f6_0()}, Some{FormulaExamples.f6_0()}, Some{FormulaExamples.f6_0()})
    },
    f2_1(),
    FormulaExamples.vec2(FinLib.Vec(Bool, 6n), Snapshot.all_true(6n), Snapshot.all_true(6n)),
    FormulaExamples.vec2(FinLib.Vec(FinLib.Vec(FinLib.Vec(Bool, 6n), 6n), 3n), dr0, dr1)
  }

def prim_tags() -> FinLib.Vec(Integers.IntTag, 6n):
  FormulaExamples.vec6(Integers.IntTag,
    Integers.TNone{}, Integers.TNone{}, Integers.TNone{},
    Integers.TInt{FormulaExamples.z_3()},
    Integers.TInt{FormulaExamples.z_5()},
    Integers.TInt{FormulaExamples.z_0()})

# PrimState derived from prim_trace at slot s:
#   sets[0] = current deref of head 1 ({3} at t=0, {4} at t=1)
#   sets[1] = head extent of decl 1 ({1, 2})
#   sets[2] = singleton {obj 5 (int 0)}
#   occ_lists[0] = [coerce(deref(h1)), coerce(deref(h2))]
# [utest->req~behavioral-reference-atoms~1]
def prim_state_at(+s: FinLib.At(2n)) -> Primitives.PrimState<6n>:
  +obs: Refs.ObsConfig<3n, 6n> =
    Refs.obs_of_slot(3n, 6n, 1n, Structural.struct_core(3n, prim_model()), prim_trace(), s)
  +rel: Groups.RelConfig<3n, 6n> = Refs.obs_rel(3n, 6n, obs)
  +d1_h1: FinLib.Vec(Bool, 6n) = Groups.deref_row(3n, 6n, rel, TracesExamples.f3_1(), FormulaExamples.f6_1())
  +d1_h2: FinLib.Vec(Bool, 6n) = Groups.deref_row(3n, 6n, rel, TracesExamples.f3_1(), FormulaExamples.f6_2())
  +v1: Maybe<&2, IntLib.Integer> = Integers.coerce_int_set(6n, prim_tags(), d1_h1)
  +v2: Maybe<&2, IntLib.Integer> = Integers.coerce_int_set(6n, prim_tags(), d1_h2)
  Primitives.PrimState{
    prim_tags(),
    [d1_h1, Groups.head_mask(3n, 6n, rel, TracesExamples.f3_1()),
     Integers.singleton_mask(6n, f6_5())],
    [[v1, v2]]
  }

def prim_obs_ctx() -> Formula.ObsCtx<3n, 6n, 1n>:
  Formula.ObsCtx{prim_trace(), Nil{}, Nil{}}

# Partial observation over prim_trace with one atom evaluated by Primitives.
def prim_atom_pctx(+mb: Maybe<&2, Bool>) -> Partial.PartCtx<3n, 6n, 1n>:
  Partial.PartCtx{
    prim_trace(),
    [FormulaExamples.vec2(Maybe<&2, Bool>, mb, mb)],
    Nil{}
  }

# ---------------------------------------------------------------------------
# 6. PartialExamples, LetCaptureExamples, and AnchorExamples fixtures
# ---------------------------------------------------------------------------

def dom4_some(+m: FinLib.Vec(Bool, 8n)) -> Partial.PartDomSig(8n, 3n):
  TracesExamples.vec4(Maybe<&2, FinLib.Vec(Bool, 8n)>, Some{m}, Some{m}, Some{m}, Some{m})

def dom4_none() -> Partial.PartDomSig(8n, 3n):
  TracesExamples.vec4(Maybe<&2, FinLib.Vec(Bool, 8n)>, None{}, None{}, None{}, None{})

def atom4_none() -> Partial.PartAtomSig(3n):
  TracesExamples.vec4(Maybe<&2, Bool>, None{}, None{}, None{}, None{})

# PartialExamples.missing: atom 0 is always None{}; domain 0 is Some{{5, 6}}.
# [utest->req~behavioral-reference-atoms~1]
def missing_pctx() -> Partial.PartCtx<4n, 8n, 3n>:
  Partial.PartCtx{
    TracesExamples.cycling(),
    [atom4_none()],
    [dom4_some(FormulaExamples.mask_obj_56())]
  }

# PartialExamples.beforeGap: atom 0 is Some{True{}} for t < 2 and None{} for t >= 2.
# [utest->req~behavioral-reference-atoms~1]
def before_gap_pctx() -> Partial.PartCtx<4n, 8n, 3n>:
  Partial.PartCtx{
    TracesExamples.cycling(),
    [TracesExamples.vec4(Maybe<&2, Bool>, Some{True{}}, Some{True{}}, None{}, None{})],
    [dom4_some(TracesExamples.z8())]
  }

# PartialExamples.missing with empty domain 0 = Some{∅}.
def missing_empty_dom_pctx() -> Partial.PartCtx<4n, 8n, 3n>:
  Partial.PartCtx{
    TracesExamples.cycling(),
    [atom4_none()],
    [dom4_some(TracesExamples.z8())]
  }

# PartialExamples.onlyZero: atom 0 is Some{True{}} at t = 0 and None{} at t > 0.
def only_zero_pctx() -> Partial.PartCtx<4n, 8n, 3n>:
  Partial.PartCtx{
    TracesExamples.cycling(),
    [TracesExamples.vec4(Maybe<&2, Bool>, Some{True{}}, None{}, None{}, None{})],
    [dom4_some(TracesExamples.z8())]
  }

# AnchorExamples.missing: both atom 0 and domain 0 are always None{}.
# [utest->req~behavioral-modifiers~1]
def anchor_missing_pctx() -> Partial.PartCtx<4n, 8n, 3n>:
  Partial.PartCtx{
    TracesExamples.cycling(),
    [atom4_none()],
    [dom4_none()]
  }

# AnchorExamples.onlyZero total context: atom 0 holds only at slot 0.
# [utest->req~behavioral-modifiers~1]
def only_zero_total_ctx() -> Formula.ObsCtx<4n, 8n, 3n>:
  Formula.ObsCtx{
    TracesExamples.cycling(),
    [TracesExamples.vec4(Bool, True{}, False{}, False{}, False{})],
    Nil{}
  }

# 3-slot root-only lasso (loop = 2: 0 -> 1 -> 2 -> 2 -> ...) where atom 0 holds iff t = 1.
# Mirrors FormulaExamples.eventAtOne on a persistent root without periodic repetition.
# [utest->req~behavioral-modifiers~1]
# [utest->req~behavioral-patterns~1]
def root_once_trace() -> Trace.LassoTrace<1n, 1n, 2n>:
  +m0: FinLib.Vec(FinLib.Vec(FinLib.Vec(Bool, 1n), 1n), 1n) =
    TracesExamples.vec1(FinLib.Vec(FinLib.Vec(Bool, 1n), 1n),
      TracesExamples.vec1(FinLib.Vec(Bool, 1n),
        TracesExamples.vec1(Bool, False{})))
  +live1: FinLib.Vec(Bool, 1n) = TracesExamples.vec1(Bool, True{})
  Trace.LassoTrace{
    Trace.Identities{
      TracesExamples.f1_0(),
      TracesExamples.vec1(FinLib.Vec(Bool, 1n), live1),
      TracesExamples.vec1(Maybe<&2, FinLib.At(1n)>, None{})
    },
    TracesExamples.f3_2(),
    TracesExamples.vec3(FinLib.Vec(Bool, 1n), live1, live1, live1),
    TracesExamples.vec3(FinLib.Vec(FinLib.Vec(FinLib.Vec(Bool, 1n), 1n), 1n), m0, m0, m0)
  }

def event_at_one_ctx() -> Formula.ObsCtx<1n, 1n, 2n>:
  Formula.ObsCtx{
    root_once_trace(),
    [TracesExamples.vec3(Bool, False{}, True{}, False{})],
    Nil{}
  }

def root_once_env() -> Environment.ListEnv<1n>:
  Environment.closed_list_env(1n, TracesExamples.f1_0())

# LetCaptureExamples.oldTarget = source.push {6} on cycling (this = 3, local 0 = {6}).
# [utest->req~behavioral-environments~1]
def old_target_env() -> Environment.ListEnv<8n>:
  Environment.push_list_env(8n, FormulaExamples.source_env(),
    Environment.singleton_mask(8n, TracesExamples.f8_6()))

def parent2_env() -> Environment.ListEnv<8n>:
  Environment.closed_list_env(8n, TracesExamples.f8_2())
