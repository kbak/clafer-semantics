import Base
import ../../../Common/Nat.bend as NatLib
import ../../../Common/Int.bend as IntLib
import ../../../Common/Fin.bend as FinLib
import ../../Core/Syntax.bend as Syntax
import ../../Core/MCS.bend as MCS
import ../../Core/Groups.bend as Groups
import ../TracesLifetime/Trace.bend as Trace
import ../TracesLifetime/Snapshot.bend as Snapshot
import ../TracesLifetime/Lifetime.bend as Lifetime
import ../TracesLifetime/Examples.bend as TracesExamples
import ../FormulasIntegers/Environment.bend as Environment
import ../FormulasIntegers/Formula.bend as Formula
import ../FormulasIntegers/Integers.bend as Integers
import ../FormulasIntegers/Examples.bend as FormulaExamples
import ../Observation/References.bend as Refs
import ../Observation/Structural.bend as Structural
import ../Observation/Primitives.bend as Primitives
import ../Observation/Partial.bend as Partial
import ../Observation/Examples.bend as ObsExamples
import ./Modifiers.bend as Modifiers
import ./Transitions.bend as Transitions
import ./Patterns.bend as Patterns
import ./Properties.bend as Properties
import ./AbstractMult.bend as AbstractMult

# Canonical finite behavioral pattern, modifier, transition, property,
# absent-reference, and abstract-multiplicity witnesses mirroring:
#   Clafer/Behavioral/ModifierExamples.lean
#   Clafer/Behavioral/ModifierBoundaryExamples.lean
#   Clafer/Behavioral/PropertyExamples.lean
#   Clafer/Behavioral/TransitionExamples.lean
#   Clafer/Behavioral/PatternExamples.lean
#   Clafer/Behavioral/AbsentReferenceExamples.lean
#   Clafer/Behavioral/AbstractMultiplicityExamples.lean
# Does NOT import Candidate.bend so mutant-bundle verification stays independent.

# ---------------------------------------------------------------------------
# Small finite index, vector, and matrix helpers (100% Data-first)
# ---------------------------------------------------------------------------

def f9_0() -> FinLib.At(9n):
  FinLib.ZeroIndex{}

def f9_1() -> FinLib.At(9n):
  FinLib.NextIndex{TracesExamples.f8_0()}

def f9_2() -> FinLib.At(9n):
  FinLib.NextIndex{TracesExamples.f8_1()}

def f9_3() -> FinLib.At(9n):
  FinLib.NextIndex{TracesExamples.f8_2()}

def f9_4() -> FinLib.At(9n):
  FinLib.NextIndex{TracesExamples.f8_3()}

def f9_5() -> FinLib.At(9n):
  FinLib.NextIndex{TracesExamples.f8_4()}

def f9_6() -> FinLib.At(9n):
  FinLib.NextIndex{TracesExamples.f8_5()}

def f9_7() -> FinLib.At(9n):
  FinLib.NextIndex{TracesExamples.f8_6()}

def f9_8() -> FinLib.At(9n):
  FinLib.NextIndex{TracesExamples.f8_7()}

def f11_0() -> FinLib.At(11n):
  FinLib.ZeroIndex{}

def f11_1() -> FinLib.At(11n):
  FinLib.NextIndex{FinLib.ZeroIndex{}}

def f11_2() -> FinLib.At(11n):
  FinLib.NextIndex{FinLib.NextIndex{FinLib.ZeroIndex{}}}

def vec9(-A: Data, +a0: A, +a1: A, +a2: A, +a3: A, +a4: A, +a5: A, +a6: A, +a7: A, +a8: A) ->
    FinLib.Vec(A, 9n):
  FinLib.Cell{a0, TracesExamples.vec8(A, a1, a2, a3, a4, a5, a6, a7, a8)}

def vec11(-A: Data, +a0: A, +a1: A, +a2: A, +a3: A, +a4: A, +a5: A, +a6: A, +a7: A, +a8: A,
    +a9: A, +a10: A) -> FinLib.Vec(A, 11n):
  FinLib.Cell{a0, FinLib.Cell{a1, vec9(A, a2, a3, a4, a5, a6, a7, a8, a9, a10)}}

def z9() -> FinLib.Vec(Bool, 9n):
  vec9(Bool, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{})

def mat0_9() -> FinLib.Vec(FinLib.Vec(Bool, 9n), 9n):
  vec9(FinLib.Vec(Bool, 9n), z9(), z9(), z9(), z9(), z9(), z9(), z9(), z9(), z9())

def z11() -> FinLib.Vec(Bool, 11n):
  vec11(Bool, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{},
    False{}, False{})

def mat0_11() -> FinLib.Vec(FinLib.Vec(Bool, 11n), 11n):
  vec11(FinLib.Vec(Bool, 11n), z11(), z11(), z11(), z11(), z11(), z11(), z11(), z11(), z11(),
    z11(), z11())

def r6_0() -> FinLib.Vec(Bool, 6n):
  FormulaExamples.vec6(Bool, True{}, False{}, False{}, False{}, False{}, False{})

def r9_6() -> FinLib.Vec(Bool, 9n):
  vec9(Bool, False{}, False{}, False{}, False{}, False{}, False{}, True{}, False{}, False{})

def r9_7() -> FinLib.Vec(Bool, 9n):
  vec9(Bool, False{}, False{}, False{}, False{}, False{}, False{}, False{}, True{}, False{})

def r9_8() -> FinLib.Vec(Bool, 9n):
  vec9(Bool, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, True{})

def r11_0() -> FinLib.Vec(Bool, 11n):
  vec11(Bool, True{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{},
    False{}, False{})

def z_4() -> IntLib.Integer:
  IntLib.Nonnegative{4n}

# ---------------------------------------------------------------------------
# 1. ModifierExamples: target swap, LassoExamples.cycle 3, and birthFixture
# ---------------------------------------------------------------------------

def pick_row_56(+is_6: Bool) -> FinLib.Vec(Bool, 8n):
  match is_6:
    case False{}: TracesExamples.row_target_5()
    case True{}: TracesExamples.row_target_6()

def swap_deref_slot(+t: Bool) -> FinLib.Vec(FinLib.Vec(FinLib.Vec(Bool, 8n), 8n), 4n):
  +d3: FinLib.Vec(Bool, 8n) = pick_row_56(t)
  +d4: FinLib.Vec(Bool, 8n) = pick_row_56(Bool.not(t))
  TracesExamples.vec4(FinLib.Vec(FinLib.Vec(Bool, 8n), 8n),
    TracesExamples.mat0_8(),
    TracesExamples.mat0_8(),
    TracesExamples.vec8(FinLib.Vec(Bool, 8n),
      TracesExamples.z8(), TracesExamples.z8(), TracesExamples.z8(), d3, d4,
      TracesExamples.z8(), TracesExamples.z8(), TracesExamples.z8()),
    TracesExamples.mat0_8())

# Target swap: preserves target image {5, 6} (finaltarget) while mutating heads 3, 4 (!finalref).
# [utest->req~behavioral-modifiers~1]
def mod_swap_trace() -> Trace.LassoTrace<4n, 8n, 1n>:
  Trace.LassoTrace{
    TracesExamples.pool(),
    ObsExamples.f2_1(),
    FormulaExamples.vec2(FinLib.Vec(Bool, 8n),
      TracesExamples.phase_live_0(), TracesExamples.phase_live_0()),
    FormulaExamples.vec2(FinLib.Vec(FinLib.Vec(FinLib.Vec(Bool, 8n), 8n), 4n),
      swap_deref_slot(False{}), swap_deref_slot(True{}))
  }

# LassoExamples.cycle 3: 4-slot trace with final self-loop (loop = 3).
# [utest->req~behavioral-modifiers~1]
# [utest->req~behavioral-patterns~1]
def lasso_cycle3() -> Trace.LassoTrace<4n, 8n, 3n>:
  Trace.LassoTrace{
    TracesExamples.pool(),
    TracesExamples.f4_3(),
    TracesExamples.vec4(FinLib.Vec(Bool, 8n),
      TracesExamples.phase_live_0(), TracesExamples.phase_live_1(),
      TracesExamples.phase_live_2(), TracesExamples.phase_live_3()),
    TracesExamples.vec4(FinLib.Vec(FinLib.Vec(FinLib.Vec(Bool, 8n), 8n), 4n),
      TracesExamples.phase_deref_0(), TracesExamples.mats0_4_8(),
      TracesExamples.mats0_4_8(), TracesExamples.phase_deref_3())
  }

def birth_live_1() -> FinLib.Vec(Bool, 8n):
  TracesExamples.vec8(Bool, True{}, False{}, False{}, False{}, False{}, True{}, True{}, False{})

def birth_live_2(+good: Bool) -> FinLib.Vec(Bool, 8n):
  match good:
    case True{}: TracesExamples.phase_live_0()
    case False{}: TracesExamples.phase_live_1()

def birth_deref_2(+good: Bool) -> FinLib.Vec(FinLib.Vec(FinLib.Vec(Bool, 8n), 8n), 4n):
  match good:
    case True{}: TracesExamples.phase_deref_0()
    case False{}: TracesExamples.mats0_4_8()

# ModifierExamples.birthFixture: parent 1 dies at t=1 and is reborn at t=2 (loop = 2).
# When good=True{}, children 3,4 appear at both births; when False{}, rebirth lacks children.
# [utest->req~behavioral-modifiers~1]
def birth_fixture(+good: Bool) -> Trace.LassoTrace<4n, 8n, 2n>:
  Trace.LassoTrace{
    TracesExamples.pool(),
    TracesExamples.f3_2(),
    TracesExamples.vec3(FinLib.Vec(Bool, 8n),
      TracesExamples.phase_live_0(), birth_live_1(), birth_live_2(good)),
    TracesExamples.vec3(FinLib.Vec(FinLib.Vec(FinLib.Vec(Bool, 8n), 8n), 4n),
      TracesExamples.phase_deref_0(), TracesExamples.mats0_4_8(), birth_deref_2(good))
  }

# ---------------------------------------------------------------------------
# 2. ModifierBoundaryExamples: inherited/declared finalref & finaltarget
# ---------------------------------------------------------------------------

def mb_ref_2(+inherited: Bool) -> MCS.ReferenceTo<5n>:
  match inherited:
    case True{}: MCS.RefBasic{}
    case False{}: MCS.RefBagTo{ObsExamples.f5_3()}

def mb_ref_4(+inherited: Bool) -> MCS.ReferenceTo<5n>:
  match inherited:
    case True{}: MCS.RefBagTo{ObsExamples.f5_3()}
    case False{}: MCS.RefBasic{}

# 5-decl boundary model: 0=root, 1=parent(group=3..3), 2=bag field(mult=3..3, super=4),
# 3=target, 4=abstract ref supertype.
# [utest->req~behavioral-modifiers~1]
def mb_model(+inherited: Bool) -> Structural.StructCore<5n>:
  Structural.StructCore{
    MCS.EffectiveCore{
      MCS.Family{
        ObsExamples.f5_0(),
        ObsExamples.vec5(Maybe<&2, FinLib.At(5n)>,
          None{}, Some{ObsExamples.f5_0()}, Some{ObsExamples.f5_1()}, Some{ObsExamples.f5_0()}, None{}),
        ObsExamples.vec5(MCS.ReferenceTo<5n>,
          MCS.RefBasic{}, MCS.RefBasic{}, mb_ref_2(inherited), MCS.RefBasic{}, mb_ref_4(inherited)),
        ObsExamples.vec5(Maybe<&2, FinLib.At(5n)>,
          None{}, None{}, Some{ObsExamples.f5_4()}, None{}, None{}),
        ObsExamples.vec5(Syntax.Origin,
          Syntax.SyntheticRoot{}, Syntax.User{}, Syntax.User{}, Syntax.User{}, Syntax.User{}),
        ObsExamples.vec5(Bool, False{}, False{}, False{}, False{}, True{}),
        ObsExamples.vec5(String, "Sing", "P", "r", "T", "R"),
        ObsExamples.vec5(NatLib.Range,
          NatLib.unrestricted(), NatLib.unrestricted(), NatLib.exact_range(3n),
          NatLib.unrestricted(), NatLib.unrestricted())
      },
      ObsExamples.vec5(Nat, 0n, 1n, 2n, 3n, 4n),
      ObsExamples.vec5(NatLib.Range,
        NatLib.unrestricted(), NatLib.exact_range(3n), NatLib.unrestricted(),
        NatLib.unrestricted(), NatLib.unrestricted())
    },
    ObsExamples.vec5(Bool, False{}, False{}, False{}, False{}, True{})
  }

def mb_pool() -> Trace.Identities<5n, 9n>:
  +h0: FinLib.Vec(Bool, 9n) = vec9(Bool, True{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{})
  +h1: FinLib.Vec(Bool, 9n) = vec9(Bool, False{}, True{}, False{}, False{}, False{}, False{}, False{}, False{}, False{})
  +h25: FinLib.Vec(Bool, 9n) = vec9(Bool, False{}, False{}, True{}, True{}, True{}, True{}, False{}, False{}, False{})
  +h68: FinLib.Vec(Bool, 9n) = vec9(Bool, False{}, False{}, False{}, False{}, False{}, False{}, True{}, True{}, True{})
  Trace.Identities{
    f9_0(),
    ObsExamples.vec5(FinLib.Vec(Bool, 9n), h0, h1, h25, h68, h25),
    vec9(Maybe<&2, FinLib.At(9n)>,
      None{}, Some{f9_0()}, Some{f9_1()}, Some{f9_1()}, Some{f9_1()},
      Some{f9_1()}, Some{f9_0()}, Some{f9_0()}, Some{f9_0()})
  }

type MBCase is Data:
  MBReplace{}
  MBLoseTarget{}
  MBAddTarget{}
  MBBag{}
  MBHeadGap{}
  MBParentGap{}

def mb_live_234() -> FinLib.Vec(Bool, 9n):
  vec9(Bool, True{}, True{}, True{}, True{}, True{}, False{}, True{}, True{}, True{})

def mb_live_345() -> FinLib.Vec(Bool, 9n):
  vec9(Bool, True{}, True{}, False{}, True{}, True{}, True{}, True{}, True{}, True{})

def mb_live_none() -> FinLib.Vec(Bool, 9n):
  vec9(Bool, True{}, False{}, False{}, False{}, False{}, False{}, True{}, True{}, True{})

def mb_mat(+r2: FinLib.Vec(Bool, 9n), +r3: FinLib.Vec(Bool, 9n),
    +r4: FinLib.Vec(Bool, 9n), +r5: FinLib.Vec(Bool, 9n)) -> FinLib.Vec(FinLib.Vec(Bool, 9n), 9n):
  vec9(FinLib.Vec(Bool, 9n), z9(), z9(), r2, r3, r4, r5, z9(), z9(), z9())

def mb_place_deref(+inherited: Bool, +m: FinLib.Vec(FinLib.Vec(Bool, 9n), 9n)) ->
    FinLib.Vec(FinLib.Vec(FinLib.Vec(Bool, 9n), 9n), 5n):
  match inherited:
    case True{}: ObsExamples.vec5(FinLib.Vec(FinLib.Vec(Bool, 9n), 9n), mat0_9(), mat0_9(), mat0_9(), mat0_9(), m)
    case False{}: ObsExamples.vec5(FinLib.Vec(FinLib.Vec(Bool, 9n), 9n), mat0_9(), mat0_9(), m, mat0_9(), mat0_9())

# ModifierBoundaryExamples.fixture (loop = 2, 3 slots).
# [utest->req~behavioral-modifiers~1]
def mb_fixture(+inherited: Bool, +c: MBCase) -> Trace.LassoTrace<5n, 9n, 2n>:
  match c:
    case MBReplace{}:
      +d0: FinLib.Vec(FinLib.Vec(FinLib.Vec(Bool, 9n), 9n), 5n) =
        mb_place_deref(inherited, mb_mat(r9_6(), r9_6(), r9_7(), z9()))
      +d1: FinLib.Vec(FinLib.Vec(FinLib.Vec(Bool, 9n), 9n), 5n) =
        mb_place_deref(inherited, mb_mat(z9(), r9_6(), r9_7(), r9_6()))
      Trace.LassoTrace{
        mb_pool(), TracesExamples.f3_2(),
        TracesExamples.vec3(FinLib.Vec(Bool, 9n), mb_live_234(), mb_live_345(), mb_live_345()),
        TracesExamples.vec3(FinLib.Vec(FinLib.Vec(FinLib.Vec(Bool, 9n), 9n), 5n), d0, d1, d1)
      }
    case MBLoseTarget{}:
      +d0: FinLib.Vec(FinLib.Vec(FinLib.Vec(Bool, 9n), 9n), 5n) =
        mb_place_deref(inherited, mb_mat(r9_6(), r9_7(), r9_7(), z9()))
      +d1: FinLib.Vec(FinLib.Vec(FinLib.Vec(Bool, 9n), 9n), 5n) =
        mb_place_deref(inherited, mb_mat(z9(), r9_7(), r9_7(), r9_7()))
      Trace.LassoTrace{
        mb_pool(), TracesExamples.f3_2(),
        TracesExamples.vec3(FinLib.Vec(Bool, 9n), mb_live_234(), mb_live_345(), mb_live_345()),
        TracesExamples.vec3(FinLib.Vec(FinLib.Vec(FinLib.Vec(Bool, 9n), 9n), 5n), d0, d1, d1)
      }
    case MBAddTarget{}:
      +d0: FinLib.Vec(FinLib.Vec(FinLib.Vec(Bool, 9n), 9n), 5n) =
        mb_place_deref(inherited, mb_mat(r9_7(), r9_6(), r9_7(), z9()))
      +d1: FinLib.Vec(FinLib.Vec(FinLib.Vec(Bool, 9n), 9n), 5n) =
        mb_place_deref(inherited, mb_mat(z9(), r9_6(), r9_7(), r9_8()))
      Trace.LassoTrace{
        mb_pool(), TracesExamples.f3_2(),
        TracesExamples.vec3(FinLib.Vec(Bool, 9n), mb_live_234(), mb_live_345(), mb_live_345()),
        TracesExamples.vec3(FinLib.Vec(FinLib.Vec(FinLib.Vec(Bool, 9n), 9n), 5n), d0, d1, d1)
      }
    case MBBag{}:
      +d0: FinLib.Vec(FinLib.Vec(FinLib.Vec(Bool, 9n), 9n), 5n) =
        mb_place_deref(inherited, mb_mat(r9_6(), r9_6(), r9_7(), z9()))
      +d1: FinLib.Vec(FinLib.Vec(FinLib.Vec(Bool, 9n), 9n), 5n) =
        mb_place_deref(inherited, mb_mat(r9_6(), r9_7(), r9_7(), z9()))
      Trace.LassoTrace{
        mb_pool(), TracesExamples.f3_2(),
        TracesExamples.vec3(FinLib.Vec(Bool, 9n), mb_live_234(), mb_live_234(), mb_live_234()),
        TracesExamples.vec3(FinLib.Vec(FinLib.Vec(FinLib.Vec(Bool, 9n), 9n), 5n), d0, d1, d1)
      }
    case MBHeadGap{}:
      +d0: FinLib.Vec(FinLib.Vec(FinLib.Vec(Bool, 9n), 9n), 5n) =
        mb_place_deref(inherited, mb_mat(r9_6(), r9_6(), r9_7(), z9()))
      +d1: FinLib.Vec(FinLib.Vec(FinLib.Vec(Bool, 9n), 9n), 5n) =
        mb_place_deref(inherited, mb_mat(z9(), r9_6(), r9_7(), r9_6()))
      +d2: FinLib.Vec(FinLib.Vec(FinLib.Vec(Bool, 9n), 9n), 5n) =
        mb_place_deref(inherited, mb_mat(r9_7(), r9_6(), r9_7(), z9()))
      Trace.LassoTrace{
        mb_pool(), TracesExamples.f3_2(),
        TracesExamples.vec3(FinLib.Vec(Bool, 9n), mb_live_234(), mb_live_345(), mb_live_234()),
        TracesExamples.vec3(FinLib.Vec(FinLib.Vec(FinLib.Vec(Bool, 9n), 9n), 5n), d0, d1, d2)
      }
    case MBParentGap{}:
      +d0: FinLib.Vec(FinLib.Vec(FinLib.Vec(Bool, 9n), 9n), 5n) =
        mb_place_deref(inherited, mb_mat(r9_6(), r9_6(), r9_7(), z9()))
      +d1: FinLib.Vec(FinLib.Vec(FinLib.Vec(Bool, 9n), 9n), 5n) =
        mb_place_deref(inherited, mat0_9())
      +d2: FinLib.Vec(FinLib.Vec(FinLib.Vec(Bool, 9n), 9n), 5n) =
        mb_place_deref(inherited, mb_mat(r9_7(), r9_7(), r9_8(), z9()))
      Trace.LassoTrace{
        mb_pool(), TracesExamples.f3_2(),
        TracesExamples.vec3(FinLib.Vec(Bool, 9n), mb_live_234(), mb_live_none(), mb_live_234()),
        TracesExamples.vec3(FinLib.Vec(FinLib.Vec(FinLib.Vec(Bool, 9n), 9n), 5n), d0, d1, d2)
      }

def mb_annotations(+inherited: Bool) -> FinLib.Vec(Modifiers.ModSet, 5n):
  match inherited:
    case True{}:
      +both: Modifiers.ModSet = Modifiers.ModSet{False{}, False{}, True{}, True{}}
      +emp: Modifiers.ModSet = Modifiers.mod_set_empty()
      ObsExamples.vec5(Modifiers.ModSet, emp, emp, emp, emp, both)
    case False{}:
      +both: Modifiers.ModSet = Modifiers.ModSet{False{}, False{}, True{}, True{}}
      +emp: Modifiers.ModSet = Modifiers.mod_set_empty()
      ObsExamples.vec5(Modifiers.ModSet, emp, emp, both, emp, emp)

def mb_bag_target_count_ow(+obs: Refs.ObsConfig<5n, 9n>, +tgt: FinLib.At(9n),
    +ow_res: Refs.OwnerResult<5n>) -> Nat:
  match ow_res:
    case Refs.NoOwner{}: 0n
    case Refs.FoundOwner{ow, _, _}:
      +lv: FinLib.Vec(Bool, 9n) = Refs.obs_live(5n, 9n, obs)
      +rel: Groups.RelConfig<5n, 9n> = Refs.obs_rel(5n, 9n, obs)
      +hd2: FinLib.Vec(Bool, 9n) = Groups.head_mask(5n, 9n, rel, ObsExamples.f5_2())
      +dr_ow: FinLib.Vec(FinLib.Vec(Bool, 9n), 9n) =
        FinLib.get(FinLib.Vec(FinLib.Vec(Bool, 9n), 9n), 5n, Groups.cfg_deref(5n, 9n, rel), ow)
      +t_live: Bool = FinLib.get(Bool, 9n, lv, tgt)
      FinLib.count_true(4n,
        TracesExamples.vec4(Bool,
          Bool.and(t_live, Bool.and(FinLib.get(Bool, 9n, lv, f9_2()),
            Bool.and(FinLib.get(Bool, 9n, hd2, f9_2()),
              FinLib.get(Bool, 9n, FinLib.get(FinLib.Vec(Bool, 9n), 9n, dr_ow, f9_2()), tgt)))),
          Bool.and(t_live, Bool.and(FinLib.get(Bool, 9n, lv, f9_3()),
            Bool.and(FinLib.get(Bool, 9n, hd2, f9_3()),
              FinLib.get(Bool, 9n, FinLib.get(FinLib.Vec(Bool, 9n), 9n, dr_ow, f9_3()), tgt)))),
          Bool.and(t_live, Bool.and(FinLib.get(Bool, 9n, lv, f9_4()),
            Bool.and(FinLib.get(Bool, 9n, hd2, f9_4()),
              FinLib.get(Bool, 9n, FinLib.get(FinLib.Vec(Bool, 9n), 9n, dr_ow, f9_4()), tgt)))),
          Bool.and(t_live, Bool.and(FinLib.get(Bool, 9n, lv, f9_5()),
            Bool.and(FinLib.get(Bool, 9n, hd2, f9_5()),
              FinLib.get(Bool, 9n, FinLib.get(FinLib.Vec(Bool, 9n), 9n, dr_ow, f9_5()), tgt))))))

def mb_bag_target_count_obs(+fam: MCS.Family<5n>, +obs: Refs.ObsConfig<5n, 9n>, +tgt: FinLib.At(9n)) -> Nat:
  mb_bag_target_count_ow(obs, tgt, Refs.lookup_owner(5n, fam, ObsExamples.f5_2()))

def mb_bag_target_count(+s: FinLib.At(3n), +tgt: FinLib.At(9n)) -> Nat:
  +core: MCS.EffectiveCore<5n> = Structural.struct_core(5n, mb_model(True{}))
  +fam: MCS.Family<5n> = MCS.core_family(5n, core)
  +obs: Refs.ObsConfig<5n, 9n> = Refs.obs_of_slot(5n, 9n, 2n, core, mb_fixture(True{}, MBBag{}), s)
  mb_bag_target_count_obs(fam, obs, tgt)

# ---------------------------------------------------------------------------
# 3. PropertyExamples: feasibility vs universality, nested sibling failure
# ---------------------------------------------------------------------------

# PropertyExamples.shifted: cycling shifted by +1 slot.
# [utest->req~behavioral-properties~1]
def shifted_cycling() -> Trace.LassoTrace<4n, 8n, 3n>:
  Trace.LassoTrace{
    TracesExamples.pool(),
    TracesExamples.f4_0(),
    TracesExamples.vec4(FinLib.Vec(Bool, 8n),
      TracesExamples.phase_live_1(), TracesExamples.phase_live_2(),
      TracesExamples.phase_live_3(), TracesExamples.phase_live_0()),
    TracesExamples.vec4(FinLib.Vec(FinLib.Vec(FinLib.Vec(Bool, 8n), 8n), 4n),
      TracesExamples.mats0_4_8(), TracesExamples.mats0_4_8(),
      TracesExamples.phase_deref_3(), TracesExamples.phase_deref_0())
  }

def prop_observes_pctx(+tr: Trace.LassoTrace<4n, 8n, 3n>) -> Partial.PartCtx<4n, 8n, 3n>:
  Partial.of_total_ctx(4n, 8n, 3n,
    Formula.ObsCtx{tr, [Formula.live_sig_of(4n, 8n, 3n, tr, TracesExamples.f8_3())], Nil{}})

# Behavioral model with two structurally valid traces: cycling and shifted_cycling.
# [utest->req~behavioral-properties~1]
def prop_model() -> Properties.BehModel<4n, 8n, 3n>:
  Properties.BehModel{
    TracesExamples.model(),
    [prop_observes_pctx(TracesExamples.cycling()), prop_observes_pctx(shifted_cycling())],
    Nil{}
  }

def prop_starts_present() -> Partial.PFormula:
  Partial.PInitially{Partial.PAtom{0n}}

# PropertyExamples.oneGoodInstance over cycling: dom_tbl[0] = {3}.
# [utest->req~behavioral-properties~1]
def one_good_instance_ctx() -> Formula.ObsCtx<4n, 8n, 3n>:
  +m3: FinLib.Vec(Bool, 8n) = Environment.singleton_mask(8n, TracesExamples.f8_3())
  Formula.ObsCtx{
    TracesExamples.cycling(),
    Nil{},
    [TracesExamples.vec4(FinLib.Vec(Bool, 8n), m3, m3, m3, m3)]
  }

# Nested-constraint sibling witness for Properties.constraint_holds_bool (CNested):
# sibling 3 is live at slot 0 (atom 0 = True), sibling 4 is live at slot 1 (atom 0 = False).
# [utest->req~behavioral-properties~1]
def nested_sibling_pctx() -> Partial.PartCtx<4n, 8n, 1n>:
  +lv0: FinLib.Vec(Bool, 8n) =
    TracesExamples.vec8(Bool, True{}, True{}, False{}, True{}, False{}, True{}, True{}, False{})
  +lv1: FinLib.Vec(Bool, 8n) =
    TracesExamples.vec8(Bool, True{}, True{}, False{}, False{}, True{}, True{}, True{}, False{})
  +dr0: FinLib.Vec(FinLib.Vec(FinLib.Vec(Bool, 8n), 8n), 4n) =
    TracesExamples.vec4(FinLib.Vec(FinLib.Vec(Bool, 8n), 8n),
      TracesExamples.mat0_8(), TracesExamples.mat0_8(),
      TracesExamples.vec8(FinLib.Vec(Bool, 8n),
        TracesExamples.z8(), TracesExamples.z8(), TracesExamples.z8(),
        TracesExamples.row_target_5(), TracesExamples.z8(),
        TracesExamples.z8(), TracesExamples.z8(), TracesExamples.z8()),
      TracesExamples.mat0_8())
  +dr1: FinLib.Vec(FinLib.Vec(FinLib.Vec(Bool, 8n), 8n), 4n) =
    TracesExamples.vec4(FinLib.Vec(FinLib.Vec(Bool, 8n), 8n),
      TracesExamples.mat0_8(), TracesExamples.mat0_8(),
      TracesExamples.vec8(FinLib.Vec(Bool, 8n),
        TracesExamples.z8(), TracesExamples.z8(), TracesExamples.z8(),
        TracesExamples.z8(), TracesExamples.row_target_5(),
        TracesExamples.z8(), TracesExamples.z8(), TracesExamples.z8()),
      TracesExamples.mat0_8())
  +tr: Trace.LassoTrace<4n, 8n, 1n> = Trace.LassoTrace{
    TracesExamples.pool(), ObsExamples.f2_1(),
    FormulaExamples.vec2(FinLib.Vec(Bool, 8n), lv0, lv1),
    FormulaExamples.vec2(FinLib.Vec(FinLib.Vec(FinLib.Vec(Bool, 8n), 8n), 4n), dr0, dr1)
  }
  Partial.of_total_ctx(4n, 8n, 1n,
    Formula.ObsCtx{tr, [FormulaExamples.vec2(Bool, True{}, False{})], Nil{}})

# ---------------------------------------------------------------------------
# 4. TransitionExamples: timed, missingMiddle, delayed, parentGap, liveSource
# ---------------------------------------------------------------------------

def tr_atom(+i: Nat) -> Formula.SourceFormula:
  Formula.FAtom{Formula.AInTable{i}}

def sig4_t0() -> Lifetime.Sig(3n):
  TracesExamples.vec4(Bool, True{}, False{}, False{}, False{})

def sig4_t1() -> Lifetime.Sig(3n):
  TracesExamples.vec4(Bool, False{}, True{}, False{}, False{})

def sig4_t2() -> Lifetime.Sig(3n):
  TracesExamples.vec4(Bool, False{}, False{}, True{}, False{})

def sig4_t3() -> Lifetime.Sig(3n):
  TracesExamples.vec4(Bool, False{}, False{}, False{}, True{})

def sig4_none() -> Lifetime.Sig(3n):
  TracesExamples.vec4(Bool, False{}, False{}, False{}, False{})

# [utest->req~behavioral-transition-sugar~1]
def tr_timed_ctx() -> Formula.ObsCtx<4n, 8n, 3n>:
  Formula.ObsCtx{
    TracesExamples.cycling(),
    [sig4_t0(), sig4_t1(), sig4_t2(), sig4_t3()],
    Nil{}
  }

# [utest->req~behavioral-transition-sugar~1]
def tr_missing_middle_ctx() -> Formula.ObsCtx<4n, 8n, 3n>:
  Formula.ObsCtx{
    TracesExamples.cycling(),
    [sig4_t0(), sig4_none(), sig4_t2(), sig4_t3()],
    Nil{}
  }

# [utest->req~behavioral-transition-sugar~1]
def tr_delayed_ctx() -> Formula.ObsCtx<4n, 8n, 3n>:
  Formula.ObsCtx{
    TracesExamples.cycling(),
    [TracesExamples.vec4(Bool, True{}, True{}, True{}, False{}),
     sig4_t0(), sig4_t3(), sig4_t3()],
    Nil{}
  }

# TransitionExamples.parentGap: cycling sampled at 2*t (alternates slot 0 and slot 2).
# [utest->req~behavioral-transition-sugar~1]
def tr_parent_gap_trace() -> Trace.LassoTrace<4n, 8n, 1n>:
  Trace.LassoTrace{
    TracesExamples.pool(),
    ObsExamples.f2_0(),
    FormulaExamples.vec2(FinLib.Vec(Bool, 8n),
      TracesExamples.phase_live_0(), TracesExamples.phase_live_2()),
    FormulaExamples.vec2(FinLib.Vec(FinLib.Vec(FinLib.Vec(Bool, 8n), 8n), 4n),
      TracesExamples.phase_deref_0(), TracesExamples.mats0_4_8())
  }

def tr_parent_gap_ctx() -> Formula.ObsCtx<4n, 8n, 1n>:
  Formula.ObsCtx{tr_parent_gap_trace(), Nil{}, Nil{}}

def tr_sequence() -> Transitions.Chain:
  Transitions.CLink{tr_atom(0n), None{}, Transitions.AImmediate{},
    Transitions.CLink{tr_atom(1n), Some{tr_atom(1n)}, Transitions.AImmediate{},
      Transitions.CStop{tr_atom(2n)}}}

def tr_guarded_eventual() -> Transitions.Chain:
  Transitions.CLink{tr_atom(0n), Some{tr_atom(1n)}, Transitions.AEventual{},
    Transitions.CStop{tr_atom(2n)}}

def tr_mixed_chain() -> Transitions.Chain:
  Transitions.CLink{tr_atom(0n), None{}, Transitions.AImmediate{},
    Transitions.CLink{tr_atom(1n), Some{tr_atom(1n)}, Transitions.AEventual{},
      Transitions.CStop{tr_atom(2n)}}}

def tr_live_atom() -> Formula.SourceFormula:
  Formula.FAtom{Formula.AIsLiveThis{}}

def tr_leave_live() -> Transitions.Chain:
  Transitions.CLink{tr_live_atom(), None{}, Transitions.AImmediate{},
    Transitions.CStop{FormulaExamples.f_error()}}

def tr_eventual_live() -> Transitions.Chain:
  Transitions.CLink{tr_live_atom(), None{}, Transitions.AEventual{},
    Transitions.CStop{FormulaExamples.f_error()}}

# ---------------------------------------------------------------------------
# 5. PatternExamples: 30-cell matrix, D2 regression witnesses, and boundaries
# ---------------------------------------------------------------------------

def pat_p() -> Formula.SourceFormula:
  Formula.FAtom{Formula.AInTable{0n}}

def pat_q() -> Formula.SourceFormula:
  Formula.FAtom{Formula.AInTable{1n}}

def pat_r() -> Formula.SourceFormula:
  Formula.FAtom{Formula.AInTable{2n}}

def pat_s() -> Formula.SourceFormula:
  Formula.FAtom{Formula.AInTable{3n}}

def pat_ctx(+sp: Lifetime.Sig(3n), +sq: Lifetime.Sig(3n),
    +sr: Lifetime.Sig(3n), +ss: Lifetime.Sig(3n)) -> Formula.ObsCtx<4n, 8n, 3n>:
  Formula.ObsCtx{lasso_cycle3(), [sp, sq, sr, ss], Nil{}}

def pat_kind_of(+row: Nat) -> Patterns.PatKind:
  match row:
    case 0n: Patterns.PNever{pat_p()}
    case 1n: Patterns.PSometime{pat_p()}
    case 2n: Patterns.PLOnce{pat_p()}
    case 3n: Patterns.PAlways{pat_p()}
    case 4n: Patterns.PPrecede{pat_s(), pat_p()}
    case _: Patterns.PFollow{pat_s(), pat_p()}

def pat_scope_of(+col: Nat) -> Patterns.Scope:
  match col:
    case 0n: Patterns.SSuffix{}
    case 1n: Patterns.SBefore{pat_r()}
    case 2n: Patterns.SAfter{pat_q()}
    case 3n: Patterns.SBetween{pat_q(), pat_r()}
    case _: Patterns.SAfterUntil{pat_q(), pat_r()}

# PatternExamples.matrix (rows 0..5, good in {True, False}).
# [utest->req~behavioral-patterns~1]
def pat_matrix_ctx(+row: Nat, +good: Bool) -> Formula.ObsCtx<4n, 8n, 3n>:
  match row good:
    case 0n True{}: pat_ctx(sig4_none(), sig4_t0(), sig4_t3(), sig4_none())
    case 0n False{}: pat_ctx(sig4_t1(), sig4_t0(), sig4_t3(), sig4_none())
    case 1n True{}: pat_ctx(sig4_t1(), sig4_t0(), sig4_t3(), sig4_none())
    case 1n False{}: pat_ctx(sig4_none(), sig4_t0(), sig4_t3(), sig4_none())
    case 2n True{}:
      pat_ctx(TracesExamples.vec4(Bool, False{}, True{}, True{}, False{}),
        sig4_t0(), sig4_t3(), sig4_none())
    case 2n False{}:
      pat_ctx(TracesExamples.vec4(Bool, True{}, False{}, True{}, False{}),
        sig4_t0(), sig4_t3(), sig4_none())
    case 3n True{}:
      pat_ctx(TracesExamples.vec4(Bool, True{}, True{}, True{}, True{}),
        sig4_t0(), sig4_t3(), sig4_none())
    case 3n False{}: pat_ctx(sig4_t1(), sig4_t0(), sig4_t3(), sig4_none())
    case 4n True{}: pat_ctx(sig4_t1(), sig4_t0(), sig4_t3(), sig4_t0())
    case 4n False{}: pat_ctx(sig4_t1(), sig4_t0(), sig4_t3(), sig4_t2())
    case _ True{}: pat_ctx(sig4_t1(), sig4_t0(), sig4_t3(), sig4_t2())
    case _ False{}: pat_ctx(sig4_t1(), sig4_t0(), sig4_t3(), sig4_none())

# D2 regression witness 1: PatternExamples.laterTrigger (= matrix 5 false).
# [utest->req~behavioral-patterns~1]
def later_trigger_ctx() -> Formula.ObsCtx<4n, 8n, 3n>:
  pat_matrix_ctx(5n, False{})

# D2 regression witness 2: PatternExamples.repeatedOpener.
# [utest->req~behavioral-patterns~1]
def repeated_opener_ctx() -> Formula.ObsCtx<4n, 8n, 3n>:
  pat_ctx(sig4_t1(),
    TracesExamples.vec4(Bool, True{}, False{}, True{}, False{}),
    sig4_none(), sig4_t3())

# Pattern scope boundary valuations matching PatternExamples.lean.
# [utest->req~behavioral-patterns~1]
def unfinished_ctx() -> Formula.ObsCtx<4n, 8n, 3n>:
  pat_ctx(sig4_none(), sig4_t0(), sig4_none(), sig4_none())

def at_close_ctx() -> Formula.ObsCtx<4n, 8n, 3n>:
  pat_ctx(sig4_t3(), sig4_t0(), sig4_t3(), sig4_none())

def at_open_ctx() -> Formula.ObsCtx<4n, 8n, 3n>:
  pat_ctx(sig4_t0(), sig4_t0(), sig4_t3(), sig4_none())

def simultaneous_ctx() -> Formula.ObsCtx<4n, 8n, 3n>:
  pat_ctx(sig4_none(), sig4_t0(), sig4_t0(), sig4_none())

def across_gap_ctx() -> Formula.ObsCtx<4n, 8n, 3n>:
  pat_ctx(TracesExamples.vec4(Bool, False{}, True{}, False{}, True{}),
    TracesExamples.vec4(Bool, True{}, False{}, False{}, True{}),
    sig4_none(), sig4_none())

def repeated_closer_ctx() -> Formula.ObsCtx<4n, 8n, 3n>:
  pat_ctx(sig4_t2(), sig4_t0(),
    TracesExamples.vec4(Bool, False{}, True{}, False{}, True{}),
    sig4_t2())

def attachment_openers_ctx() -> Formula.ObsCtx<4n, 8n, 3n>:
  pat_ctx(sig4_t3(),
    TracesExamples.vec4(Bool, True{}, False{}, True{}, False{}),
    sig4_none(), sig4_t0())

def attachment_openers_pctx() -> Partial.PartCtx<4n, 8n, 3n>:
  Partial.of_total_ctx(4n, 8n, 3n, attachment_openers_ctx())

# Partial-formula mirror of Patterns.pattern_expand(PPrecede{s, p}, SAfter{q}).
def p_after_precedence() -> Partial.PFormula:
  Partial.PImplies{
    Partial.PEventually{Partial.PAtom{1n}},
    Partial.PUntil{
      Partial.PNot{Partial.PAtom{1n}},
      Partial.PAnd{Partial.PAtom{1n},
        Partial.PWeakUntil{Partial.PNot{Partial.PAtom{0n}}, Partial.PAtom{3n}}}}}

# ---------------------------------------------------------------------------
# 6. AbsentReferenceExamples: outcomes A-E, hidden tuple, integer witness
# ---------------------------------------------------------------------------

def abs_live_base() -> FinLib.Vec(Bool, 8n):
  TracesExamples.vec8(Bool, True{}, True{}, False{}, True{}, False{}, True{}, True{}, False{})

def abs_live_slot1(+outcome: Nat) -> FinLib.Vec(Bool, 8n):
  match outcome:
    case 0n: abs_live_base()
    case 1n: TracesExamples.phase_live_1()
    case 2n: TracesExamples.vec8(Bool, True{}, True{}, False{}, False{}, True{}, True{}, True{}, False{})
    case 3n: birth_live_1()
    case _: abs_live_base()

def abs_deref_single_mat(+head_is_4: Bool, +row: FinLib.Vec(Bool, 8n)) ->
    FinLib.Vec(FinLib.Vec(Bool, 8n), 8n):
  match head_is_4:
    case False{}:
      TracesExamples.vec8(FinLib.Vec(Bool, 8n),
        TracesExamples.z8(), TracesExamples.z8(), TracesExamples.z8(), row, TracesExamples.z8(),
        TracesExamples.z8(), TracesExamples.z8(), TracesExamples.z8())
    case True{}:
      TracesExamples.vec8(FinLib.Vec(Bool, 8n),
        TracesExamples.z8(), TracesExamples.z8(), TracesExamples.z8(), TracesExamples.z8(), row,
        TracesExamples.z8(), TracesExamples.z8(), TracesExamples.z8())

def abs_deref_single(+head_is_4: Bool, +val_is_6: Bool) ->
    FinLib.Vec(FinLib.Vec(FinLib.Vec(Bool, 8n), 8n), 4n):
  +mat: FinLib.Vec(FinLib.Vec(Bool, 8n), 8n) = abs_deref_single_mat(head_is_4, pick_row_56(val_is_6))
  TracesExamples.vec4(FinLib.Vec(FinLib.Vec(Bool, 8n), 8n),
    TracesExamples.mat0_8(), TracesExamples.mat0_8(), mat, TracesExamples.mat0_8())

def abs_deref_slot1(+outcome: Nat) -> FinLib.Vec(FinLib.Vec(FinLib.Vec(Bool, 8n), 8n), 4n):
  match outcome:
    case 0n: abs_deref_single(False{}, False{})
    case 1n: TracesExamples.mats0_4_8()
    case 2n: abs_deref_single(True{}, False{})
    case 3n: TracesExamples.mats0_4_8()
    case _: abs_deref_single(False{}, True{})

# AbsentReferenceExamples.fixture (outcomes 0..4, loop = 1).
# [utest->req~behavioral-reference-atoms~1]
# [utest->req~behavioral-formula-denotation~1]
def absent_fixture(+outcome: Nat) -> Trace.LassoTrace<4n, 8n, 2n>:
  +d_base: FinLib.Vec(FinLib.Vec(FinLib.Vec(Bool, 8n), 8n), 4n) = abs_deref_single(False{}, False{})
  Trace.LassoTrace{
    TracesExamples.pool(),
    TracesExamples.f3_1(),
    TracesExamples.vec3(FinLib.Vec(Bool, 8n), abs_live_base(), abs_live_slot1(outcome), abs_live_base()),
    TracesExamples.vec3(FinLib.Vec(FinLib.Vec(FinLib.Vec(Bool, 8n), 8n), 4n),
      d_base, abs_deref_slot1(outcome), d_base)
  }

# AbsentReferenceExamples.afterParentGap: outcome 3 with slot 2 deref updated to 3 -> 6.
# [utest->req~behavioral-formula-denotation~1]
def absent_after_parent_gap() -> Trace.LassoTrace<4n, 8n, 2n>:
  Trace.LassoTrace{
    TracesExamples.pool(),
    TracesExamples.f3_1(),
    TracesExamples.vec3(FinLib.Vec(Bool, 8n), abs_live_base(), birth_live_1(), abs_live_base()),
    TracesExamples.vec3(FinLib.Vec(FinLib.Vec(FinLib.Vec(Bool, 8n), 8n), 4n),
      abs_deref_single(False{}, False{}), TracesExamples.mats0_4_8(), abs_deref_single(False{}, True{}))
  }

# AbsentReferenceExamples.hidden 3: adds a hidden deref tuple on absent head 3 at slot 1.
# [utest->req~behavioral-reference-atoms~1]
def absent_hidden_trace() -> Trace.LassoTrace<4n, 8n, 2n>:
  +d_base: FinLib.Vec(FinLib.Vec(FinLib.Vec(Bool, 8n), 8n), 4n) = abs_deref_single(False{}, False{})
  Trace.LassoTrace{
    TracesExamples.pool(),
    TracesExamples.f3_1(),
    TracesExamples.vec3(FinLib.Vec(Bool, 8n), abs_live_base(), TracesExamples.phase_live_1(), abs_live_base()),
    TracesExamples.vec3(FinLib.Vec(FinLib.Vec(FinLib.Vec(Bool, 8n), 8n), 4n), d_base, d_base, d_base)
  }

def absent_env() -> Environment.ListEnv<8n>:
  Environment.push_list_env(8n, FormulaExamples.source_env(),
    Environment.singleton_mask(8n, TracesExamples.f8_5()))

def absent_capture_env() -> Environment.ListEnv<8n>:
  Environment.push_list_env(8n, FormulaExamples.source_env(),
    Environment.singleton_mask(8n, TracesExamples.f8_3()))

def absent_value() -> Formula.SourceFormula:
  Formula.FAtom{Formula.ADomEq{Formula.DDerefOf{2n, Formula.DThisLive{}}, Formula.DLocal{0n}}}

def absent_other_value() -> Formula.SourceFormula:
  Formula.FAtom{Formula.ADomEq{
    Formula.DDerefOf{2n, Formula.DThisLive{}},
    Formula.DDiff{Formula.DDeclLive{3n}, Formula.DLocal{0n}}}}

def absent_present() -> Formula.SourceFormula:
  Formula.FAtom{Formula.AInhabited{Formula.DThisLive{}}}

def absent_transition() -> Formula.SourceFormula:
  Transitions.chain_expand(absent_present(),
    Transitions.CLink{absent_value(), None{}, Transitions.AImmediate{},
      Transitions.CStop{absent_value()}})

def absent_disabled_transition() -> Formula.SourceFormula:
  Transitions.chain_expand(absent_present(),
    Transitions.CLink{Formula.FNot{absent_value()}, None{}, Transitions.AImmediate{},
      Transitions.CStop{absent_value()}})

def absent_counter() -> Formula.SourceFormula:
  Formula.FAnd{
    Transitions.chain_expand(absent_present(),
      Transitions.CLink{absent_value(), None{}, Transitions.AImmediate{},
        Transitions.CStop{absent_other_value()}}),
    Transitions.chain_expand(absent_present(),
      Transitions.CLink{absent_other_value(), None{}, Transitions.AImmediate{},
        Transitions.CStop{absent_value()}})}

# AbsentReferenceExamples.IntegerWitness: constant value-3 trace on ObsExamples.prim_model().
# [utest->req~behavioral-reference-atoms~1]
# [utest->req~behavioral-formula-denotation~1]
def int_witness_trace() -> Trace.LassoTrace<3n, 6n, 0n>:
  +r3: FinLib.Vec(Bool, 6n) = FormulaExamples.vec6(Bool, False{}, False{}, False{}, True{}, False{}, False{})
  +dr0: FinLib.Vec(FinLib.Vec(FinLib.Vec(Bool, 6n), 6n), 3n) =
    TracesExamples.vec3(FinLib.Vec(FinLib.Vec(Bool, 6n), 6n),
      ObsExamples.mat0_6(),
      FormulaExamples.vec6(FinLib.Vec(Bool, 6n),
        ObsExamples.z6(), r3, r3, ObsExamples.z6(), ObsExamples.z6(), ObsExamples.z6()),
      ObsExamples.mat0_6())
  Trace.LassoTrace{
    Trace.trace_ids(3n, 6n, 1n, ObsExamples.prim_trace()),
    TracesExamples.f1_0(),
    TracesExamples.vec1(FinLib.Vec(Bool, 6n), Snapshot.all_true(6n)),
    TracesExamples.vec1(FinLib.Vec(FinLib.Vec(FinLib.Vec(Bool, 6n), 6n), 3n), dr0)
  }

def int_witness_tags() -> FinLib.Vec(Integers.IntTag, 6n):
  FormulaExamples.vec6(Integers.IntTag,
    Integers.TNone{}, Integers.TNone{}, Integers.TNone{},
    Integers.TInt{FormulaExamples.z_3()},
    Integers.TInt{z_4()},
    Integers.TInt{FormulaExamples.z_0()})

def int_witness_state() -> Primitives.PrimState<6n>:
  +obs: Refs.ObsConfig<3n, 6n> =
    Refs.obs_of_slot(3n, 6n, 0n, Structural.struct_core(3n, ObsExamples.prim_model()),
      int_witness_trace(), TracesExamples.f1_0())
  +rel: Groups.RelConfig<3n, 6n> = Refs.obs_rel(3n, 6n, obs)
  +d1_h1: FinLib.Vec(Bool, 6n) = Groups.deref_row(3n, 6n, rel, TracesExamples.f3_1(), FormulaExamples.f6_1())
  Primitives.PrimState{int_witness_tags(), [d1_h1], Nil{}}

# ---------------------------------------------------------------------------
# 7. AbstractMultiplicityExamples: parentless aggregate + nested Port
# ---------------------------------------------------------------------------

# 7-decl aggregate multiplicity model (Tools=1, Mid=2, Left=3, Right=4, LP=5, RP=6).
# Optimizer-zeroed 0..0 retained on decl 1 to test source projection override.
# [utest->req~abstract-multiplicity~1]
def abs_core_ex(+bound: Maybe<&2, NatLib.Range>) -> AbstractMult.AbsCore<7n>:
  AbstractMult.AbsCore{
    Structural.StructCore{
      MCS.EffectiveCore{
        MCS.Family{
          ObsExamples.f7_0(),
          ObsExamples.vec7(Maybe<&2, FinLib.At(7n)>,
            None{}, None{}, None{}, Some{ObsExamples.f7_5()}, Some{ObsExamples.f7_6()},
            Some{ObsExamples.f7_0()}, Some{ObsExamples.f7_0()}),
          ObsExamples.vec7(MCS.ReferenceTo<7n>,
            MCS.RefBasic{}, MCS.RefBagTo{ObsExamples.f7_0()}, MCS.RefBasic{},
            MCS.RefBasic{}, MCS.RefBasic{}, MCS.RefBasic{}, MCS.RefBasic{}),
          ObsExamples.vec7(Maybe<&2, FinLib.At(7n)>,
            None{}, None{}, Some{ObsExamples.f7_1()}, Some{ObsExamples.f7_2()},
            Some{ObsExamples.f7_1()}, None{}, None{}),
          ObsExamples.vec7(Syntax.Origin,
            Syntax.SyntheticRoot{}, Syntax.User{}, Syntax.User{}, Syntax.User{},
            Syntax.User{}, Syntax.User{}, Syntax.User{}),
          ObsExamples.vec7(Bool, False{}, True{}, True{}, False{}, False{}, False{}, False{}),
          ObsExamples.vec7(String, "Sing", "Tools", "Mid", "Left", "Right", "LP", "RP"),
          ObsExamples.vec7(NatLib.Range,
            NatLib.unrestricted(), NatLib.exact_range(0n), NatLib.unrestricted(),
            NatLib.exact_range(4n), NatLib.exact_range(4n),
            NatLib.unrestricted(), NatLib.unrestricted())
        },
        ObsExamples.vec7(Nat, 0n, 1n, 2n, 3n, 4n, 5n, 6n),
        ObsExamples.vec7(NatLib.Range,
          NatLib.unrestricted(), NatLib.unrestricted(), NatLib.unrestricted(),
          NatLib.unrestricted(), NatLib.unrestricted(),
          NatLib.unrestricted(), NatLib.unrestricted())
      },
      ObsExamples.vec7(Bool, False{}, True{}, True{}, False{}, False{}, False{}, False{})
    },
    ObsExamples.vec7(Maybe<&2, NatLib.Range>,
      None{}, bound, None{}, None{}, None{}, None{}, None{})
  }

def abs_source_ex(+bound: Maybe<&2, NatLib.Range>) -> AbstractMult.AbsCore<7n>:
  AbstractMult.source_abs_core(7n, abs_core_ex(bound))

def abs_pool() -> Trace.Identities<7n, 11n>:
  +h0: FinLib.Vec(Bool, 11n) = r11_0()
  +h1: FinLib.Vec(Bool, 11n) =
    vec11(Bool, False{}, False{}, False{}, True{}, True{}, True{}, True{}, True{}, True{}, True{}, True{})
  +h23: FinLib.Vec(Bool, 11n) =
    vec11(Bool, False{}, False{}, False{}, True{}, True{}, True{}, True{}, False{}, False{}, False{}, False{})
  +h4: FinLib.Vec(Bool, 11n) =
    vec11(Bool, False{}, False{}, False{}, False{}, False{}, False{}, False{}, True{}, True{}, True{}, True{})
  +h5: FinLib.Vec(Bool, 11n) =
    vec11(Bool, False{}, True{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{})
  +h6: FinLib.Vec(Bool, 11n) =
    vec11(Bool, False{}, False{}, True{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{})
  Trace.Identities{
    f11_0(),
    ObsExamples.vec7(FinLib.Vec(Bool, 11n), h0, h1, h23, h23, h4, h5, h6),
    vec11(Maybe<&2, FinLib.At(11n)>,
      None{}, Some{f11_0()}, Some{f11_0()},
      Some{f11_1()}, Some{f11_1()}, Some{f11_1()}, Some{f11_1()},
      Some{f11_2()}, Some{f11_2()}, Some{f11_2()}, Some{f11_2()})
  }

def abs_live_mask(+expanded: Bool) -> FinLib.Vec(Bool, 11n):
  match expanded:
    case False{}:
      vec11(Bool, True{}, True{}, False{}, True{}, True{}, True{}, True{},
        False{}, False{}, False{}, False{})
    case True{}: Snapshot.all_true(11n)

def abs_right_row(+expanded: Bool) -> FinLib.Vec(Bool, 11n):
  match expanded:
    case False{}: z11()
    case True{}: r11_0()

def abs_deref_slot(+expanded: Bool) -> FinLib.Vec(FinLib.Vec(FinLib.Vec(Bool, 11n), 11n), 7n):
  +right_row: FinLib.Vec(Bool, 11n) = abs_right_row(expanded)
  +m1: FinLib.Vec(FinLib.Vec(Bool, 11n), 11n) =
    vec11(FinLib.Vec(Bool, 11n), z11(), z11(), z11(),
      r11_0(), r11_0(), r11_0(), r11_0(),
      right_row, right_row, right_row, right_row)
  ObsExamples.vec7(FinLib.Vec(FinLib.Vec(Bool, 11n), 11n),
    mat0_11(), m1, mat0_11(), mat0_11(), mat0_11(), mat0_11(), mat0_11())

# Constant 1-slot trace over the 11-object pool (4 live heads when False, 8 when True).
# [utest->req~abstract-multiplicity~1]
def abs_const_trace(+expanded: Bool) -> Trace.LassoTrace<7n, 11n, 0n>:
  Trace.LassoTrace{
    abs_pool(),
    TracesExamples.f1_0(),
    TracesExamples.vec1(FinLib.Vec(Bool, 11n), abs_live_mask(expanded)),
    TracesExamples.vec1(FinLib.Vec(FinLib.Vec(FinLib.Vec(Bool, 11n), 11n), 7n),
      abs_deref_slot(expanded))
  }

# Expanding 2-slot trace matching trace (fun t => t != 0): 4 heads at t=0, 8 heads at t>=1.
# [utest->req~abstract-multiplicity~1]
def abs_expanding_trace() -> Trace.LassoTrace<7n, 11n, 1n>:
  Trace.LassoTrace{
    abs_pool(),
    ObsExamples.f2_1(),
    FormulaExamples.vec2(FinLib.Vec(Bool, 11n), abs_live_mask(False{}), abs_live_mask(True{})),
    FormulaExamples.vec2(FinLib.Vec(FinLib.Vec(FinLib.Vec(Bool, 11n), 11n), 7n),
      abs_deref_slot(False{}), abs_deref_slot(True{}))
  }

# Live 6-object snapshot trace for expanded=False (all 6 objects live, 4 Tools heads).
# [utest->req~abstract-multiplicity~1]
# [utest->req~behavioral-snapshot-bridge~1]
def abs_live_snap_4() -> Trace.LassoTrace<7n, 6n, 0n>:
  +h0: FinLib.Vec(Bool, 6n) = r6_0()
  +h123: FinLib.Vec(Bool, 6n) = FormulaExamples.vec6(Bool, False{}, False{}, True{}, True{}, True{}, True{})
  +h5: FinLib.Vec(Bool, 6n) = FormulaExamples.vec6(Bool, False{}, True{}, False{}, False{}, False{}, False{})
  +m1: FinLib.Vec(FinLib.Vec(Bool, 6n), 6n) =
    FormulaExamples.vec6(FinLib.Vec(Bool, 6n), ObsExamples.z6(), ObsExamples.z6(), r6_0(), r6_0(), r6_0(), r6_0())
  Trace.LassoTrace{
    Trace.Identities{
      FormulaExamples.f6_0(),
      ObsExamples.vec7(FinLib.Vec(Bool, 6n), h0, h123, h123, h123, ObsExamples.z6(), h5, ObsExamples.z6()),
      FormulaExamples.vec6(Maybe<&2, FinLib.At(6n)>,
        None{}, Some{FormulaExamples.f6_0()},
        Some{FormulaExamples.f6_1()}, Some{FormulaExamples.f6_1()},
        Some{FormulaExamples.f6_1()}, Some{FormulaExamples.f6_1()})
    },
    TracesExamples.f1_0(),
    TracesExamples.vec1(FinLib.Vec(Bool, 6n), Snapshot.all_true(6n)),
    TracesExamples.vec1(FinLib.Vec(FinLib.Vec(FinLib.Vec(Bool, 6n), 6n), 7n),
      ObsExamples.vec7(FinLib.Vec(FinLib.Vec(Bool, 6n), 6n),
        ObsExamples.mat0_6(), m1, ObsExamples.mat0_6(), ObsExamples.mat0_6(),
        ObsExamples.mat0_6(), ObsExamples.mat0_6(), ObsExamples.mat0_6()))
  }

# AbstractMultiplicityExamples.nestedCore: nested Port (decl 3) with authored exact range r.
# [utest->req~abstract-multiplicity~1]
def abs_nested_source(+r: NatLib.Range) -> AbstractMult.AbsCore<8n>:
  AbstractMult.source_abs_core(8n,
    AbstractMult.AbsCore{
      ObsExamples.struct_model(True{}, False{}),
      TracesExamples.vec8(Maybe<&2, NatLib.Range>,
        None{}, None{}, None{}, Some{r}, None{}, None{}, None{}, None{})
    })

def range_3_6() -> NatLib.Range:
  NatLib.Range{3n, NatLib.Finite{6n}}

def range_5_inf() -> NatLib.Range:
  NatLib.Range{5n, NatLib.Unbounded{}}
