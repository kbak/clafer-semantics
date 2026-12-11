import Base
import ../../Common/Nat.bend as NatLib
import ../../Common/Int.bend as IntLib
import ../../Common/Fin.bend as FinLib
import ../Core/Syntax.bend as Syntax
import ../Core/MCS.bend as MCS
import ../Core/Groups.bend as Groups
import ./Semantics.bend as Semantics
import ./Protocol.bend as Protocol
import ./Import.bend as Import

# Canonical finite witnesses mirroring:
#   Clafer/Verification/Examples.lean
#   Clafer/Verification/ImportExamples.lean
# Does NOT import Candidate.bend so mutant-bundle verification stays independent.

# ---------------------------------------------------------------------------
# Finite index, vector, mask, and matrix helpers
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

def f5_0() -> FinLib.At(5n):
  FinLib.ZeroIndex{}

def f6_0() -> FinLib.At(6n):
  FinLib.ZeroIndex{}

def f6_1() -> FinLib.At(6n):
  FinLib.NextIndex{FinLib.ZeroIndex{}}

def f6_2() -> FinLib.At(6n):
  FinLib.NextIndex{FinLib.NextIndex{FinLib.ZeroIndex{}}}

def f6_3() -> FinLib.At(6n):
  FinLib.NextIndex{FinLib.NextIndex{FinLib.NextIndex{FinLib.ZeroIndex{}}}}

def vec1(-A: Data, +a: A) -> FinLib.Vec(A, 1n):
  FinLib.Cell{a, FinLib.VNil{}}

def vec3(-A: Data, +a: A, +b: A, +c: A) -> FinLib.Vec(A, 3n):
  FinLib.Cell{a, FinLib.Cell{b, FinLib.Cell{c, FinLib.VNil{}}}}

def vec4(-A: Data, +a: A, +b: A, +c: A, +d: A) -> FinLib.Vec(A, 4n):
  FinLib.Cell{a, vec3(A, b, c, d)}

def vec5(-A: Data, +a: A, +b: A, +c: A, +d: A, +e: A) -> FinLib.Vec(A, 5n):
  FinLib.Cell{a, vec4(A, b, c, d, e)}

def vec6(-A: Data, +a: A, +b: A, +c: A, +d: A, +e: A, +f: A) -> FinLib.Vec(A, 6n):
  FinLib.Cell{a, vec5(A, b, c, d, e, f)}

def z1() -> FinLib.Vec(Bool, 1n):
  vec1(Bool, False{})

def z3() -> FinLib.Vec(Bool, 3n):
  vec3(Bool, False{}, False{}, False{})

def z4() -> FinLib.Vec(Bool, 4n):
  vec4(Bool, False{}, False{}, False{}, False{})

def z5() -> FinLib.Vec(Bool, 5n):
  vec5(Bool, False{}, False{}, False{}, False{}, False{})

def mat0_1() -> FinLib.Vec(FinLib.Vec(Bool, 1n), 1n):
  vec1(FinLib.Vec(Bool, 1n), z1())

def mat0_3() -> FinLib.Vec(FinLib.Vec(Bool, 3n), 3n):
  vec3(FinLib.Vec(Bool, 3n), z3(), z3(), z3())

def mat0_4() -> FinLib.Vec(FinLib.Vec(Bool, 4n), 4n):
  vec4(FinLib.Vec(Bool, 4n), z4(), z4(), z4(), z4())

def mat0_5() -> FinLib.Vec(FinLib.Vec(Bool, 5n), 5n):
  vec5(FinLib.Vec(Bool, 5n), z5(), z5(), z5(), z5(), z5())

def mats0_3(+nu: Nat, +m0: FinLib.Vec(FinLib.Vec(Bool, nu), nu)) ->
    FinLib.Vec(FinLib.Vec(FinLib.Vec(Bool, nu), nu), 3n):
  vec3(FinLib.Vec(FinLib.Vec(Bool, nu), nu), m0, m0, m0)

def mats0_6(+nu: Nat, +m0: FinLib.Vec(FinLib.Vec(Bool, nu), nu)) ->
    FinLib.Vec(FinLib.Vec(FinLib.Vec(Bool, nu), nu), 6n):
  vec6(FinLib.Vec(FinLib.Vec(Bool, nu), nu), m0, m0, m0, m0, m0, m0)

# ---------------------------------------------------------------------------
# 1. Reference family, certificate, bag/set/optional/group/overlap fixtures
# ---------------------------------------------------------------------------

def range_2_3() -> NatLib.Range:
  NatLib.Range{2n, NatLib.Finite{3n}}

def ref_mode_to_1(is_set: Bool) -> MCS.ReferenceTo<3n>:
  match is_set:
    case True{}: MCS.RefSetTo{f3_1()}
    case False{}: MCS.RefBagTo{f3_1()}

# Clafer.Verification.Examples.refs (3 decls: 0=Sing, 1=target, 2=ref -> 1).
# [impl->req~clafer-checker-witnesses~1]
def refs(+is_set: Bool, +bounds: NatLib.Range, +group: NatLib.Range) -> MCS.EffectiveCore<3n>:
  MCS.EffectiveCore{
    MCS.Family{
      f3_0(),
      vec3(Maybe<&2, FinLib.At(3n)>, None{}, Some{f3_0()}, Some{f3_0()}),
      vec3(MCS.ReferenceTo<3n>, MCS.RefBasic{}, MCS.RefBasic{}, ref_mode_to_1(is_set)),
      vec3(Maybe<&2, FinLib.At(3n)>, None{}, None{}, None{}),
      vec3(Syntax.Origin, Syntax.SyntheticRoot{}, Syntax.User{}, Syntax.User{}),
      vec3(Bool, False{}, False{}, False{}),
      vec3(String, "Sing", "repeated-name", "repeated-name"),
      vec3(NatLib.Range, NatLib.mandatory(), NatLib.mandatory(), bounds)
    },
    vec3(Nat, 0n, 1n, 2n),
    vec3(NatLib.Range, group, NatLib.unrestricted(), NatLib.unrestricted())
  }

def refs_bag() -> MCS.EffectiveCore<3n>:
  refs(False{}, range_2_3(), NatLib.unrestricted())

def refs_set() -> MCS.EffectiveCore<3n>:
  refs(True{}, range_2_3(), NatLib.unrestricted())

def refs_bag_optional() -> MCS.EffectiveCore<3n>:
  refs(False{}, NatLib.optional(), NatLib.unrestricted())

def refs_group_three() -> MCS.EffectiveCore<3n>:
  refs(False{}, NatLib.unrestricted(), NatLib.exact_range(3n))

def refs_group_two() -> MCS.EffectiveCore<3n>:
  refs(False{}, NatLib.unrestricted(), NatLib.exact_range(2n))

def refs_overlap() -> MCS.EffectiveCore<3n>:
  refs(False{}, NatLib.exact_range(2n), NatLib.exact_range(2n))

# Clafer.Verification.Examples.refCertificate.
# [impl->req~clafer-effective-core~1]
def ref_certificate() -> Protocol.CoreCertificate<3n>:
  Protocol.CoreCertificate{
    vec3(Nat, 0n, 1n, 1n),
    vec3(Nat, 0n, 0n, 0n),
    vec3(Bool, False{}, False{}, False{})
  }

def bag_head() -> FinLib.Vec(FinLib.Vec(Bool, 4n), 3n):
  vec3(FinLib.Vec(Bool, 4n),
    vec4(Bool, True{}, False{}, False{}, False{}),
    vec4(Bool, False{}, True{}, False{}, False{}),
    vec4(Bool, False{}, False{}, True{}, True{}))

def bag_contains() -> FinLib.Vec(FinLib.Vec(FinLib.Vec(Bool, 4n), 4n), 3n):
  vec3(FinLib.Vec(FinLib.Vec(Bool, 4n), 4n),
    mat0_4(),
    vec4(FinLib.Vec(Bool, 4n),
      vec4(Bool, False{}, True{}, False{}, False{}), z4(), z4(), z4()),
    vec4(FinLib.Vec(Bool, 4n),
      vec4(Bool, False{}, False{}, True{}, True{}), z4(), z4(), z4()))

def bag_deref() -> FinLib.Vec(FinLib.Vec(FinLib.Vec(Bool, 4n), 4n), 3n):
  vec3(FinLib.Vec(FinLib.Vec(Bool, 4n), 4n),
    mat0_4(),
    mat0_4(),
    vec4(FinLib.Vec(Bool, 4n),
      z4(), z4(),
      vec4(Bool, False{}, True{}, False{}, False{}),
      vec4(Bool, False{}, True{}, False{}, False{})))

# Clafer.Verification.Examples.bag: two distinct reference heads (u2, u3) -> same target u1.
# [impl->req~clafer-checker-witnesses~1]
def cand_bag() -> Semantics.FinCandidate<3n, 4n>:
  Semantics.FinCandidate{
    f4_0(),
    Groups.RelConfig{bag_head(), bag_contains(), bag_deref()}
  }

# Clafer.Verification.Examples.missingTarget: bag with empty deref.
# [impl->req~clafer-checker-witnesses~1]
def cand_missing_target() -> Semantics.FinCandidate<3n, 4n>:
  Semantics.FinCandidate{
    f4_0(),
    Groups.RelConfig{bag_head(), bag_contains(), mats0_3(4n, mat0_4())}
  }

# Clafer.Verification.Examples.overlapping: unrelated decls 1 and 2 share u1 (#87 violation).
# [impl->req~clafer-checker-witnesses~1]
def cand_overlapping() -> Semantics.FinCandidate<3n, 3n>:
  Semantics.FinCandidate{
    f3_0(),
    Groups.RelConfig{
      vec3(FinLib.Vec(Bool, 3n),
        vec3(Bool, True{}, False{}, False{}),
        vec3(Bool, False{}, True{}, False{}),
        vec3(Bool, False{}, True{}, True{})),
      vec3(FinLib.Vec(FinLib.Vec(Bool, 3n), 3n),
        mat0_3(),
        vec3(FinLib.Vec(Bool, 3n), vec3(Bool, False{}, True{}, False{}), z3(), z3()),
        vec3(FinLib.Vec(Bool, 3n), vec3(Bool, False{}, True{}, True{}), z3(), z3())),
      vec3(FinLib.Vec(FinLib.Vec(Bool, 3n), 3n),
        mat0_3(),
        mat0_3(),
        vec3(FinLib.Vec(Bool, 3n),
          z3(),
          vec3(Bool, False{}, True{}, False{}),
          vec3(Bool, False{}, True{}, False{})))
    }
  }

# ---------------------------------------------------------------------------
# 2. Inheritance, nesting, sibling/nested overlap, uncovered abstract, missing child
# ---------------------------------------------------------------------------

# Clafer.Verification.Examples.inheritance (6 decls: 0=Sing, 1..2=abstract, 3..4<2, 5 under 3).
# [impl->req~clafer-checker-witnesses~1]
def core_inheritance() -> MCS.EffectiveCore<6n>:
  MCS.EffectiveCore{
    MCS.Family{
      f6_0(),
      vec6(Maybe<&2, FinLib.At(6n)>,
        None{}, None{}, None{}, Some{f6_0()}, Some{f6_0()}, Some{f6_3()}),
      vec6(MCS.ReferenceTo<6n>,
        MCS.RefBasic{}, MCS.RefBasic{}, MCS.RefBasic{},
        MCS.RefBasic{}, MCS.RefBasic{}, MCS.RefBasic{}),
      vec6(Maybe<&2, FinLib.At(6n)>,
        None{}, None{}, Some{f6_1()}, Some{f6_2()}, Some{f6_2()}, None{}),
      vec6(Syntax.Origin,
        Syntax.SyntheticRoot{}, Syntax.User{}, Syntax.User{},
        Syntax.User{}, Syntax.User{}, Syntax.User{}),
      vec6(Bool, False{}, True{}, True{}, False{}, False{}, False{}),
      vec6(String, "Sing", "C", "C", "C", "C", "C"),
      vec6(NatLib.Range,
        NatLib.unrestricted(), NatLib.unrestricted(), NatLib.unrestricted(),
        NatLib.unrestricted(), NatLib.unrestricted(), NatLib.unrestricted())
    },
    vec6(Nat, 0n, 1n, 2n, 3n, 4n, 5n),
    vec6(NatLib.Range,
      NatLib.unrestricted(), NatLib.unrestricted(), NatLib.unrestricted(),
      NatLib.mandatory(), NatLib.unrestricted(), NatLib.unrestricted())
  }

def nested_head() -> FinLib.Vec(FinLib.Vec(Bool, 4n), 6n):
  vec6(FinLib.Vec(Bool, 4n),
    vec4(Bool, True{}, False{}, False{}, False{}),
    vec4(Bool, False{}, True{}, True{}, False{}),
    vec4(Bool, False{}, True{}, True{}, False{}),
    vec4(Bool, False{}, True{}, False{}, False{}),
    vec4(Bool, False{}, False{}, True{}, False{}),
    vec4(Bool, False{}, False{}, False{}, True{}))

def nested_contains() -> FinLib.Vec(FinLib.Vec(FinLib.Vec(Bool, 4n), 4n), 6n):
  vec6(FinLib.Vec(FinLib.Vec(Bool, 4n), 4n),
    mat0_4(),
    mat0_4(),
    mat0_4(),
    vec4(FinLib.Vec(Bool, 4n), vec4(Bool, False{}, True{}, False{}, False{}), z4(), z4(), z4()),
    vec4(FinLib.Vec(Bool, 4n), vec4(Bool, False{}, False{}, True{}, False{}), z4(), z4(), z4()),
    vec4(FinLib.Vec(Bool, 4n), z4(), vec4(Bool, False{}, False{}, False{}, True{}), z4(), z4()))

# Clafer.Verification.Examples.nested.
# [impl->req~clafer-checker-witnesses~1]
def cand_nested() -> Semantics.FinCandidate<6n, 4n>:
  Semantics.FinCandidate{
    f4_0(),
    Groups.RelConfig{nested_head(), nested_contains(), mats0_6(4n, mat0_4())}
  }

# Clafer.Verification.Examples.siblingOverlap: d=3 and d=4 share u1.
# [impl->req~clafer-checker-witnesses~1]
def cand_sibling_overlap() -> Semantics.FinCandidate<6n, 4n>:
  Semantics.FinCandidate{
    f4_0(),
    Groups.RelConfig{
      vec6(FinLib.Vec(Bool, 4n),
        vec4(Bool, True{}, False{}, False{}, False{}),
        vec4(Bool, False{}, True{}, True{}, False{}),
        vec4(Bool, False{}, True{}, True{}, False{}),
        vec4(Bool, False{}, True{}, False{}, False{}),
        vec4(Bool, False{}, True{}, True{}, False{}),
        vec4(Bool, False{}, False{}, False{}, True{})),
      vec6(FinLib.Vec(FinLib.Vec(Bool, 4n), 4n),
        mat0_4(),
        mat0_4(),
        mat0_4(),
        vec4(FinLib.Vec(Bool, 4n), vec4(Bool, False{}, True{}, False{}, False{}), z4(), z4(), z4()),
        vec4(FinLib.Vec(Bool, 4n), vec4(Bool, False{}, True{}, True{}, False{}), z4(), z4(), z4()),
        vec4(FinLib.Vec(Bool, 4n), z4(), vec4(Bool, False{}, False{}, False{}, True{}), z4(), z4())),
      mats0_6(4n, mat0_4())
    }
  }

# Clafer.Verification.Examples.nestedOverlap: nested field d=5 shares owner u1 with d=3.
# [impl->req~clafer-checker-witnesses~1]
def cand_nested_overlap() -> Semantics.FinCandidate<6n, 3n>:
  Semantics.FinCandidate{
    f3_0(),
    Groups.RelConfig{
      vec6(FinLib.Vec(Bool, 3n),
        vec3(Bool, True{}, False{}, False{}),
        vec3(Bool, False{}, True{}, True{}),
        vec3(Bool, False{}, True{}, True{}),
        vec3(Bool, False{}, True{}, False{}),
        vec3(Bool, False{}, False{}, True{}),
        vec3(Bool, False{}, True{}, False{})),
      vec6(FinLib.Vec(FinLib.Vec(Bool, 3n), 3n),
        mat0_3(),
        mat0_3(),
        mat0_3(),
        vec3(FinLib.Vec(Bool, 3n), vec3(Bool, False{}, True{}, False{}), z3(), z3()),
        vec3(FinLib.Vec(Bool, 3n), vec3(Bool, False{}, False{}, True{}), z3(), z3()),
        vec3(FinLib.Vec(Bool, 3n), z3(), vec3(Bool, False{}, True{}, False{}), z3())),
      mats0_6(3n, mat0_3())
    }
  }

# Clafer.Verification.Examples.uncovered: u3 in abstract d=1 with no subtype cover.
# [impl->req~clafer-checker-witnesses~1]
def cand_uncovered() -> Semantics.FinCandidate<6n, 4n>:
  Semantics.FinCandidate{
    f4_0(),
    Groups.RelConfig{
      vec6(FinLib.Vec(Bool, 4n),
        vec4(Bool, True{}, False{}, False{}, False{}),
        vec4(Bool, False{}, True{}, True{}, True{}),
        vec4(Bool, False{}, True{}, True{}, False{}),
        vec4(Bool, False{}, True{}, False{}, False{}),
        vec4(Bool, False{}, False{}, True{}, False{}),
        vec4(Bool, False{}, False{}, False{}, True{})),
      nested_contains(),
      mats0_6(4n, mat0_4())
    }
  }

# Clafer.Verification.Examples.missingChild: d=3 has group=mandatory but zero realized d=5 children.
# [impl->req~clafer-checker-witnesses~1]
def cand_missing_child() -> Semantics.FinCandidate<6n, 3n>:
  Semantics.FinCandidate{
    f3_0(),
    Groups.RelConfig{
      vec6(FinLib.Vec(Bool, 3n),
        vec3(Bool, True{}, False{}, False{}),
        vec3(Bool, False{}, True{}, True{}),
        vec3(Bool, False{}, True{}, True{}),
        vec3(Bool, False{}, True{}, False{}),
        vec3(Bool, False{}, False{}, True{}),
        z3()),
      vec6(FinLib.Vec(FinLib.Vec(Bool, 3n), 3n),
        mat0_3(),
        mat0_3(),
        mat0_3(),
        vec3(FinLib.Vec(Bool, 3n), vec3(Bool, False{}, True{}, False{}), z3(), z3()),
        vec3(FinLib.Vec(Bool, 3n), vec3(Bool, False{}, False{}, True{}), z3(), z3()),
        mat0_3()),
      mats0_6(3n, mat0_3())
    }
  }

# ---------------------------------------------------------------------------
# 3. Cyclic references, two-parent shared target, unused abstract chain
# ---------------------------------------------------------------------------

# Clafer.Verification.Examples.cyclic (1 -> bag 2, 2 -> bag 1).
# [impl->req~clafer-checker-witnesses~1]
def core_cyclic() -> MCS.EffectiveCore<3n>:
  MCS.EffectiveCore{
    MCS.Family{
      f3_0(),
      vec3(Maybe<&2, FinLib.At(3n)>, None{}, Some{f3_0()}, Some{f3_1()}),
      vec3(MCS.ReferenceTo<3n>, MCS.RefBasic{}, MCS.RefBagTo{f3_2()}, MCS.RefBagTo{f3_1()}),
      vec3(Maybe<&2, FinLib.At(3n)>, None{}, None{}, None{}),
      vec3(Syntax.Origin, Syntax.SyntheticRoot{}, Syntax.User{}, Syntax.User{}),
      vec3(Bool, False{}, False{}, False{}),
      vec3(String, "Sing", "R", "R"),
      vec3(NatLib.Range, NatLib.mandatory(), NatLib.mandatory(), NatLib.mandatory())
    },
    vec3(Nat, 0n, 1n, 2n),
    vec3(NatLib.Range, NatLib.unrestricted(), NatLib.unrestricted(), NatLib.unrestricted())
  }

# Clafer.Verification.Examples.cycle.
# [impl->req~clafer-checker-witnesses~1]
def cand_cycle() -> Semantics.FinCandidate<3n, 3n>:
  Semantics.FinCandidate{
    f3_0(),
    Groups.RelConfig{
      vec3(FinLib.Vec(Bool, 3n),
        vec3(Bool, True{}, False{}, False{}),
        vec3(Bool, False{}, True{}, False{}),
        vec3(Bool, False{}, False{}, True{})),
      vec3(FinLib.Vec(FinLib.Vec(Bool, 3n), 3n),
        mat0_3(),
        vec3(FinLib.Vec(Bool, 3n), vec3(Bool, False{}, True{}, False{}), z3(), z3()),
        vec3(FinLib.Vec(Bool, 3n), z3(), vec3(Bool, False{}, False{}, True{}), z3())),
      vec3(FinLib.Vec(FinLib.Vec(Bool, 3n), 3n),
        mat0_3(),
        vec3(FinLib.Vec(Bool, 3n), z3(), vec3(Bool, False{}, False{}, True{}), z3()),
        vec3(FinLib.Vec(Bool, 3n), z3(), z3(), vec3(Bool, False{}, True{}, False{})))
    }
  }

# Clafer.Verification.Examples.twoParents (d=1 has card 2..2, d=2 under d=1 is set -> 1).
# [impl->req~clafer-checker-witnesses~1]
def core_two_parents() -> MCS.EffectiveCore<3n>:
  MCS.EffectiveCore{
    MCS.Family{
      f3_0(),
      vec3(Maybe<&2, FinLib.At(3n)>, None{}, Some{f3_0()}, Some{f3_1()}),
      vec3(MCS.ReferenceTo<3n>, MCS.RefBasic{}, MCS.RefBasic{}, MCS.RefSetTo{f3_1()}),
      vec3(Maybe<&2, FinLib.At(3n)>, None{}, None{}, None{}),
      vec3(Syntax.Origin, Syntax.SyntheticRoot{}, Syntax.User{}, Syntax.User{}),
      vec3(Bool, False{}, False{}, False{}),
      vec3(String, "Sing", "repeated-name", "repeated-name"),
      vec3(NatLib.Range, NatLib.mandatory(), NatLib.exact_range(2n), NatLib.mandatory())
    },
    vec3(Nat, 0n, 1n, 2n),
    vec3(NatLib.Range, NatLib.unrestricted(), NatLib.unrestricted(), NatLib.unrestricted())
  }

def two_parents_head() -> FinLib.Vec(FinLib.Vec(Bool, 5n), 3n):
  vec3(FinLib.Vec(Bool, 5n),
    vec5(Bool, True{}, False{}, False{}, False{}, False{}),
    vec5(Bool, False{}, True{}, True{}, False{}, False{}),
    vec5(Bool, False{}, False{}, False{}, True{}, True{}))

def shared_contains() -> FinLib.Vec(FinLib.Vec(FinLib.Vec(Bool, 5n), 5n), 3n):
  vec3(FinLib.Vec(FinLib.Vec(Bool, 5n), 5n),
    mat0_5(),
    vec5(FinLib.Vec(Bool, 5n),
      vec5(Bool, False{}, True{}, True{}, False{}, False{}), z5(), z5(), z5(), z5()),
    vec5(FinLib.Vec(Bool, 5n),
      z5(),
      vec5(Bool, False{}, False{}, False{}, True{}, False{}),
      vec5(Bool, False{}, False{}, False{}, False{}, True{}),
      z5(), z5()))

def shared_deref() -> FinLib.Vec(FinLib.Vec(FinLib.Vec(Bool, 5n), 5n), 3n):
  vec3(FinLib.Vec(FinLib.Vec(Bool, 5n), 5n),
    mat0_5(),
    mat0_5(),
    vec5(FinLib.Vec(Bool, 5n),
      z5(), z5(), z5(),
      vec5(Bool, False{}, True{}, False{}, False{}, False{}),
      vec5(Bool, False{}, True{}, False{}, False{}, False{})))

# Clafer.Verification.Examples.sharedTarget: distinct parents u1, u2 share set target u1.
# [impl->req~clafer-checker-witnesses~1]
def cand_shared_target() -> Semantics.FinCandidate<3n, 5n>:
  Semantics.FinCandidate{
    f5_0(),
    Groups.RelConfig{two_parents_head(), shared_contains(), shared_deref()}
  }

# Clafer.Verification.Examples.multipleParents: u3 contained by both u1 and u2.
# [impl->req~clafer-checker-witnesses~1]
def cand_multiple_parents() -> Semantics.FinCandidate<3n, 5n>:
  Semantics.FinCandidate{
    f5_0(),
    Groups.RelConfig{
      two_parents_head(),
      vec3(FinLib.Vec(FinLib.Vec(Bool, 5n), 5n),
        mat0_5(),
        vec5(FinLib.Vec(Bool, 5n),
          vec5(Bool, False{}, True{}, True{}, False{}, False{}), z5(), z5(), z5(), z5()),
        vec5(FinLib.Vec(Bool, 5n),
          z5(),
          vec5(Bool, False{}, False{}, False{}, True{}, False{}),
          vec5(Bool, False{}, False{}, False{}, True{}, True{}),
          z5(), z5())),
      shared_deref()
    }
  }

# Clafer.Verification.Examples.multipleTargets: u3 derefs to both u1 and u2.
# [impl->req~clafer-checker-witnesses~1]
def cand_multiple_targets() -> Semantics.FinCandidate<3n, 5n>:
  Semantics.FinCandidate{
    f5_0(),
    Groups.RelConfig{
      two_parents_head(),
      shared_contains(),
      vec3(FinLib.Vec(FinLib.Vec(Bool, 5n), 5n),
        mat0_5(),
        mat0_5(),
        vec5(FinLib.Vec(Bool, 5n),
          z5(), z5(), z5(),
          vec5(Bool, False{}, True{}, True{}, False{}, False{}),
          vec5(Bool, False{}, True{}, False{}, False{}, False{})))
    }
  }

# Clafer.Verification.Examples.unusedChain and unusedCertificate.
# [impl->req~clafer-effective-core~1]
def core_unused_chain() -> MCS.EffectiveCore<3n>:
  MCS.EffectiveCore{
    MCS.Family{
      f3_0(),
      vec3(Maybe<&2, FinLib.At(3n)>, None{}, None{}, None{}),
      vec3(MCS.ReferenceTo<3n>, MCS.RefBasic{}, MCS.RefBasic{}, MCS.RefBasic{}),
      vec3(Maybe<&2, FinLib.At(3n)>, None{}, None{}, Some{f3_1()}),
      vec3(Syntax.Origin, Syntax.SyntheticRoot{}, Syntax.User{}, Syntax.User{}),
      vec3(Bool, False{}, True{}, True{}),
      vec3(String, "Sing", "A", "A"),
      vec3(NatLib.Range, NatLib.exact_range(0n), NatLib.exact_range(0n), NatLib.exact_range(0n))
    },
    vec3(Nat, 0n, 1n, 2n),
    vec3(NatLib.Range, NatLib.unrestricted(), NatLib.unrestricted(), NatLib.unrestricted())
  }

def unused_certificate() -> Protocol.CoreCertificate<3n>:
  Protocol.CoreCertificate{
    vec3(Nat, 0n, 0n, 0n),
    vec3(Nat, 0n, 1n, 2n),
    vec3(Bool, False{}, True{}, True{})
  }

# Clafer.Verification.Examples.onlyRoot.
# [impl->req~clafer-checker-witnesses~1]
def cand_only_root() -> Semantics.FinCandidate<3n, 1n>:
  Semantics.FinCandidate{
    f1_0(),
    Groups.RelConfig{
      vec3(FinLib.Vec(Bool, 1n), vec1(Bool, True{}), z1(), z1()),
      mats0_3(1n, mat0_1()),
      mats0_3(1n, mat0_1())
    }
  }

# ---------------------------------------------------------------------------
# 4. Raw protocol table fixtures (Clafer.Verification.Examples)
# ---------------------------------------------------------------------------

def raw_bag_members() -> List<&2, Protocol.MemberRow>:
  [Protocol.MemberRow{0n, 10n}, Protocol.MemberRow{1n, 20n},
   Protocol.MemberRow{2n, 30n}, Protocol.MemberRow{2n, 40n}]

def raw_bag_containment() -> List<&2, Protocol.LinkRow>:
  [Protocol.LinkRow{1n, 10n, 20n}, Protocol.LinkRow{2n, 10n, 30n},
   Protocol.LinkRow{2n, 10n, 40n}]

def raw_bag_references() -> List<&2, Protocol.LinkRow>:
  [Protocol.LinkRow{2n, 30n, 20n}, Protocol.LinkRow{2n, 40n, 20n}]

# [impl->req~clafer-finite-checker~1]
def raw_bag() -> Protocol.RawCandidate:
  Protocol.RawCandidate{
    [10n, 20n, 30n, 40n],
    10n,
    raw_bag_members(),
    raw_bag_containment(),
    raw_bag_references()
  }

# [impl->req~clafer-checker-witnesses~1]
def raw_dup_obj() -> Protocol.RawCandidate:
  Protocol.RawCandidate{
    [10n, 20n, 30n, 30n],
    10n,
    raw_bag_members(),
    raw_bag_containment(),
    raw_bag_references()
  }

# [impl->req~clafer-checker-witnesses~1]
def raw_missing_root() -> Protocol.RawCandidate:
  Protocol.RawCandidate{
    [10n, 20n, 30n, 40n],
    99n,
    raw_bag_members(),
    raw_bag_containment(),
    raw_bag_references()
  }

# [impl->req~clafer-checker-witnesses~1]
def raw_ill_typed() -> Protocol.RawCandidate:
  Protocol.RawCandidate{
    [10n, 20n, 30n, 40n],
    10n,
    raw_bag_members(),
    raw_bag_containment(),
    [Protocol.LinkRow{2n, 30n, 10n}]
  }

# ---------------------------------------------------------------------------
# 5. Effective-IR import fixtures (Clafer.Verification.Import.Examples)
# ---------------------------------------------------------------------------

def bp_exact(+k: Nat) -> Import.BoundPair:
  Import.BoundPair{k, IntLib.Nonnegative{k}}

def bp_unrestricted() -> Import.BoundPair:
  Import.BoundPair{0n, IntLib.Negative{0n}}

# [impl->req~clafer-resolved-import~1]
def import_target() -> Import.ImportRow:
  Import.ImportRow{
    "c0_target", "same", "root", False{}, None{}, "basic", None{},
    bp_exact(1n), bp_unrestricted(), 1n, 1n, False{}
  }

# [impl->req~clafer-resolved-import~1]
def import_heads(+mode: String) -> Import.ImportRow:
  Import.ImportRow{
    "c0_heads", "same", "root", False{}, None{}, mode, Some{"c0_target"},
    bp_exact(2n), bp_unrestricted(), 1n, 1n, False{}
  }

# [impl->req~clafer-resolved-import~1]
def import_repeated(+mode: String) -> Import.ImportInput:
  Import.ImportInput{[import_target(), import_heads(mode)]}

# [impl->req~clafer-resolved-import~1]
def import_repeated_candidate() -> Protocol.RawCandidate:
  Protocol.RawCandidate{
    [0n, 1n, 2n, 3n],
    0n,
    [Protocol.MemberRow{0n, 0n}, Protocol.MemberRow{1n, 1n},
     Protocol.MemberRow{2n, 2n}, Protocol.MemberRow{2n, 3n}],
    [Protocol.LinkRow{1n, 0n, 1n}, Protocol.LinkRow{2n, 0n, 2n},
     Protocol.LinkRow{2n, 0n, 3n}],
    [Protocol.LinkRow{2n, 2n, 1n}, Protocol.LinkRow{2n, 3n, 1n}]
  }

# [impl->req~clafer-resolved-import~1]
def import_uid_candidate() -> Import.UidCandidate:
  Import.UidCandidate{
    [0n, 1n, 2n, 3n],
    0n,
    [Import.UidMemberRow{"root", 0n}, Import.UidMemberRow{"c0_target", 1n},
     Import.UidMemberRow{"c0_heads", 2n}, Import.UidMemberRow{"c0_heads", 3n}],
    [Import.UidLinkRow{"c0_target", 0n, 1n}, Import.UidLinkRow{"c0_heads", 0n, 2n},
     Import.UidLinkRow{"c0_heads", 0n, 3n}],
    [Import.UidLinkRow{"c0_heads", 2n, 1n}, Import.UidLinkRow{"c0_heads", 3n, 1n}]
  }

# [impl->req~clafer-resolved-import~1]
def import_dup_uid_input() -> Import.ImportInput:
  Import.ImportInput{[import_target(), import_target()]}

# [impl->req~clafer-resolved-import~1]
def import_dangling_target_input() -> Import.ImportInput:
  Import.ImportInput{[import_heads("bag")]}

# Illegal upper sentinel -2 encoded as IntLib.Negative{1n}.
# [impl->req~clafer-resolved-import~1]
def import_illegal_sentinel_input() -> Import.ImportInput:
  Import.ImportInput{[
    Import.ImportRow{
      "c0_target", "same", "root", False{}, None{}, "basic", None{},
      Import.BoundPair{0n, IntLib.Negative{1n}}, bp_unrestricted(), 1n, 1n, False{}
    }
  ]}

# [impl->req~clafer-resolved-import~1]
def import_wrong_mode_input() -> Import.ImportInput:
  import_repeated("unknown")
