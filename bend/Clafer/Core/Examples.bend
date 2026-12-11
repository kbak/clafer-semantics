import Base
import ../../Common/Logic.bend as Logic
import ../../Common/Nat.bend as NatLib
import ../../Common/Int.bend as IntLib
import ../../Common/Fin.bend as FinLib
import ./Syntax.bend as Syntax
import ./MCS.bend as MCS
import ./Groups.bend as Groups
import ./Constraints.bend as Constraints

# Canonical finite witnesses mirroring:
#   Clafer/Examples.lean
#   Clafer/MCS/Examples.lean
#   Clafer/Compile/Examples.lean
#   Clafer/Compile/GroupExamples.lean
#   Clafer/Compile/EmptyGroupExamples.lean
#   Clafer/Compile/GroupOverlapExamples.lean
#   Clafer/Constraints/Examples.lean
#   Clafer/Constraints/IntegerNavigation.lean
#   Clafer/Constraints/IntegerExamples.lean
#   Clafer/Constraints/DenotationExamples.lean
# Does NOT import Candidate.bend so mutant-bundle verification stays independent.

# ---------------------------------------------------------------------------
# Finite index, vector, mask, and matrix helpers
# ---------------------------------------------------------------------------

def f1_0() -> FinLib.At(1n):
  FinLib.ZeroIndex{}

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

def f6_0() -> FinLib.At(6n):
  FinLib.ZeroIndex{}

def f6_1() -> FinLib.At(6n):
  FinLib.NextIndex{FinLib.ZeroIndex{}}

def f6_2() -> FinLib.At(6n):
  FinLib.NextIndex{FinLib.NextIndex{FinLib.ZeroIndex{}}}

def f6_3() -> FinLib.At(6n):
  FinLib.NextIndex{FinLib.NextIndex{FinLib.NextIndex{FinLib.ZeroIndex{}}}}

def f6_4() -> FinLib.At(6n):
  FinLib.NextIndex{FinLib.NextIndex{FinLib.NextIndex{FinLib.NextIndex{FinLib.ZeroIndex{}}}}}

def f6_5() -> FinLib.At(6n):
  FinLib.NextIndex{FinLib.NextIndex{FinLib.NextIndex{FinLib.NextIndex{FinLib.NextIndex{FinLib.ZeroIndex{}}}}}}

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

def f11_0() -> FinLib.At(11n):
  FinLib.ZeroIndex{}

def f11_4() -> FinLib.At(11n):
  FinLib.NextIndex{FinLib.NextIndex{FinLib.NextIndex{FinLib.NextIndex{FinLib.ZeroIndex{}}}}}

def f11_5() -> FinLib.At(11n):
  FinLib.NextIndex{FinLib.NextIndex{FinLib.NextIndex{FinLib.NextIndex{FinLib.NextIndex{FinLib.ZeroIndex{}}}}}}

def f11_8() -> FinLib.At(11n):
  FinLib.NextIndex{FinLib.NextIndex{FinLib.NextIndex{FinLib.NextIndex{FinLib.NextIndex{FinLib.NextIndex{FinLib.NextIndex{FinLib.NextIndex{FinLib.ZeroIndex{}}}}}}}}}

def vec4(-A: Data, +a: A, +b: A, +c: A, +d: A) -> FinLib.Vec(A, 4n):
  FinLib.Cell{a, FinLib.Cell{b, FinLib.Cell{c, FinLib.Cell{d, FinLib.VNil{}}}}}

def vec5(-A: Data, +a: A, +b: A, +c: A, +d: A, +e: A) -> FinLib.Vec(A, 5n):
  FinLib.Cell{a, vec4(A, b, c, d, e)}

def vec6(-A: Data, +a: A, +b: A, +c: A, +d: A, +e: A, +f: A) -> FinLib.Vec(A, 6n):
  FinLib.Cell{a, vec5(A, b, c, d, e, f)}

def vec7(-A: Data, +a: A, +b: A, +c: A, +d: A, +e: A, +f: A, +g: A) -> FinLib.Vec(A, 7n):
  FinLib.Cell{a, vec6(A, b, c, d, e, f, g)}

def vec11(-A: Data, +a0: A, +a1: A, +a2: A, +a3: A, +a4: A, +a5: A,
    +a6: A, +a7: A, +a8: A, +a9: A, +a10: A) -> FinLib.Vec(A, 11n):
  FinLib.Cell{a0, FinLib.Cell{a1, FinLib.Cell{a2, FinLib.Cell{a3,
    vec7(A, a4, a5, a6, a7, a8, a9, a10)}}}}

def z4() -> FinLib.Vec(Bool, 4n):
  vec4(Bool, False{}, False{}, False{}, False{})

def z5() -> FinLib.Vec(Bool, 5n):
  vec5(Bool, False{}, False{}, False{}, False{}, False{})

def z7() -> FinLib.Vec(Bool, 7n):
  vec7(Bool, False{}, False{}, False{}, False{}, False{}, False{}, False{})

def empty_mat4() -> FinLib.Vec(FinLib.Vec(Bool, 4n), 4n):
  vec4(FinLib.Vec(Bool, 4n), z4(), z4(), z4(), z4())

def empty_mat5() -> FinLib.Vec(FinLib.Vec(Bool, 5n), 5n):
  vec5(FinLib.Vec(Bool, 5n), z5(), z5(), z5(), z5(), z5())

# ---------------------------------------------------------------------------
# 1. Resolved syntax & AST well-formedness witnesses (Clafer/Examples.lean)
# ---------------------------------------------------------------------------

def mk_decl(+id: Nat, +name: String, +origin: Syntax.Origin, +ref: Syntax.Reference,
    +sup: Maybe<&2, Nat>, +auth_abs: Bool, +is_abs: Bool) -> Syntax.Declaration:
  Syntax.Declaration{
    id, name, origin, ref, sup, auth_abs, is_abs,
    Syntax.default_multiplicity(),
    Syntax.default_group_multiplicity(),
    Nil{}
  }

# [impl->req~clafer-input-wellformedness~1]
def root_decl() -> Syntax.Declaration:
  mk_decl(0n, "Sing", Syntax.SyntheticRoot{}, Syntax.BasicRef{}, None{}, False{}, False{})

def int_decl() -> Syntax.Declaration:
  mk_decl(1n, "int", Syntax.Primitive{Syntax.PInt{}}, Syntax.BasicRef{}, None{}, False{}, False{})

def basic_decl() -> Syntax.Declaration:
  mk_decl(2n, "same", Syntax.User{}, Syntax.BasicRef{}, None{}, False{}, False{})

def set_decl() -> Syntax.Declaration:
  mk_decl(3n, "same", Syntax.User{}, Syntax.SetRef{4n}, None{}, False{}, False{})

def bag_decl() -> Syntax.Declaration:
  mk_decl(4n, "same", Syntax.User{}, Syntax.BagRef{3n}, None{}, False{}, False{})

def abstract_decl() -> Syntax.Declaration:
  mk_decl(5n, "Type", Syntax.User{}, Syntax.BasicRef{}, None{}, True{}, True{})

def abstract_ref_decl() -> Syntax.Declaration:
  mk_decl(6n, "RefType", Syntax.User{}, Syntax.SetRef{2n}, None{}, True{}, True{})

def derived_decl() -> Syntax.Declaration:
  mk_decl(7n, "derived", Syntax.User{}, Syntax.SetRef{2n}, Some{6n}, False{}, False{})

def abstract_child() -> Syntax.Declaration:
  mk_decl(8n, "same", Syntax.User{}, Syntax.BasicRef{}, None{}, False{}, True{})

# Well-formed sample AST with reference cycle (3 <-> 4) and repeated names.
# [impl->req~clafer-input-wellformedness~1]
def sample_ast() -> Syntax.AST:
  Syntax.AST{0n, [
    Syntax.branch(root_decl(), [
      Syntax.branch(int_decl(), Nil{}),
      Syntax.branch(basic_decl(), Nil{}),
      Syntax.branch(set_decl(), Nil{}),
      Syntax.branch(bag_decl(), Nil{}),
      Syntax.branch(derived_decl(), Nil{})
    ]),
    Syntax.branch(abstract_decl(), [Syntax.branch(abstract_child(), Nil{})]),
    Syntax.branch(abstract_ref_decl(), Nil{})
  ]}

def sample_known_ids() -> List<&2, Nat>:
  [0n, 1n, 2n, 3n, 4n, 7n, 5n, 8n, 6n]

# Rejected AST: concrete top-level declaration without parent.
# [impl->req~clafer-input-wellformedness~1]
def orphan_ast() -> Syntax.AST:
  Syntax.AST{0n, [Syntax.branch(root_decl(), Nil{}), Syntax.branch(basic_decl(), Nil{})]}

def container_decl() -> Syntax.Declaration:
  mk_decl(9n, "container", Syntax.User{}, Syntax.BasicRef{}, None{}, False{}, False{})

def bad_child_decl() -> Syntax.Declaration:
  mk_decl(7n, "derived", Syntax.User{}, Syntax.SetRef{2n}, Some{2n}, False{}, False{})

# Rejected AST: subclass under container (parent 9) extends basic (parent 0).
# [impl->req~clafer-input-wellformedness~1]
def bad_parents_ast() -> Syntax.AST:
  Syntax.AST{0n, [
    Syntax.branch(root_decl(), [
      Syntax.branch(basic_decl(), Nil{}),
      Syntax.branch(container_decl(), [Syntax.branch(bad_child_decl(), Nil{})])
    ])
  ]}

# Numeric group parent for adopted child-default witness (obs 3).
# [impl->req~clafer-input-wellformedness~1]
def numeric_parent(+r: NatLib.Range) -> Syntax.Declaration:
  Syntax.Declaration{
    2n, "same", Syntax.User{}, Syntax.BasicRef{}, None{}, False{}, False{},
    Syntax.default_multiplicity(),
    Syntax.GroupMultiplicity{Some{Syntax.GBounds{r}}, Syntax.GBounds{r}},
    Nil{}
  }

# ---------------------------------------------------------------------------
# 2. MCS structural family & label-discipline witnesses (Clafer/MCS/Examples.lean)
# ---------------------------------------------------------------------------

def mcs_names_valid() -> FinLib.Vec(String, 11n):
  vec11(String,
    "Sing", "int", "string", "bool",
    "repeated", "repeated", "repeated",
    "Type", "RefType", "repeated", "repeated")

def mcs_names_all_sing() -> FinLib.Vec(String, 11n):
  vec11(String,
    "Sing", "Sing", "Sing", "Sing",
    "Sing", "Sing", "Sing",
    "Sing", "Sing", "Sing", "Sing")

def mk_mcs_family(+names: FinLib.Vec(String, 11n)) -> MCS.Family<11n>:
  MCS.Family{
    f11_0(),
    vec11(Maybe<&2, FinLib.At(11n)>,
      None{}, Some{f11_0()}, Some{f11_0()}, Some{f11_0()},
      Some{f11_0()}, Some{f11_0()}, Some{f11_0()},
      None{}, None{}, Some{f11_0()}, Some{f11_0()}),
    vec11(MCS.ReferenceTo<11n>,
      MCS.RefBasic{}, MCS.RefBasic{}, MCS.RefBasic{}, MCS.RefBasic{},
      MCS.RefBasic{}, MCS.RefSetTo{f11_4()}, MCS.RefBagTo{f11_5()},
      MCS.RefBasic{}, MCS.RefSetTo{f11_4()}, MCS.RefSetTo{f11_4()}, MCS.RefSetTo{f11_4()}),
    vec11(Maybe<&2, FinLib.At(11n)>,
      None{}, None{}, None{}, None{},
      None{}, None{}, None{},
      None{}, None{}, Some{f11_8()}, Some{f11_5()}),
    vec11(Syntax.Origin,
      Syntax.SyntheticRoot{},
      Syntax.Primitive{Syntax.PInt{}},
      Syntax.Primitive{Syntax.PString{}},
      Syntax.Primitive{Syntax.PBool{}},
      Syntax.User{}, Syntax.User{}, Syntax.User{},
      Syntax.User{}, Syntax.User{}, Syntax.User{}, Syntax.User{}),
    vec11(Bool,
      False{}, False{}, False{}, False{},
      False{}, False{}, False{},
      True{}, True{}, False{}, False{}),
    names,
    vec11(NatLib.Range,
      NatLib.mandatory(), NatLib.mandatory(), NatLib.mandatory(), NatLib.mandatory(),
      NatLib.mandatory(), NatLib.mandatory(), NatLib.mandatory(),
      NatLib.mandatory(), NatLib.mandatory(), NatLib.mandatory(), NatLib.mandatory())
  }

# [impl->req~clafer-mcs-metamodel~1]
def mcs_sample_family() -> MCS.Family<11n>:
  mk_mcs_family(mcs_names_valid())

# Rejected MCS labeling: user/primitive declarations named "Sing".
# [impl->req~clafer-mcs-disciplines~1]
def mcs_bad_sing_family() -> MCS.Family<11n>:
  mk_mcs_family(mcs_names_all_sing())

# ---------------------------------------------------------------------------
# 3. Compile contract & support witnesses (Clafer/Compile/Examples.lean)
# ---------------------------------------------------------------------------

def examples_boundary() -> Syntax.ConstraintBoundary:
  Syntax.ConstraintBoundary{21n, 7n, Nil{}, [2n, 2n, 6n, 7n, 0n], 7n}

def zero_boundary() -> Syntax.ConstraintBoundary:
  Syntax.ConstraintBoundary{21n, 7n, Nil{}, [2n, 2n, 6n, 7n, 0n], 0n}

def nested_xor_decl() -> Syntax.Declaration:
  Syntax.Declaration{
    9n, "same", Syntax.User{}, Syntax.BasicRef{}, None{}, False{}, False{},
    Syntax.default_multiplicity(),
    Syntax.GroupMultiplicity{Some{Syntax.GXor{}}, Syntax.GXor{}},
    Nil{}
  }

def derived_with_constraints(+cs: List<&2, Syntax.ConstraintBoundary>) -> Syntax.Declaration:
  Syntax.Declaration{
    7n, "derived", Syntax.User{}, Syntax.SetRef{2n}, Some{6n}, False{}, False{},
    Syntax.default_multiplicity(),
    Syntax.default_group_multiplicity(),
    cs
  }

# [impl->req~clafer-compile-contract~1]
def compile_ast() -> Syntax.AST:
  Syntax.AST{0n, [
    Syntax.branch(root_decl(), [
      Syntax.branch(int_decl(), Nil{}),
      Syntax.branch(basic_decl(), [Syntax.branch(nested_xor_decl(), Nil{})]),
      Syntax.branch(set_decl(), Nil{}),
      Syntax.branch(bag_decl(), Nil{}),
      Syntax.branch(derived_with_constraints([examples_boundary(), examples_boundary()]), Nil{})
    ]),
    Syntax.branch(abstract_decl(), [Syntax.branch(abstract_child(), Nil{})]),
    Syntax.branch(abstract_ref_decl(), Nil{})
  ]}

# [impl->req~clafer-compile-contract~1]
def zero_constraint_ast() -> Syntax.AST:
  Syntax.AST{0n, [
    Syntax.branch(root_decl(), [
      Syntax.branch(int_decl(), Nil{}),
      Syntax.branch(basic_decl(), Nil{}),
      Syntax.branch(set_decl(), Nil{}),
      Syntax.branch(bag_decl(), Nil{}),
      Syntax.branch(derived_with_constraints([zero_boundary()]), Nil{})
    ]),
    Syntax.branch(abstract_decl(), [Syntax.branch(abstract_child(), Nil{})]),
    Syntax.branch(abstract_ref_decl(), Nil{})
  ]}

def erased_family_valid(+n: Nat, +mfam: Maybe<&2, MCS.Family<n>>) -> Bool:
  match mfam:
    case None{}: False{}
    case Some{fam}:
      Bool.and(MCS.family_well_formed_bool(n, fam), MCS.labels_well_formed_bool(n, fam))

# Clafer.Constraints.Examples.support: 5 classes [0, 7, 6, 2, 2], 7 maps; vertex 4 isolated.
# [impl->req~clafer-core-support~1]
def examples_support() -> Constraints.Support<5n, 7n>:
  Constraints.Support{
    vec5(Nat, 0n, 7n, 6n, 2n, 2n),
    vec5(Bool, False{}, False{}, False{}, False{}, False{}),
    vec7(Constraints.MapRef<5n>,
      Constraints.MapRef{f5_1(), Constraints.KParent{}, f5_0(), f5_1()},
      Constraints.MapRef{f5_1(), Constraints.KRef{}, f5_1(), f5_3()},
      Constraints.MapRef{f5_2(), Constraints.KRef{}, f5_2(), f5_3()},
      Constraints.MapRef{f5_1(), Constraints.KSuper{}, f5_1(), f5_2()},
      Constraints.MapRef{f5_1(), Constraints.KParent{}, f5_1(), f5_0()},
      Constraints.MapRef{f5_1(), Constraints.KRef{}, f5_0(), f5_3()},
      Constraints.MapRef{f5_1(), Constraints.KRef{}, f5_1(), f5_3()})
  }

def map_ref_avoids(+nc: Nat, +v: FinLib.At(nc), +mr: Constraints.MapRef<nc>) -> Bool:
  match mr:
    case Constraints.MapRef{_, _, src, tgt}:
      Bool.and(Bool.not(FinLib.fin_eq(nc, src, v)), Bool.not(FinLib.fin_eq(nc, tgt, v)))

def all_maps_avoid(+nc: Nat, +k: Nat, +v: FinLib.At(nc),
    +ms: FinLib.Vec(Constraints.MapRef<nc>, k)) -> Bool:
  match k:
    case 0n: True{}
    case 1n+p:
      match ms:
        case FinLib.Cell{hd, tl}:
          Bool.and(map_ref_avoids(nc, v, hd), all_maps_avoid(nc, p, v, tl))

# [impl->req~clafer-core-typing~1]
def examples_navigation() -> Constraints.Expr<5n, 7n>:
  Constraints.EJoin{Constraints.EThis{}, Constraints.EMap{f7_1()}}

# [impl->req~clafer-core-typing~1]
def examples_quantified() -> Constraints.Expr<5n, 7n>:
  Constraints.EAll{
    10n,
    examples_navigation(),
    Constraints.ENo{
      Constraints.ESetOp{Constraints.SDiff{}, Constraints.EVar{10n}, examples_navigation()}
    }
  }

def local_b() -> Constraints.Local<5n>:
  Constraints.Local{10n, f5_3()}

def opt_ty_is_bool(+nc: Nat, +mt: Maybe<&2, Constraints.Ty<nc>>) -> Bool:
  match mt:
    case Some{Constraints.TBool{}}: True{}
    case _: False{}

# ---------------------------------------------------------------------------
# 4. Effective group witnesses (GroupExamples, EmptyGroupExamples, GroupOverlapExamples)
# ---------------------------------------------------------------------------

# 7 declarations: 0=Sing, 1=B (extends A, inherited xor), 2=child2, 3=child3,
# 4=Target, 5=A (abstract xor), 6=child6 (abstract child of A).
# [impl->req~clafer-compile-groups~1]
def group_core() -> MCS.EffectiveCore<7n>:
  MCS.EffectiveCore{
    MCS.Family{
      f7_0(),
      vec7(Maybe<&2, FinLib.At(7n)>,
        None{}, Some{f7_0()}, Some{f7_1()}, Some{f7_1()},
        Some{f7_0()}, None{}, Some{f7_5()}),
      vec7(MCS.ReferenceTo<7n>,
        MCS.RefBasic{}, MCS.RefBasic{}, MCS.RefBagTo{f7_4()}, MCS.RefBagTo{f7_4()},
        MCS.RefBasic{}, MCS.RefBasic{}, MCS.RefBagTo{f7_4()}),
      vec7(Maybe<&2, FinLib.At(7n)>,
        None{}, Some{f7_5()}, None{}, None{},
        None{}, None{}, None{}),
      vec7(Syntax.Origin,
        Syntax.SyntheticRoot{}, Syntax.User{}, Syntax.User{}, Syntax.User{},
        Syntax.User{}, Syntax.User{}, Syntax.User{}),
      vec7(Bool,
        False{}, False{}, False{}, False{},
        False{}, True{}, True{}),
      vec7(String, "Sing", "B", "child", "child", "Target", "A", "child"),
      vec7(NatLib.Range,
        NatLib.mandatory(), NatLib.mandatory(), NatLib.optional(), NatLib.optional(),
        NatLib.mandatory(), NatLib.mandatory(), NatLib.optional())
    },
    vec7(Nat, 0n, 1n, 2n, 3n, 4n, 5n, 6n),
    vec7(NatLib.Range,
      NatLib.unrestricted(), NatLib.mandatory(), NatLib.unrestricted(), NatLib.unrestricted(),
      NatLib.unrestricted(), NatLib.mandatory(), NatLib.unrestricted())
  }

def group_u0_to_u1_4() -> FinLib.Vec(FinLib.Vec(Bool, 4n), 4n):
  vec4(FinLib.Vec(Bool, 4n),
    vec4(Bool, False{}, True{}, False{}, False{}), z4(), z4(), z4())

def group_u0_to_u2_4() -> FinLib.Vec(FinLib.Vec(Bool, 4n), 4n):
  vec4(FinLib.Vec(Bool, 4n),
    vec4(Bool, False{}, False{}, True{}, False{}), z4(), z4(), z4())

def group_u1_to_u3_4() -> FinLib.Vec(FinLib.Vec(Bool, 4n), 4n):
  vec4(FinLib.Vec(Bool, 4n),
    z4(), vec4(Bool, False{}, False{}, False{}, True{}), z4(), z4())

def group_u3_to_u2_4() -> FinLib.Vec(FinLib.Vec(Bool, 4n), 4n):
  vec4(FinLib.Vec(Bool, 4n),
    z4(), z4(), z4(), vec4(Bool, False{}, False{}, True{}, False{}))

# Objects 1 (u0=root, u1=B/A, u2=Target, u3=child0 under child2): 1 child -> xor holds.
# [impl->req~clafer-compile-groups~1]
def group_cfg_1() -> Groups.RelConfig<7n, 4n>:
  Groups.RelConfig{
    vec7(FinLib.Vec(Bool, 4n),
      vec4(Bool, True{}, False{}, False{}, False{}),
      vec4(Bool, False{}, True{}, False{}, False{}),
      vec4(Bool, False{}, False{}, False{}, True{}),
      z4(),
      vec4(Bool, False{}, False{}, True{}, False{}),
      vec4(Bool, False{}, True{}, False{}, False{}),
      z4()),
    vec7(FinLib.Vec(FinLib.Vec(Bool, 4n), 4n),
      empty_mat4(), group_u0_to_u1_4(), group_u1_to_u3_4(), empty_mat4(),
      group_u0_to_u2_4(), empty_mat4(), empty_mat4()),
    vec7(FinLib.Vec(FinLib.Vec(Bool, 4n), 4n),
      empty_mat4(), empty_mat4(), group_u3_to_u2_4(), empty_mat4(),
      empty_mat4(), empty_mat4(), empty_mat4())
  }

# Objects 2 (u0=root, u1=B/A, u2=Target, u3=child0 under d2, u4=child1 under d3): 2 children -> xor fails.
# [impl->req~clafer-compile-groups~1]
def group_cfg_2() -> Groups.RelConfig<7n, 5n>:
  Groups.RelConfig{
    vec7(FinLib.Vec(Bool, 5n),
      vec5(Bool, True{}, False{}, False{}, False{}, False{}),
      vec5(Bool, False{}, True{}, False{}, False{}, False{}),
      vec5(Bool, False{}, False{}, False{}, True{}, False{}),
      vec5(Bool, False{}, False{}, False{}, False{}, True{}),
      vec5(Bool, False{}, False{}, True{}, False{}, False{}),
      vec5(Bool, False{}, True{}, False{}, False{}, False{}),
      z5()),
    vec7(FinLib.Vec(FinLib.Vec(Bool, 5n), 5n),
      empty_mat5(),
      vec5(FinLib.Vec(Bool, 5n), vec5(Bool, False{}, True{}, False{}, False{}, False{}), z5(), z5(), z5(), z5()),
      vec5(FinLib.Vec(Bool, 5n), z5(), vec5(Bool, False{}, False{}, False{}, True{}, False{}), z5(), z5(), z5()),
      vec5(FinLib.Vec(Bool, 5n), z5(), vec5(Bool, False{}, False{}, False{}, False{}, True{}), z5(), z5(), z5()),
      vec5(FinLib.Vec(Bool, 5n), vec5(Bool, False{}, False{}, True{}, False{}, False{}), z5(), z5(), z5(), z5()),
      empty_mat5(),
      empty_mat5()),
    vec7(FinLib.Vec(FinLib.Vec(Bool, 5n), 5n),
      empty_mat5(),
      empty_mat5(),
      vec5(FinLib.Vec(Bool, 5n), z5(), z5(), z5(), vec5(Bool, False{}, False{}, True{}, False{}, False{}), z5()),
      vec5(FinLib.Vec(Bool, 5n), z5(), z5(), z5(), z5(), vec5(Bool, False{}, False{}, True{}, False{}, False{})),
      empty_mat5(),
      empty_mat5(),
      empty_mat5())
  }

# GroupOverlapExamples.overlap: the same child object u3 is visible through
# own child2 (d2, parent=B) AND inherited child6 (d6, parent=A).
# D6 union counts u3 once (1 in 1..1 -> True{}); naive sum double-counts (2 -> False{}).
# [impl->req~clafer-compile-groups~1]
def group_overlap_cfg() -> Groups.RelConfig<7n, 4n>:
  Groups.RelConfig{
    vec7(FinLib.Vec(Bool, 4n),
      vec4(Bool, True{}, False{}, False{}, False{}),
      vec4(Bool, False{}, True{}, False{}, False{}),
      vec4(Bool, False{}, False{}, False{}, True{}),
      z4(),
      vec4(Bool, False{}, False{}, True{}, False{}),
      vec4(Bool, False{}, True{}, False{}, False{}),
      vec4(Bool, False{}, False{}, False{}, True{})),
    vec7(FinLib.Vec(FinLib.Vec(Bool, 4n), 4n),
      empty_mat4(), group_u0_to_u1_4(), group_u1_to_u3_4(), empty_mat4(),
      group_u0_to_u2_4(), empty_mat4(), group_u1_to_u3_4()),
    vec7(FinLib.Vec(FinLib.Vec(Bool, 4n), 4n),
      empty_mat4(), empty_mat4(), group_u3_to_u2_4(), empty_mat4(),
      empty_mat4(), empty_mat4(), group_u3_to_u2_4())
  }

# EmptyGroupExamples: 1-declaration root with xor group and empty child inventory.
# [impl->req~clafer-compile-groups~1]
def empty_xor_core() -> MCS.EffectiveCore<1n>:
  MCS.EffectiveCore{
    MCS.Family{
      f1_0(),
      FinLib.Cell{None{}, FinLib.VNil{}},
      FinLib.Cell{MCS.RefBasic{}, FinLib.VNil{}},
      FinLib.Cell{None{}, FinLib.VNil{}},
      FinLib.Cell{Syntax.SyntheticRoot{}, FinLib.VNil{}},
      FinLib.Cell{False{}, FinLib.VNil{}},
      FinLib.Cell{"Sing", FinLib.VNil{}},
      FinLib.Cell{NatLib.mandatory(), FinLib.VNil{}}
    },
    FinLib.Cell{0n, FinLib.VNil{}},
    FinLib.Cell{NatLib.mandatory(), FinLib.VNil{}}
  }

# [impl->req~clafer-compile-groups~1]
def empty_xor_cfg_inhabited() -> Groups.RelConfig<1n, 1n>:
  Groups.RelConfig{
    FinLib.Cell{FinLib.Cell{True{}, FinLib.VNil{}}, FinLib.VNil{}},
    FinLib.Cell{FinLib.Cell{FinLib.Cell{False{}, FinLib.VNil{}}, FinLib.VNil{}}, FinLib.VNil{}},
    FinLib.Cell{FinLib.Cell{FinLib.Cell{False{}, FinLib.VNil{}}, FinLib.VNil{}}, FinLib.VNil{}}
  }

# ---------------------------------------------------------------------------
# 5. VersionNavigation / DenotationExamples / IntegerExamples (obs 16–22)
# ---------------------------------------------------------------------------

def vn_known_ids() -> List<&2, Nat>:
  [0n, 1n, 2n, 3n, 4n, 5n, 6n]

# 6 classes: 0=display(5), 1=ECU(4), 2=comp(2), 3=version(3), 4=server(6), 5=int(1).
def vn_maps() -> FinLib.Vec(Constraints.MapRef<6n>, 6n):
  vec6(Constraints.MapRef<6n>,
    Constraints.MapRef{f6_0(), Constraints.KSuper{}, f6_0(), f6_2()},
    Constraints.MapRef{f6_1(), Constraints.KSuper{}, f6_1(), f6_2()},
    Constraints.MapRef{f6_3(), Constraints.KParent{}, f6_2(), f6_3()},
    Constraints.MapRef{f6_3(), Constraints.KRef{}, f6_3(), f6_5()},
    Constraints.MapRef{f6_4(), Constraints.KParent{}, f6_0(), f6_4()},
    Constraints.MapRef{f6_4(), Constraints.KRef{}, f6_4(), f6_1()})

# [impl->req~clafer-version-navigation~1]
def vn_support() -> Constraints.Support<6n, 6n>:
  Constraints.Support{
    vec6(Nat, 5n, 4n, 2n, 3n, 6n, 1n),
    vec6(Bool, False{}, False{}, False{}, False{}, False{}, True{}),
    vn_maps()
  }

# Forged primitive annotation on version reference class (index 3, id 3).
# [impl->req~clafer-core-support~1]
def vn_bad_support() -> Constraints.Support<6n, 6n>:
  Constraints.Support{
    vec6(Nat, 5n, 4n, 2n, 3n, 6n, 1n),
    vec6(Bool, False{}, False{}, False{}, True{}, False{}, False{}),
    vn_maps()
  }

# 7-object universe: u0=ecu, u1=display, u2=ecuRef, u3=displayRef, u4=serverRef,
# u5=IntObj{e} (ECU version), u6=IntObj{d} (display version).
# [impl->req~clafer-version-navigation~1]
# [impl->req~clafer-constraint-denotation~1]
def vn_binding(+e: IntLib.Integer, +d: IntLib.Integer) -> Constraints.FinBinding<6n, 6n, 7n>:
  Constraints.FinBinding{
    vec7(Constraints.ObjTag,
      Constraints.StructObj{0n}, Constraints.StructObj{1n},
      Constraints.StructObj{2n}, Constraints.StructObj{3n},
      Constraints.StructObj{4n}, Constraints.IntObj{e}, Constraints.IntObj{d}),
    vec6(Constraints.Mask(7n),
      vec7(Bool, False{}, True{}, False{}, False{}, False{}, False{}, False{}),
      vec7(Bool, True{}, False{}, False{}, False{}, False{}, False{}, False{}),
      vec7(Bool, True{}, True{}, False{}, False{}, False{}, False{}, False{}),
      vec7(Bool, False{}, False{}, True{}, True{}, False{}, False{}, False{}),
      vec7(Bool, False{}, False{}, False{}, False{}, True{}, False{}, False{}),
      vec7(Bool, False{}, False{}, False{}, False{}, False{}, True{}, True{})),
    vec6(Constraints.RelMat(7n),
      vec7(Constraints.Mask(7n),
        z7(), vec7(Bool, False{}, True{}, False{}, False{}, False{}, False{}, False{}),
        z7(), z7(), z7(), z7(), z7()),
      vec7(Constraints.Mask(7n),
        vec7(Bool, True{}, False{}, False{}, False{}, False{}, False{}, False{}),
        z7(), z7(), z7(), z7(), z7(), z7()),
      vec7(Constraints.Mask(7n),
        vec7(Bool, False{}, False{}, True{}, False{}, False{}, False{}, False{}),
        vec7(Bool, False{}, False{}, False{}, True{}, False{}, False{}, False{}),
        z7(), z7(), z7(), z7(), z7()),
      vec7(Constraints.Mask(7n),
        z7(), z7(),
        vec7(Bool, False{}, False{}, False{}, False{}, False{}, True{}, False{}),
        vec7(Bool, False{}, False{}, False{}, False{}, False{}, False{}, True{}),
        z7(), z7(), z7()),
      vec7(Constraints.Mask(7n),
        z7(), vec7(Bool, False{}, False{}, False{}, False{}, True{}, False{}, False{}),
        z7(), z7(), z7(), z7(), z7()),
      vec7(Constraints.Mask(7n),
        z7(), z7(), z7(), z7(),
        vec7(Bool, True{}, False{}, False{}, False{}, False{}, False{}, False{}),
        z7(), z7()))
  }

def vn_env() -> Constraints.Env<7n>:
  Constraints.closed_env(7n, f7_1())

def vn_comp() -> Constraints.Expr<6n, 6n>:
  Constraints.EClass{f6_2()}

def vn_self() -> Constraints.Expr<6n, 6n>:
  Constraints.EWidenObj{Constraints.EThis{}}

def vn_empty() -> Constraints.Expr<6n, 6n>:
  Constraints.ESetOp{Constraints.SDiff{}, vn_comp(), vn_comp()}

# [impl->req~clafer-constraint-denotation~1]
def vn_joined_server() -> Constraints.Expr<6n, 6n>:
  Constraints.EJoin{
    Constraints.EThis{},
    Constraints.EJoin{Constraints.EMap{f6_4()}, Constraints.EMap{f6_5()}}
  }

# [impl->req~clafer-constraint-denotation~1]
def vn_shadow() -> Constraints.Expr<6n, 6n>:
  Constraints.EAll{
    1n,
    vn_comp(),
    Constraints.EAll{
      2n,
      Constraints.EVar{1n},
      Constraints.EEq{Constraints.EVar{2n}, Constraints.EVar{1n}}
    }
  }

def vn_empty_ints() -> Constraints.Expr<6n, 6n>:
  Constraints.ESetOp{Constraints.SDiff{}, Constraints.EClass{f6_5()}, Constraints.EClass{f6_5()}}

# [impl->req~clafer-constraint-denotation~1]
def vn_undefined_cmp() -> Constraints.Expr<6n, 6n>:
  Constraints.ECmp{
    Constraints.CLt{},
    Constraints.EExtractInt{vn_empty_ints()},
    Constraints.EIntLit{IntLib.zero()}
  }

def vn_version(+c: Constraints.Expr<6n, 6n>) -> Constraints.Expr<6n, 6n>:
  Constraints.EExtractInt{
    Constraints.EJoin{Constraints.EJoin{c, Constraints.EMap{f6_2()}}, Constraints.EMap{f6_3()}}
  }

def vn_display_version() -> Constraints.Expr<6n, 6n>:
  vn_version(Constraints.EWidenObj{Constraints.EThis{}})

def vn_server_version() -> Constraints.Expr<6n, 6n>:
  vn_version(
    Constraints.EWidenObj{
      Constraints.EJoin{
        Constraints.EJoin{Constraints.EThis{}, Constraints.EMap{f6_4()}},
        Constraints.EMap{f6_5()}
      }
    })

# Accepted Q7 direction: display.version >= server.version (not (display < server)).
# [impl->req~clafer-version-navigation~1]
def vn_comparison() -> Constraints.Expr<6n, 6n>:
  Constraints.e_ge(6n, 6n, vn_display_version(), vn_server_version())

def opt_mask_eq(+nu: Nat, +a: Constraints.OptVal(nu), +b: Constraints.OptVal(nu)) -> Bool:
  match a b:
    case Some{Constraints.VMask{m1}} Some{Constraints.VMask{m2}}:
      Constraints.mask_eq(nu, m1, m2)
    case _ _: False{}

def opt_mask_ne(+nu: Nat, +a: Constraints.OptVal(nu), +b: Constraints.OptVal(nu)) -> Bool:
  match a b:
    case Some{Constraints.VMask{m1}} Some{Constraints.VMask{m2}}:
      Bool.not(Constraints.mask_eq(nu, m1, m2))
    case _ _: False{}
