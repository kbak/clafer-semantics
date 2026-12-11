import Base
import ../Common/Logic.bend as Logic
import ../Common/Nat.bend as NatLib
import ../Common/Int.bend as IntLib
import ../Common/Fin.bend as FinLib
import ../Common/List.bend as ListLib
import ../DPGraph/Graph.bend as Graph
import ../DPGraph/Span.bend as Span
import ../DPGraph/Predicates.bend as Predicates
import ./Diagram.bend as Diagram
import ./Disciplines.bend as Disciplines
import ./IntegerVC.bend as IntegerVC

# Canonical FormalCD witnesses, Metamodel NameExamples, and Figure 21b Telematics
# diagram, finite semantic model, 11 built-ins + guarded Q7 VC evaluator, and
# kernel-checked theorems (SoSyM §2, §4.2.3, Figure 8, §6.1.1–3, Figure 21a–b,
# twelve effective formulas PDF p.21, B.4 Definitions 7–9, accepted Q7).
# Does NOT import Candidate.bend so mutant-bundle verification stays independent.

# ---------------------------------------------------------------------------
# Finite index helpers
# ---------------------------------------------------------------------------

def f2_0() -> FinLib.At(2n): FinLib.ZeroIndex{}
def f2_1() -> FinLib.At(2n): FinLib.NextIndex{FinLib.ZeroIndex{}}

def f4_0() -> FinLib.At(4n): FinLib.ZeroIndex{}
def f4_1() -> FinLib.At(4n): FinLib.NextIndex{FinLib.ZeroIndex{}}
def f4_2() -> FinLib.At(4n): FinLib.NextIndex{FinLib.NextIndex{FinLib.ZeroIndex{}}}
def f4_3() -> FinLib.At(4n): FinLib.NextIndex{FinLib.NextIndex{FinLib.NextIndex{FinLib.ZeroIndex{}}}}

def f5_0() -> FinLib.At(5n): FinLib.ZeroIndex{}
def f5_1() -> FinLib.At(5n): FinLib.NextIndex{FinLib.ZeroIndex{}}
def f5_2() -> FinLib.At(5n): FinLib.NextIndex{FinLib.NextIndex{FinLib.ZeroIndex{}}}
def f5_3() -> FinLib.At(5n): FinLib.NextIndex{FinLib.NextIndex{FinLib.NextIndex{FinLib.ZeroIndex{}}}}
def f5_4() -> FinLib.At(5n): FinLib.NextIndex{FinLib.NextIndex{FinLib.NextIndex{FinLib.NextIndex{FinLib.ZeroIndex{}}}}}

# ---------------------------------------------------------------------------
# 1. Canonical FormalCD.Examples witnesses (FormalCD/Examples.lean)
# ---------------------------------------------------------------------------

# Base signature has no extra predicates beyond DPGraph built-ins.
# [impl->req~formalcd-examples~1]
type NoExtra is Data:
  NoExtra{}

# 4 classes: left (0), right (1), top (2), one (3)
def ex_left() -> FinLib.At(4n): f4_0()
def ex_right() -> FinLib.At(4n): f4_1()
def ex_top() -> FinLib.At(4n): f4_2()
def ex_one() -> FinLib.At(4n): f4_3()

# 4 arrows: leftIn (0: left->top), rightIn (1: right->top),
#           values (2: top->one), bag (3: top->one)
def ex_left_in() -> FinLib.At(4n): f4_0()
def ex_right_in() -> FinLib.At(4n): f4_1()
def ex_values() -> FinLib.At(4n): f4_2()
def ex_bag() -> FinLib.At(4n): f4_3()

# [impl->req~formalcd-examples~1]
def ex_graph() -> Graph.Graph<4n, 4n>:
  Graph.Graph{
    FinLib.Cell{ex_left(), FinLib.Cell{ex_right(), FinLib.Cell{ex_top(), FinLib.Cell{ex_top(), FinLib.VNil{}}}}},
    FinLib.Cell{ex_top(), FinLib.Cell{ex_top(), FinLib.Cell{ex_one(), FinLib.Cell{ex_one(), FinLib.VNil{}}}}}
  }

# [impl->req~formalcd-examples~1]
def ex_total_formula() -> Graph.Formula<Diagram.ExtSym<NoExtra>, 4n, 4n>:
  Diagram.builtin_unary_formula(NoExtra, 4n, 4n, Predicates.Total{}, ex_graph(), ex_values())

# [impl->req~formalcd-examples~1]
def ex_declarations() -> List<&2, Graph.Formula<Diagram.ExtSym<NoExtra>, 4n, 4n>>:
  [
    Diagram.inclusion_formula(NoExtra, 4n, 4n, ex_graph(), ex_left_in()),
    Diagram.inclusion_formula(NoExtra, 4n, 4n, ex_graph(), ex_right_in()),
    Diagram.set_valued_formula(NoExtra, 4n, 4n, ex_graph(), ex_values()),
    ex_total_formula()
  ]

def ex_class_names() -> FinLib.Vec(String, 4n):
  FinLib.Cell{"Node", FinLib.Cell{"Node", FinLib.Cell{"Object", FinLib.Cell{"*", FinLib.VNil{}}}}}

def ex_map_names() -> FinLib.Vec(String, 4n):
  FinLib.Cell{"isA", FinLib.Cell{"isA", FinLib.Cell{"values", FinLib.Cell{"bag", FinLib.VNil{}}}}}

def ex_predefined() -> FinLib.Vec(Maybe<&2, Diagram.PredefinedKind>, 4n):
  FinLib.Cell{None{}, FinLib.Cell{None{}, FinLib.Cell{None{}, FinLib.Cell{Some{Diagram.Singleton{}}, FinLib.VNil{}}}}}

def ex_modes() -> FinLib.Vec(Diagram.MapMode, 4n):
  FinLib.Cell{Diagram.Inclusion{}, FinLib.Cell{Diagram.Inclusion{}, FinLib.Cell{Diagram.Ordinary{}, FinLib.Cell{Diagram.Bag{}, FinLib.VNil{}}}}}

# [impl->req~formalcd-examples~1]
def ex_raw() -> Diagram.RawCD<NoExtra, 4n, 4n>:
  Diagram.RawCD{
    Graph.DPGraph{ex_graph(), ex_declarations()},
    ex_class_names(),
    ex_map_names(),
    ex_predefined(),
    ex_modes()
  }

# [proof->req~formalcd-examples~1]
def ex_well_formed() -> Diagram.WellFormed<NoExtra, 4n, 4n, ex_raw()>:
  Diagram.well_formed_sound(NoExtra, 4n, 4n, ex_raw(), {==})

# [impl->req~formalcd-examples~1]
def ex_diagram() -> Diagram.CD<NoExtra, 4n, 4n>:
  Diagram.CD{ex_raw(), ex_well_formed()}

# Negative FormalCD.Examples raw diagrams.
# [impl->req~formalcd-examples~1]
def ex_reserved_user() -> Diagram.RawCD<NoExtra, 4n, 4n>:
  Diagram.RawCD{
    Graph.DPGraph{ex_graph(), ex_declarations()},
    FinLib.Cell{"Int", FinLib.Cell{"Int", FinLib.Cell{"Int", FinLib.Cell{"Int", FinLib.VNil{}}}}},
    ex_map_names(),
    ex_predefined(),
    ex_modes()
  }

# [impl->req~formalcd-examples~1]
def ex_wrong_predefined() -> Diagram.RawCD<NoExtra, 4n, 4n>:
  Diagram.RawCD{
    Graph.DPGraph{ex_graph(), ex_declarations()},
    FinLib.Cell{"Wrong", FinLib.Cell{"Wrong", FinLib.Cell{"Wrong", FinLib.Cell{"Wrong", FinLib.VNil{}}}}},
    ex_map_names(),
    ex_predefined(),
    ex_modes()
  }

# [impl->req~formalcd-examples~1]
def ex_duplicate_predefined() -> Diagram.RawCD<NoExtra, 4n, 4n>:
  Diagram.RawCD{
    Graph.DPGraph{ex_graph(), ex_declarations()},
    FinLib.Cell{"*", FinLib.Cell{"*", FinLib.Cell{"*", FinLib.Cell{"*", FinLib.VNil{}}}}},
    ex_map_names(),
    FinLib.Cell{Some{Diagram.Singleton{}},
      FinLib.Cell{Some{Diagram.Singleton{}},
        FinLib.Cell{Some{Diagram.Singleton{}},
          FinLib.Cell{Some{Diagram.Singleton{}}, FinLib.VNil{}}}}},
    ex_modes()
  }

# [impl->req~formalcd-examples~1]
def ex_missing_declarations() -> Diagram.RawCD<NoExtra, 4n, 4n>:
  Diagram.RawCD{
    Graph.DPGraph{ex_graph(), Nil{}},
    ex_class_names(),
    ex_map_names(),
    ex_predefined(),
    ex_modes()
  }

# [impl->req~formalcd-examples~1]
def ex_wrong_inclusion_name() -> Diagram.RawCD<NoExtra, 4n, 4n>:
  Diagram.RawCD{
    Graph.DPGraph{ex_graph(), ex_declarations()},
    ex_class_names(),
    FinLib.Cell{"inherits", FinLib.Cell{"inherits", FinLib.Cell{"inherits", FinLib.Cell{"inherits", FinLib.VNil{}}}}},
    ex_predefined(),
    ex_modes()
  }

# Noninjective collapse and swap endomorphisms on ex_diagram.
# [impl->req~formalcd-examples~1]
def ex_collapse_map() -> Graph.GraphMap<4n, 4n, 4n, 4n>:
  Graph.GraphMap{
    FinLib.Cell{ex_left(), FinLib.Cell{ex_left(), FinLib.Cell{ex_top(), FinLib.Cell{ex_one(), FinLib.VNil{}}}}},
    FinLib.Cell{ex_left_in(), FinLib.Cell{ex_left_in(), FinLib.Cell{ex_values(), FinLib.Cell{ex_bag(), FinLib.VNil{}}}}}
  }

# [impl->req~formalcd-examples~1]
def ex_swap_map() -> Graph.GraphMap<4n, 4n, 4n, 4n>:
  Graph.GraphMap{
    FinLib.Cell{ex_right(), FinLib.Cell{ex_left(), FinLib.Cell{ex_top(), FinLib.Cell{ex_one(), FinLib.VNil{}}}}},
    FinLib.Cell{ex_right_in(), FinLib.Cell{ex_left_in(), FinLib.Cell{ex_values(), FinLib.Cell{ex_bag(), FinLib.VNil{}}}}}
  }

# [impl->req~formalcd-examples~1]
# [proof->req~formalcd-examples~1]
def ex_collapse_hom() -> Diagram.CDHom<NoExtra, 4n, 4n, 4n, 4n, ex_diagram(), ex_diagram()>:
  Diagram.CDHom{
    Graph.Hom{
      ex_collapse_map(),
      {==},
      (Inl{{==}}, (Inl{{==}}, (Inr{Inr{Inl{{==}}}}, (Inr{Inr{Inr{Inl{{==}}}}}, Unit{}))))
    },
    {==}
  }

# [impl->req~formalcd-examples~1]
# [proof->req~formalcd-examples~1]
def ex_swap_hom() -> Diagram.CDHom<NoExtra, 4n, 4n, 4n, 4n, ex_diagram(), ex_diagram()>:
  Diagram.CDHom{
    Graph.Hom{
      ex_swap_map(),
      {==},
      (Inr{Inl{{==}}}, (Inl{{==}}, (Inr{Inr{Inl{{==}}}}, (Inr{Inr{Inr{Inl{{==}}}}}, Unit{}))))
    },
    {==}
  }

# Isolated arity vertex (key 0) and repeated arguments (disjoint 2) formulas.
# [impl->req~formalcd-examples~1]
def ex_isolated_binding() -> Graph.GraphMap<1n, 0n, 4n, 4n>:
  Graph.GraphMap{
    FinLib.Cell{ex_one(), FinLib.VNil{}},
    FinLib.VNil{}
  }

# [impl->req~formalcd-examples~1]
def ex_isolated_formula() -> Graph.Formula<Diagram.ExtSym<NoExtra>, 4n, 4n>:
  Graph.Formula{Diagram.BuiltIn{Predicates.KeyPred{0n}}, 1n, 0n, ex_isolated_binding()}

# [impl->req~formalcd-examples~1]
def ex_repeated_binding() -> Graph.GraphMap<3n, 2n, 4n, 4n>:
  Graph.GraphMap{
    FinLib.Cell{ex_top(), FinLib.Cell{ex_left(), FinLib.Cell{ex_left(), FinLib.VNil{}}}},
    FinLib.Cell{ex_left_in(), FinLib.Cell{ex_left_in(), FinLib.VNil{}}}
  }

# [impl->req~formalcd-examples~1]
def ex_repeated_formula() -> Graph.Formula<Diagram.ExtSym<NoExtra>, 4n, 4n>:
  Graph.Formula{Diagram.BuiltIn{Predicates.Disjoint{2n}}, 3n, 2n, ex_repeated_binding()}

# Decidable membership of built-in Total unary formula (used for Metamodel args check).
def is_total_sym(+p: Predicates.PredSym) -> Bool:
  match p:
    case Predicates.Total{}: True{}
    case _: False{}

def eq_total_formula_bool(-E: Data, +nv: Nat, +ne: Nat,
    +b: Graph.GraphMap<2n, 1n, nv, ne>,
    +phi: Graph.Formula<Diagram.ExtSym<E>, nv, ne>) -> Bool:
  match phi:
    case Graph.Formula{Diagram.Extra{_}, _, _, _}: False{}
    case Graph.Formula{Diagram.BuiltIn{p}, anv, ane, pb}:
      match anv:
        case 0n: False{}
        case 1n+v1:
          match v1:
            case 0n: False{}
            case 1n+v2:
              match v2:
                case 0n:
                  match ane:
                    case 0n: False{}
                    case 1n+e1:
                      match e1:
                        case 0n:
                          Bool.and(is_total_sym(p), Graph.graph_map_eq(2n, 1n, nv, ne, b, pb))
                        case 1n+_: False{}
                case 1n+_: False{}

def mem_total_list(-E: Data, +nv: Nat, +ne: Nat,
    +b: Graph.GraphMap<2n, 1n, nv, ne>,
    +decls: List<&2, Graph.Formula<Diagram.ExtSym<E>, nv, ne>>) -> Bool:
  match decls:
    case Nil{}: False{}
    case hd <> tl:
      Bool.or(eq_total_formula_bool(E, nv, ne, b, hd),
        mem_total_list(E, nv, ne, b, tl))

# [impl->req~formalcd-metamodel-shape~1]
def mem_total_bool(-E: Data, +nv: Nat, +ne: Nat,
    +g: Graph.Graph<nv, ne>, +e: FinLib.At(ne),
    +decls: List<&2, Graph.Formula<Diagram.ExtSym<E>, nv, ne>>) -> Bool:
  mem_total_list(E, nv, ne, Diagram.arrow_binding(nv, ne, g, e), decls)

# ---------------------------------------------------------------------------
# 2. Metamodel.NameExamples witnesses (FormalCD/Metamodel/NameExamples.lean)
# ---------------------------------------------------------------------------

def name_for_bool(+b: Bool) -> String:
  match b:
    case True{}: "SING"
    case False{}: "User"

def predef_for_bool(+b: Bool) -> Maybe<&2, Diagram.PredefinedKind>:
  match b:
    case True{}: Some{Diagram.Singleton{}}
    case False{}: None{}

# Singleton classifier "#C": predefined SING when b=True{}, user class "User" when b=False{}.
# [impl->req~formalcd-metamodel-examples~1]
def name_diagram(+b: Bool) -> Disciplines.NameState<1n>:
  Disciplines.NameState{
    FinLib.Cell{True{}, FinLib.VNil{}},
    FinLib.Cell{b, FinLib.VNil{}},
    FinLib.Cell{b, FinLib.VNil{}},
    FinLib.Cell{False{}, FinLib.VNil{}},
    FinLib.Cell{False{}, FinLib.VNil{}},
    FinLib.Cell{name_for_bool(b), FinLib.VNil{}},
    FinLib.Cell{predef_for_bool(b), FinLib.VNil{}}
  }

# User class assigned reserved name "SING" (rejected by NameDiscipline).
# [impl->req~formalcd-metamodel-examples~1]
def name_reserved_user() -> Disciplines.NameState<1n>:
  Disciplines.NameState{
    FinLib.Cell{True{}, FinLib.VNil{}},
    FinLib.Cell{False{}, FinLib.VNil{}},
    FinLib.Cell{False{}, FinLib.VNil{}},
    FinLib.Cell{False{}, FinLib.VNil{}},
    FinLib.Cell{False{}, FinLib.VNil{}},
    FinLib.Cell{"SING", FinLib.VNil{}},
    FinLib.Cell{None{}, FinLib.VNil{}}
  }

# Predefined singleton class assigned non-reserved name "Wrong" (rejected by NameDiscipline).
# [impl->req~formalcd-metamodel-examples~1]
def name_wrong_predefined() -> Disciplines.NameState<1n>:
  Disciplines.NameState{
    FinLib.Cell{True{}, FinLib.VNil{}},
    FinLib.Cell{True{}, FinLib.VNil{}},
    FinLib.Cell{True{}, FinLib.VNil{}},
    FinLib.Cell{False{}, FinLib.VNil{}},
    FinLib.Cell{False{}, FinLib.VNil{}},
    FinLib.Cell{"Wrong", FinLib.VNil{}},
    FinLib.Cell{Some{Diagram.Singleton{}}, FinLib.VNil{}}
  }

# [proof->req~formalcd-metamodel-examples~1]
def name_diagram_valid(+b: Bool) -> Disciplines.NameDiscipline<1n, name_diagram(b)>:
  match b:
    case True{}: Disciplines.name_discipline_sound(1n, name_diagram(True{}), {==})
    case False{}: Disciplines.name_discipline_sound(1n, name_diagram(False{}), {==})

# [proof->req~formalcd-metamodel-examples~1]
def name_invalid_witnesses() ->
    Logic.And(
      {Disciplines.name_discipline_bool(1n, name_reserved_user()) == False{} : Bool},
      {Disciplines.name_discipline_bool(1n, name_wrong_predefined()) == False{} : Bool}):
  ({==}, {==})

# ---------------------------------------------------------------------------
# 3. Figure 21b Telematics diagram (FormalCD/Telematics/Basic.lean)
# ---------------------------------------------------------------------------

# Extended signature with the version-compatibility predicate VC.
# [impl->req~formalcd-figure21-example~1]
type VCSym is Data:
  VC{}

# 4 classes: Comp (0), ECU (1), Display (2), Int (3)
def t_comp() -> FinLib.At(4n): f4_0()
def t_ecu() -> FinLib.At(4n): f4_1()
def t_display() -> FinLib.At(4n): f4_2()
def t_int() -> FinLib.At(4n): f4_3()

# 5 arrows: i1 (0: ECU->Comp), i2 (1: Display->Comp), server (2: Display->ECU),
#           display (3: ECU->Display), version (4: Comp->Int)
def t_i1() -> FinLib.At(5n): f5_0()
def t_i2() -> FinLib.At(5n): f5_1()
def t_server() -> FinLib.At(5n): f5_2()
def t_display_arr() -> FinLib.At(5n): f5_3()
def t_version() -> FinLib.At(5n): f5_4()

# [impl->req~formalcd-figure21-example~1]
def telematics_graph() -> Graph.Graph<4n, 5n>:
  Graph.Graph{
    FinLib.Cell{t_ecu(),
      FinLib.Cell{t_display(),
        FinLib.Cell{t_display(),
          FinLib.Cell{t_ecu(),
            FinLib.Cell{t_comp(), FinLib.VNil{}}}}}},
    FinLib.Cell{t_comp(),
      FinLib.Cell{t_comp(),
        FinLib.Cell{t_ecu(),
          FinLib.Cell{t_display(),
            FinLib.Cell{t_int(), FinLib.VNil{}}}}}}
  }

def telematics_inclusions_binding() -> Graph.GraphMap<3n, 2n, 4n, 5n>:
  Graph.GraphMap{
    FinLib.Cell{t_comp(), FinLib.Cell{t_ecu(), FinLib.Cell{t_display(), FinLib.VNil{}}}},
    FinLib.Cell{t_i1(), FinLib.Cell{t_i2(), FinLib.VNil{}}}
  }

def telematics_opposite_binding() -> Graph.GraphMap<2n, 2n, 4n, 5n>:
  Graph.GraphMap{
    FinLib.Cell{t_display(), FinLib.Cell{t_ecu(), FinLib.VNil{}}},
    FinLib.Cell{t_server(), FinLib.Cell{t_display_arr(), FinLib.VNil{}}}
  }

def telematics_vc_binding() -> Graph.GraphMap<4n, 4n, 4n, 5n>:
  Graph.GraphMap{
    FinLib.Cell{t_comp(), FinLib.Cell{t_ecu(), FinLib.Cell{t_display(), FinLib.Cell{t_int(), FinLib.VNil{}}}}},
    FinLib.Cell{t_server(), FinLib.Cell{t_i1(), FinLib.Cell{t_i2(), FinLib.Cell{t_version(), FinLib.VNil{}}}}}
  }

# Exact 12 distinct effective declarations of Figure 21b (SoSyM PDF p.21):
# disjoint, cover, inverse, i1, i2, displayMult [0..5], versionMult [1..1],
# serverMult [0..1], vc, versionSet, serverSet, displaySet.
# [impl->req~formalcd-figure21-example~1]
def telematics_decls() -> List<&2, Graph.Formula<Diagram.ExtSym<VCSym>, 4n, 5n>>:
  [
    Graph.Formula{Diagram.BuiltIn{Predicates.Disjoint{2n}}, 3n, 2n, telematics_inclusions_binding()},
    Graph.Formula{Diagram.BuiltIn{Predicates.Cover{2n}}, 3n, 2n, telematics_inclusions_binding()},
    Graph.Formula{Diagram.BuiltIn{Predicates.Inverse{}}, 2n, 2n, telematics_opposite_binding()},
    Diagram.inclusion_formula(VCSym, 4n, 5n, telematics_graph(), t_i1()),
    Diagram.inclusion_formula(VCSym, 4n, 5n, telematics_graph(), t_i2()),
    Diagram.builtin_unary_formula(VCSym, 4n, 5n,
      Predicates.TargetMult{NatLib.Range{0n, NatLib.Finite{5n}}}, telematics_graph(), t_display_arr()),
    Diagram.builtin_unary_formula(VCSym, 4n, 5n,
      Predicates.TargetMult{NatLib.mandatory()}, telematics_graph(), t_version()),
    Diagram.builtin_unary_formula(VCSym, 4n, 5n,
      Predicates.TargetMult{NatLib.optional()}, telematics_graph(), t_server()),
    Graph.Formula{Diagram.Extra{VC{}}, 4n, 4n, telematics_vc_binding()},
    Diagram.set_valued_formula(VCSym, 4n, 5n, telematics_graph(), t_version()),
    Diagram.set_valued_formula(VCSym, 4n, 5n, telematics_graph(), t_server()),
    Diagram.set_valued_formula(VCSym, 4n, 5n, telematics_graph(), t_display_arr())
  ]

# [impl->req~formalcd-figure21-example~1]
def telematics_raw() -> Diagram.RawCD<VCSym, 4n, 5n>:
  Diagram.RawCD{
    Graph.DPGraph{telematics_graph(), telematics_decls()},
    FinLib.Cell{"Comp", FinLib.Cell{"ECU", FinLib.Cell{"Display", FinLib.Cell{"Int", FinLib.VNil{}}}}},
    FinLib.Cell{"isA",
      FinLib.Cell{"isA",
        FinLib.Cell{"server",
          FinLib.Cell{"display",
            FinLib.Cell{"version", FinLib.VNil{}}}}}},
    FinLib.Cell{None{},
      FinLib.Cell{None{},
        FinLib.Cell{None{},
          FinLib.Cell{Some{Diagram.Primitive{}}, FinLib.VNil{}}}}},
    FinLib.Cell{Diagram.Inclusion{},
      FinLib.Cell{Diagram.Inclusion{},
        FinLib.Cell{Diagram.Ordinary{},
          FinLib.Cell{Diagram.Ordinary{},
            FinLib.Cell{Diagram.Ordinary{}, FinLib.VNil{}}}}}}
  }

def fin_to_nat(+n: Nat, +i: FinLib.At(n)) -> Nat:
  match n:
    case 0n: Empty.absurd(Nat, i)
    case 1n+p:
      match i:
        case FinLib.ZeroIndex{}: 0n
        case FinLib.NextIndex{j}: 1n+fin_to_nat(p, j)

# Formula discriminator proving all 12 effective declarations pairwise distinct
# (mirroring FormalCD.Telematics.formulaCode).
def binding_src_code(+anv: Nat, +ane: Nat, +b: Graph.GraphMap<anv, ane, 4n, 5n>) -> Nat:
  match anv:
    case 0n: 99n
    case 1n+_:
      match b:
        case Graph.GraphMap{FinLib.Cell{v0, _}, _}:
          fin_to_nat(4n, v0)

def inclusion_code(+src: Nat) -> Nat:
  match src:
    case 0n: 4n
    case 1n+p:
      match p:
        case 0n: 3n
        case 1n+_: 4n

def target_mult_code(+src: Nat) -> Nat:
  match src:
    case 0n: 6n
    case 1n+p:
      match p:
        case 0n: 5n
        case 1n+_: 7n

def set_valued_code(+src: Nat) -> Nat:
  match src:
    case 0n: 9n
    case 1n+p:
      match p:
        case 0n: 11n
        case 1n+q:
          match q:
            case 0n: 10n
            case 1n+_: 11n

def telematics_formula_code(+phi: Graph.Formula<Diagram.ExtSym<VCSym>, 4n, 5n>) -> Nat:
  match phi:
    case Graph.Formula{Diagram.Extra{VC{}}, _, _, _}: 8n
    case Graph.Formula{Diagram.BuiltIn{p}, anv, ane, b}:
      match p:
        case Predicates.Disjoint{_}: 0n
        case Predicates.Cover{_}: 1n
        case Predicates.Inverse{}: 2n
        case Predicates.Inclusion{}: inclusion_code(binding_src_code(anv, ane, b))
        case Predicates.TargetMult{_}: target_mult_code(binding_src_code(anv, ane, b))
        case Predicates.SetValued{}: set_valued_code(binding_src_code(anv, ane, b))
        case _: 12n

def map_formula_codes(+decls: List<&2, Graph.Formula<Diagram.ExtSym<VCSym>, 4n, 5n>>) -> List<&2, Nat>:
  match decls:
    case Nil{}: Nil{}
    case phi <> rest: telematics_formula_code(phi) <> map_formula_codes(rest)

def telematics_decl_codes() -> List<&2, Nat>:
  map_formula_codes(
    Graph.dp_decls(Diagram.ExtSym<VCSym>, 4n, 5n,
      Diagram.raw_dp(VCSym, 4n, 5n, telematics_raw())))

# [proof->req~formalcd-figure21-example~1]
def telematics_well_formed() -> Diagram.WellFormed<VCSym, 4n, 5n, telematics_raw()>:
  Diagram.well_formed_sound(VCSym, 4n, 5n, telematics_raw(), {==})

# [impl->req~formalcd-figure21-example~1]
def telematics_cd() -> Diagram.CD<VCSym, 4n, 5n>:
  Diagram.CD{telematics_raw(), telematics_well_formed()}

# [proof->req~formalcd-figure21-example~1]
def telematics_twelve_declarations() ->
    Logic.And(
      {List.length(&2, Graph.Formula<Diagram.ExtSym<VCSym>, 4n, 5n>,
         Graph.dp_decls(Diagram.ExtSym<VCSym>, 4n, 5n,
           Diagram.raw_dp(VCSym, 4n, 5n, telematics_raw()))) == 12n : Nat},
      {ListLib.nodup_nat(telematics_decl_codes()) == True{} : Bool}):
  ({==}, {==})

# ---------------------------------------------------------------------------
# 4. Telematics finite model family, 11 built-ins, and guarded Q7 / reversed VC
# ---------------------------------------------------------------------------

# 4-element finite slice universe:
#   0 = ECU component, 1 = Display component, 2 = ECU version Int, 3 = Display version Int.
def u_ecu() -> FinLib.At(4n): f4_0()
def u_disp() -> FinLib.At(4n): f4_1()
def u_ver_ecu() -> FinLib.At(4n): f4_2()
def u_ver_disp() -> FinLib.At(4n): f4_3()

def telematics_comp_ext() -> FinLib.Vec(Bool, 4n):
  FinLib.Cell{True{}, FinLib.Cell{True{}, FinLib.Cell{False{}, FinLib.Cell{False{}, FinLib.VNil{}}}}}

def telematics_ecu_ext() -> FinLib.Vec(Bool, 4n):
  FinLib.Cell{True{}, FinLib.Cell{False{}, FinLib.Cell{False{}, FinLib.Cell{False{}, FinLib.VNil{}}}}}

def telematics_disp_ext() -> FinLib.Vec(Bool, 4n):
  FinLib.Cell{False{}, FinLib.Cell{True{}, FinLib.Cell{False{}, FinLib.Cell{False{}, FinLib.VNil{}}}}}

def telematics_int_ext() -> FinLib.Vec(Bool, 4n):
  FinLib.Cell{False{}, FinLib.Cell{False{}, FinLib.Cell{True{}, FinLib.Cell{True{}, FinLib.VNil{}}}}}

def telematics_i1_span() -> Span.Span(4n, 4n):
  [Span.Link{u_ecu(), u_ecu()}]

def telematics_i2_span() -> Span.Span(4n, 4n):
  [Span.Link{u_disp(), u_disp()}]

def telematics_server_span(+served: Bool) -> Span.Span(4n, 4n):
  match served:
    case True{}: [Span.Link{u_disp(), u_ecu()}]
    case False{}: Nil{}

def telematics_display_span(+served: Bool) -> Span.Span(4n, 4n):
  Span.inverse(4n, 4n, telematics_server_span(served))

def telematics_version_span() -> Span.Span(4n, 4n):
  [Span.Link{u_ecu(), u_ver_ecu()}, Span.Link{u_disp(), u_ver_disp()}]

# [impl->req~formalcd-vc-witnesses~1]
def telematics_sem_model(+served: Bool) -> Predicates.SemModel<4n, 4n, 5n>:
  Predicates.SemModel{
    FinLib.Cell{telematics_comp_ext(),
      FinLib.Cell{telematics_ecu_ext(),
        FinLib.Cell{telematics_disp_ext(),
          FinLib.Cell{telematics_int_ext(), FinLib.VNil{}}}}},
    FinLib.Cell{telematics_i1_span(),
      FinLib.Cell{telematics_i2_span(),
        FinLib.Cell{telematics_server_span(served),
          FinLib.Cell{telematics_display_span(served),
            FinLib.Cell{telematics_version_span(), FinLib.VNil{}}}}}}
  }

# [impl->req~formalcd-vc-witnesses~1]
def telematics_int_real(+ecu_ver: IntLib.Integer, +disp_ver: IntLib.Integer) ->
    IntegerVC.FinIntReal<4n>:
  IntegerVC.FinIntReal{
    telematics_int_ext(),
    FinLib.Cell{IntLib.zero(),
      FinLib.Cell{IntLib.zero(),
        FinLib.Cell{ecu_ver,
          FinLib.Cell{disp_ver, FinLib.VNil{}}}}}
  }

# [impl->req~formalcd-vc-witnesses~1]
type TelematicsModel is Data:
  TelematicsModel{
    +sem: Predicates.SemModel<4n, 4n, 5n>,
    +int_real: IntegerVC.FinIntReal<4n>
  }

# [impl->req~formalcd-vc-witnesses~1]
def telematics_model(+served: Bool, +ecu_ver: IntLib.Integer, +disp_ver: IntLib.Integer) ->
    TelematicsModel:
  TelematicsModel{
    telematics_sem_model(served),
    telematics_int_real(ecu_ver, disp_ver)
  }

def eval_builtin_decls(+nu: Nat, +nv: Nat, +ne: Nat,
    +m: Predicates.SemModel<nu, nv, ne>,
    +decls: List<&2, Graph.Formula<Diagram.ExtSym<VCSym>, nv, ne>>) -> Bool:
  match decls:
    case Nil{}: True{}
    case Graph.Formula{Diagram.BuiltIn{p}, anv, ane, b} <> rest:
      Bool.and(
        Predicates.eval_formula_bool(nu, nv, ne, m, Graph.Formula{p, anv, ane, b}),
        eval_builtin_decls(nu, nv, ne, m, rest))
    case Graph.Formula{Diagram.Extra{_}, _, _, _} <> rest:
      eval_builtin_decls(nu, nv, ne, m, rest)

def telematics_model_builtins(+m: TelematicsModel) -> Bool:
  match m:
    case TelematicsModel{sem, _}:
      eval_builtin_decls(4n, 4n, 5n, sem, telematics_decls())

# Evaluates all 11 built-in effective declarations of Figure 21b on telematics_model.
# [impl->req~formalcd-vc-witnesses~1]
def telematics_eleven_builtins_hold(+served: Bool,
    +ecu_ver: IntLib.Integer, +disp_ver: IntLib.Integer) -> Bool:
  telematics_model_builtins(telematics_model(served, ecu_ver, disp_ver))

def telematics_model_vc_q7(+m: TelematicsModel) -> Bool:
  match m:
    case TelematicsModel{sem, int_r}:
      IntegerVC.vc_meaning_bool(4n,
        Predicates.extent_at(4n, 4n, 5n, sem, t_int()),
        Predicates.extent_at(4n, 4n, 5n, sem, t_display()),
        Predicates.span_at(4n, 4n, 5n, sem, t_server()),
        Predicates.span_at(4n, 4n, 5n, sem, t_i1()),
        Predicates.span_at(4n, 4n, 5n, sem, t_i2()),
        Predicates.span_at(4n, 4n, 5n, sem, t_version()),
        int_r)

# Accepted Q7 guarded VC direction: display.version >= server.version (ecu_ver <= disp_ver).
# [impl->req~formalcd-vc-semantics~1]
# [impl->req~formalcd-vc-witnesses~1]
def telematics_vc_q7(+served: Bool,
    +ecu_ver: IntLib.Integer, +disp_ver: IntLib.Integer) -> Bool:
  telematics_model_vc_q7(telematics_model(served, ecu_ver, disp_ver))

def telematics_model_vc_reversed(+m: TelematicsModel) -> Bool:
  match m:
    case TelematicsModel{sem, int_r}:
      IntegerVC.vc_meaning_reversed_bool(4n,
        Predicates.extent_at(4n, 4n, 5n, sem, t_int()),
        Predicates.extent_at(4n, 4n, 5n, sem, t_display()),
        Predicates.span_at(4n, 4n, 5n, sem, t_server()),
        Predicates.span_at(4n, 4n, 5n, sem, t_i1()),
        Predicates.span_at(4n, 4n, 5n, sem, t_i2()),
        Predicates.span_at(4n, 4n, 5n, sem, t_version()),
        int_r)

# Rejected reversed-prose VC direction (PDF p.18) retained solely for mutation contrast.
# [impl->req~formalcd-vc-semantics~1]
def telematics_vc_reversed(+served: Bool,
    +ecu_ver: IntLib.Integer, +disp_ver: IntLib.Integer) -> Bool:
  telematics_model_vc_reversed(telematics_model(served, ecu_ver, disp_ver))
