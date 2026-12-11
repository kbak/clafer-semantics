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
import ./Telematics.bend as Telematics
import ./Candidate.bend as Candidate

# Executable 20-element observation vector matching tests/bend_formalcd_comparison.lean.
# Expected: [1, 0, 0, 0, 0, 0, 0, 1, 1, 1, 0, 1, 1, 1, 1, 1, 0, 1, 1, 1]
# Mutated:  [1, 0, 0, 0, 0, 0, 0, 1, 1, 1, 0, 1, 1, 1, 0, 1, 1, 1, 1, 1]

# 0. FormalCD.Examples.raw is WellFormed
def obs_00() -> Nat:
  Logic.bool_to_nat(
    Diagram.well_formed_bool(Telematics.NoExtra, 4n, 4n, Telematics.ex_raw()))

# 1. setValuedFormula Arrow.bag is NOT in Examples.raw.declarations
def obs_01() -> Nat:
  Logic.bool_to_nat(
    Diagram.mem_set_valued_bool(Telematics.NoExtra, 4n, 4n,
      Telematics.ex_graph(), Telematics.ex_bag(), Telematics.ex_declarations()))

# 2. Examples.reservedUser is not WellFormed
def obs_02() -> Nat:
  Logic.bool_to_nat(
    Diagram.well_formed_bool(Telematics.NoExtra, 4n, 4n, Telematics.ex_reserved_user()))

# 3. Examples.wrongPredefined is not WellFormed
def obs_03() -> Nat:
  Logic.bool_to_nat(
    Diagram.well_formed_bool(Telematics.NoExtra, 4n, 4n, Telematics.ex_wrong_predefined()))

# 4. Examples.duplicatePredefined is not WellFormed
def obs_04() -> Nat:
  Logic.bool_to_nat(
    Diagram.well_formed_bool(Telematics.NoExtra, 4n, 4n, Telematics.ex_duplicate_predefined()))

# 5. Examples.missingDeclarations is not WellFormed
def obs_05() -> Nat:
  Logic.bool_to_nat(
    Diagram.well_formed_bool(Telematics.NoExtra, 4n, 4n, Telematics.ex_missing_declarations()))

# 6. Examples.wrongInclusionName is not WellFormed
def obs_06() -> Nat:
  Logic.bool_to_nat(
    Diagram.well_formed_bool(Telematics.NoExtra, 4n, 4n, Telematics.ex_wrong_inclusion_name()))

# 7. (collapseHom.comp swapHom).obj .right == .right
def obs_07() -> Nat:
  Logic.bool_to_nat(
    FinLib.fin_eq(4n,
      Graph.apply_obj(4n, 4n, 4n, 4n,
        Graph.hom_gmap(Diagram.ExtSym<Telematics.NoExtra>, 4n, 4n, 4n, 4n,
          Diagram.cd_dp(Telematics.NoExtra, 4n, 4n, Telematics.ex_diagram()),
          Diagram.cd_dp(Telematics.NoExtra, 4n, 4n, Telematics.ex_diagram()),
          Diagram.cd_hom_dp(Telematics.NoExtra, 4n, 4n, 4n, 4n,
            Telematics.ex_diagram(), Telematics.ex_diagram(),
            Diagram.comp_cd_hom(Telematics.NoExtra, 4n, 4n, 4n, 4n, 4n, 4n,
              Telematics.ex_diagram(), Telematics.ex_diagram(), Telematics.ex_diagram(),
              Telematics.ex_collapse_hom(), Telematics.ex_swap_hom()))),
        Telematics.ex_right()),
      Telematics.ex_right()))

# 8. Figure 21c metamodel: WellFormed, args is Bag + Total, no SetValued, 30 decls
def obs_08() -> Nat:
  Logic.bool_to_nat(
    Bool.and(
      Diagram.well_formed_bool(Disciplines.MetaExtra, 11n, 13n, Disciplines.metamodel_raw()),
      Bool.and(
        Diagram.map_mode_eq(
          FinLib.get(Diagram.MapMode, 13n,
            Diagram.raw_modes(Disciplines.MetaExtra, 11n, 13n, Disciplines.metamodel_raw()),
            Disciplines.e_args()),
          Diagram.Bag{}),
        Bool.and(
          Telematics.mem_total_bool(Disciplines.MetaExtra, 11n, 13n,
            Disciplines.metamodel_graph(), Disciplines.e_args(), Disciplines.metamodel_decls()),
          Bool.and(
            Bool.not(Diagram.mem_set_valued_bool(Disciplines.MetaExtra, 11n, 13n,
              Disciplines.metamodel_graph(), Disciplines.e_args(), Disciplines.metamodel_decls())),
            NatLib.nat_eq(
              List.length(&2, Graph.Formula<Diagram.ExtSym<Disciplines.MetaExtra>, 11n, 13n>,
                Disciplines.metamodel_decls()),
              30n))))))

# 9. Metamodel.NameExamples: name_diagram True{} and False{} both satisfy NameDiscipline
def obs_09() -> Nat:
  Logic.bool_to_nat(
    Bool.and(
      Disciplines.name_discipline_bool(1n, Telematics.name_diagram(True{})),
      Disciplines.name_discipline_bool(1n, Telematics.name_diagram(False{}))))

# 10. Metamodel.NameExamples: reserved_user and wrong_predefined both fail NameDiscipline
def obs_10() -> Nat:
  Logic.bool_to_nat(
    Bool.or(
      Disciplines.name_discipline_bool(1n, Telematics.name_reserved_user()),
      Disciplines.name_discipline_bool(1n, Telematics.name_wrong_predefined())))

# 11. isolated_formula / repeated_formula retain isolated center and repeated arguments
def obs_11() -> Nat:
  Logic.bool_to_nat(
    Bool.and(
      FinLib.fin_eq(4n,
        Graph.apply_obj(1n, 0n, 4n, 4n, Telematics.ex_isolated_binding(), FinLib.ZeroIndex{}),
        Telematics.ex_one()),
      Bool.and(
        FinLib.fin_eq(4n,
          Graph.apply_map(3n, 2n, 4n, 4n, Telematics.ex_repeated_binding(), Telematics.f2_0()),
          Graph.apply_map(3n, 2n, 4n, 4n, Telematics.ex_repeated_binding(), Telematics.f2_1())),
        Bool.and(
          Disciplines.candidate_valid_bool(Diagram.ExtSym<Telematics.NoExtra>, 4n, 4n,
            Telematics.ex_graph(),
            Disciplines.of_formula(Diagram.ExtSym<Telematics.NoExtra>, 4n, 4n,
              Telematics.ex_graph(), Telematics.ex_isolated_formula())),
          Disciplines.candidate_valid_bool(Diagram.ExtSym<Telematics.NoExtra>, 4n, 4n,
            Telematics.ex_graph(),
            Disciplines.of_formula(Diagram.ExtSym<Telematics.NoExtra>, 4n, 4n,
              Telematics.ex_graph(), Telematics.ex_repeated_formula()))))))

# 12. IntegerRealization: decode(encode(-5)) = Some{-5} and extract on singleton/empty/multiple/wrong domain
def obs_12() -> Nat:
  Logic.bool_to_nat(
    Bool.and(
      IntLib.maybe_int_eq(
        IntegerVC.decode(2n, IntegerVC.encode(2n, IntLib.from_neg(5n))),
        Some{IntLib.from_neg(5n)}),
      Bool.and(
        IntLib.maybe_int_eq(
          IntegerVC.extract(2n, [IntegerVC.encode(2n, IntLib.from_neg(5n))]),
          Some{IntLib.from_neg(5n)}),
        Bool.and(
          IntLib.maybe_int_eq(IntegerVC.extract(2n, Nil{}), None{}),
          Bool.and(
            IntLib.maybe_int_eq(
              IntegerVC.extract(2n,
                [IntegerVC.encode(2n, IntLib.of_nat(2n)), IntegerVC.encode(2n, IntLib.of_nat(3n))]),
              None{}),
            IntLib.maybe_int_eq(
              IntegerVC.extract(2n, [IntegerVC.Obj{Telematics.f2_0()}]),
              None{}))))))

# 13. Telematics.raw: 4 classes, 5 arrows, 12 distinct effective declarations, WellFormed
def obs_13() -> Nat:
  Logic.bool_to_nat(
    Bool.and(
      Diagram.well_formed_bool(Telematics.VCSym, 4n, 5n, Telematics.telematics_raw()),
      Bool.and(
        NatLib.nat_eq(
          List.length(&2, Graph.Formula<Diagram.ExtSym<Telematics.VCSym>, 4n, 5n>,
            Graph.dp_decls(Diagram.ExtSym<Telematics.VCSym>, 4n, 5n,
              Diagram.raw_dp(Telematics.VCSym, 4n, 5n, Telematics.telematics_raw()))),
          12n),
        Bool.and(
          ListLib.nodup_nat(Telematics.telematics_decl_codes()),
          Predicates.vec_nodup_fin(5n, 5n, FinLib.indices(5n))))))

# 14. Telematics model (served=true, ecu=2, display=3) via Candidate (flips 1n -> 0n on mutation)
def obs_14() -> Nat:
  Logic.bool_to_nat(
    Candidate.check_telematics_model(True{}, IntLib.of_nat(2n), IntLib.of_nat(3n)))

# 15. Telematics model (served=true, ecu=2, display=2) via Candidate (1n in both)
def obs_15() -> Nat:
  Logic.bool_to_nat(
    Candidate.check_telematics_model(True{}, IntLib.of_nat(2n), IntLib.of_nat(2n)))

# 16. Telematics model (served=true, ecu=3, display=2) via Candidate (flips 0n -> 1n on mutation)
def obs_16() -> Nat:
  Logic.bool_to_nat(
    Candidate.check_telematics_model(True{}, IntLib.of_nat(3n), IntLib.of_nat(2n)))

# 17. Telematics model (served=false, ecu=3, display=2) via Candidate (1n in both, vacuous guard)
def obs_17() -> Nat:
  Logic.bool_to_nat(
    Candidate.check_telematics_model(False{}, IntLib.of_nat(3n), IntLib.of_nat(2n)))

# 18. Telematics negative versions using Telematics.telematics_vc_q7 directly
def obs_18() -> Nat:
  Logic.bool_to_nat(
    Bool.and(
      Bool.and(
        Telematics.telematics_eleven_builtins_hold(True{}, IntLib.from_neg(2n), IntLib.from_neg(1n)),
        Telematics.telematics_vc_q7(True{}, IntLib.from_neg(2n), IntLib.from_neg(1n))),
      Bool.not(
        Bool.and(
          Telematics.telematics_eleven_builtins_hold(True{}, IntLib.from_neg(1n), IntLib.from_neg(2n)),
          Telematics.telematics_vc_q7(True{}, IntLib.from_neg(1n), IntLib.from_neg(2n))))))

# 19. Guarded < / = / != comparators on served (2, 3) and unserved (3, 2)
def obs_19() -> Nat:
  Logic.bool_to_nat(
    Bool.and(
      IntegerVC.guarded_vc_bool(4n, IntegerVC.CmpLt{},
        Telematics.telematics_disp_ext(),
        Telematics.telematics_server_span(True{}),
        Telematics.telematics_version_span(),
        Telematics.telematics_int_real(IntLib.of_nat(2n), IntLib.of_nat(3n))),
      Bool.and(
        Bool.not(
          IntegerVC.guarded_vc_bool(4n, IntegerVC.CmpEq{},
            Telematics.telematics_disp_ext(),
            Telematics.telematics_server_span(True{}),
            Telematics.telematics_version_span(),
            Telematics.telematics_int_real(IntLib.of_nat(2n), IntLib.of_nat(3n)))),
        Bool.and(
          IntegerVC.guarded_vc_bool(4n, IntegerVC.CmpNe{},
            Telematics.telematics_disp_ext(),
            Telematics.telematics_server_span(True{}),
            Telematics.telematics_version_span(),
            Telematics.telematics_int_real(IntLib.of_nat(2n), IntLib.of_nat(3n))),
          Bool.and(
            IntegerVC.guarded_vc_bool(4n, IntegerVC.CmpLt{},
              Telematics.telematics_disp_ext(),
              Telematics.telematics_server_span(False{}),
              Telematics.telematics_version_span(),
              Telematics.telematics_int_real(IntLib.of_nat(3n), IntLib.of_nat(2n))),
            Bool.and(
              IntegerVC.guarded_vc_bool(4n, IntegerVC.CmpEq{},
                Telematics.telematics_disp_ext(),
                Telematics.telematics_server_span(False{}),
                Telematics.telematics_version_span(),
                Telematics.telematics_int_real(IntLib.of_nat(3n), IntLib.of_nat(2n))),
              IntegerVC.guarded_vc_bool(4n, IntegerVC.CmpNe{},
                Telematics.telematics_disp_ext(),
                Telematics.telematics_server_span(False{}),
                Telematics.telematics_version_span(),
                Telematics.telematics_int_real(IntLib.of_nat(3n), IntLib.of_nat(2n)))))))))

# [itest->req~clafer-finite-checker~1]
# [itest->req~clafer-checker-witnesses~1]
def main() -> List<&2, Nat>:
  [obs_00(), obs_01(), obs_02(), obs_03(), obs_04(),
   obs_05(), obs_06(), obs_07(), obs_08(), obs_09(),
   obs_10(), obs_11(), obs_12(), obs_13(), obs_14(),
   obs_15(), obs_16(), obs_17(), obs_18(), obs_19()]
