import Base
import ../../Common/Logic.bend as Logic
import ../../Common/Nat.bend as NatLib
import ../../Common/Int.bend as IntLib
import ../../Common/Fin.bend as FinLib
import ./Syntax.bend as Syntax
import ./MCS.bend as MCS
import ./Groups.bend as Groups
import ./Constraints.bend as Constraints
import ./Examples.bend as Examples
import ./Candidate.bend as Candidate

# Executable 23-element observation vector matching tests/bend_clafer_core_comparison.lean.
# Expected: [1, 0, 0, 0, 1, 0, 1, 0, 1, 0, 1, 0, 0, 1, 1, 0, 1, 0, 1, 0, 1, 0, 0]
# Mutated:  [1, 0, 0, 0, 1, 0, 1, 0, 1, 0, 1, 0, 0, 0, 1, 0, 1, 0, 1, 0, 1, 0, 0]

# 0. Clafer.Examples.sample is WellFormed
def obs_00() -> Nat:
  Logic.bool_to_nat(Syntax.ast_well_formed_bool(Examples.sample_ast()))

# 1. Clafer.Examples.orphan is not WellFormed
def obs_01() -> Nat:
  Logic.bool_to_nat(Syntax.ast_well_formed_bool(Examples.orphan_ast()))

# 2. Clafer.Examples.badParents is not WellFormed
def obs_02() -> Nat:
  Logic.bool_to_nat(Syntax.ast_well_formed_bool(Examples.bad_parents_ast()))

# 3. Defaults setDecl (some (numericParent one)) none fails
def obs_03() -> Nat:
  Logic.bool_to_nat(
    Syntax.defaults_ok_bool(
      Examples.set_decl(),
      Some{Examples.numeric_parent(NatLib.mandatory())},
      None{}))

# 4. opt provenance matters and referenceSet can extend referenceBag
def obs_04() -> Nat:
  Logic.bool_to_nat(
    Bool.and(
      Bool.and(
        NatLib.range_eq(
          Syntax.group_card_range(Syntax.GOpt{}),
          Syntax.group_card_range(Syntax.GBounds{NatLib.unrestricted()})),
        Bool.not(NatLib.range_eq(
          Syntax.group_card_child_default(Syntax.GOpt{}),
          Syntax.group_card_child_default(Syntax.GBounds{NatLib.unrestricted()})))),
      Syntax.can_extend_bool(Syntax.RefSet{}, Syntax.RefBag{})))

# 5. referenceBag cannot extend referenceSet
def obs_05() -> Nat:
  Logic.bool_to_nat(Syntax.can_extend_bool(Syntax.RefBag{}, Syntax.RefSet{}))

# 6. Clafer.MCS.Examples sample MCS is Valid
def obs_06() -> Nat:
  Logic.bool_to_nat(
    Bool.and(
      MCS.family_well_formed_bool(11n, Examples.mcs_sample_family()),
      MCS.labels_well_formed_bool(11n, Examples.mcs_sample_family())))

# 7. User declaration named "Sing" violates MCS label discipline
def obs_07() -> Nat:
  Logic.bool_to_nat(MCS.labels_well_formed_bool(11n, Examples.mcs_bad_sing_family()))

# 8. Clafer.Compile.Examples compiled output is valid and retains isolated vertex 4
def obs_08() -> Nat:
  Logic.bool_to_nat(
    Bool.and(
      Syntax.compile_input_ok_bool(Examples.compile_ast()),
      Bool.and(
        Examples.erased_family_valid(
          MCS.ast_len(Examples.compile_ast()),
          MCS.erase_ast_family(Examples.compile_ast())),
        Bool.and(
          Examples.all_maps_avoid(5n, 7n, Examples.f5_4(),
            Constraints.support_maps(5n, 7n, Examples.examples_support())),
          NatLib.nat_eq(
            FinLib.get(Nat, 5n,
              Constraints.support_class_ids(5n, 7n, Examples.examples_support()),
              Examples.f5_4()),
            2n)))))

# 9. Zero-map constraint support fails positive compile support guard
def obs_09() -> Nat:
  Logic.bool_to_nat(Syntax.compile_input_ok_bool(Examples.zero_constraint_ast()))

# 10. Compiled and glued inherited xor accepts 1 child
def obs_10() -> Nat:
  Logic.bool_to_nat(
    Bool.and(
      Groups.group_emitted_bool(7n, MCS.core_family(7n, Examples.group_core()), Examples.f7_1()),
      Candidate.check_group(7n, 4n, Examples.group_core(), Examples.group_cfg_1(), Examples.f7_1())))

# 11. Compiled and glued inherited xor rejects 2 children
def obs_11() -> Nat:
  Logic.bool_to_nat(
    Candidate.check_group(7n, 5n, Examples.group_core(), Examples.group_cfg_2(), Examples.f7_1()))

# 12. Inhabited empty-inventory xor context is rejected
def obs_12() -> Nat:
  Logic.bool_to_nat(
    Candidate.check_group(1n, 1n, Examples.empty_xor_core(),
      Examples.empty_xor_cfg_inhabited(), Examples.f1_0()))

# 13. Same object visible through own and inherited heads counts once for xor
# (routes through Candidate: flips 1n -> 0n under union_group_children mutation)
def obs_13() -> Nat:
  Logic.bool_to_nat(Candidate.check_overlap_group())

# 14. Clafer.Constraints.Examples.constraint is a valid resolved input
def obs_14() -> Nat:
  Logic.bool_to_nat(
    Bool.and(
      Constraints.support_resolved_bool(5n, 7n, Examples.examples_support(),
        Examples.sample_known_ids(), [1n]),
      Bool.and(
        Syntax.constraint_boundary_resolved_bool(Examples.sample_known_ids(),
          Examples.examples_boundary()),
        Examples.opt_ty_is_bool(5n,
          Constraints.typecheck_with_ctx(5n, 7n, Examples.examples_support(),
            Some{Examples.f5_1()}, Nil{}, Examples.examples_quantified())))))

# 15. Duplicate binder ID is rejected
def obs_15() -> Nat:
  Logic.bool_to_nat(Constraints.binders_nodup_bool(5n, [Examples.local_b(), Examples.local_b()]))

# 16. Denotation: intersection != difference, `no empty` holds, `joinedServer` denotes {ecu}
def obs_16() -> Nat:
  +b: Constraints.FinBinding<6n, 6n, 7n> = Examples.vn_binding(IntLib.of_nat(2n), IntLib.of_nat(3n))
  +env: Constraints.Env<7n> = Examples.vn_env()
  Logic.bool_to_nat(
    Bool.and(
      Examples.opt_mask_ne(7n,
        Constraints.eval(6n, 6n, 7n, b, env,
          Constraints.ESetOp{Constraints.SInter{}, Examples.vn_comp(), Examples.vn_self()}),
        Constraints.eval(6n, 6n, 7n, b, env,
          Constraints.ESetOp{Constraints.SDiff{}, Examples.vn_comp(), Examples.vn_self()})),
      Bool.and(
        Constraints.val_is_true(7n,
          Constraints.eval(6n, 6n, 7n, b, env, Constraints.ENo{Examples.vn_empty()})),
        Examples.opt_mask_eq(7n,
          Constraints.eval(6n, 6n, 7n, b, env, Examples.vn_joined_server()),
          Some{Constraints.VMask{Constraints.singleton_mask(7n, Examples.f7_0())}}))))

# 17. `some empty` fails
def obs_17() -> Nat:
  Logic.bool_to_nat(
    Constraints.val_is_true(7n,
      Constraints.eval(6n, 6n, 7n,
        Examples.vn_binding(IntLib.of_nat(2n), IntLib.of_nat(3n)),
        Examples.vn_env(),
        Constraints.e_some_coll(6n, 6n, Examples.vn_empty()))))

# 18. Nested binder shadowing holds and empty-domain quantifier with undefined body holds
def obs_18() -> Nat:
  +b: Constraints.FinBinding<6n, 6n, 7n> = Examples.vn_binding(IntLib.of_nat(2n), IntLib.of_nat(3n))
  +env: Constraints.Env<7n> = Examples.vn_env()
  Logic.bool_to_nat(
    Bool.and(
      Constraints.val_is_true(7n, Constraints.eval(6n, 6n, 7n, b, env, Examples.vn_shadow())),
      Constraints.val_is_true(7n,
        Constraints.eval(6n, 6n, 7n, b, env,
          Constraints.EAll{1n, Examples.vn_empty(), Examples.vn_undefined_cmp()}))))

# 19. Nonempty-domain quantifier with undefined body is undefined (denote = None{})
def obs_19() -> Nat:
  Logic.bool_to_nat(
    Syntax.maybe_is_some(Constraints.Value<7n>,
      Constraints.eval(6n, 6n, 7n,
        Examples.vn_binding(IntLib.of_nat(2n), IntLib.of_nat(3n)),
        Examples.vn_env(),
        Constraints.EAll{1n, Examples.vn_comp(), Examples.vn_undefined_cmp()})))

# 20. Version comparison holds for (ecu=2, display=3) and (ecu=2, display=2)
def obs_20() -> Nat:
  Logic.bool_to_nat(
    Bool.and(
      Constraints.val_is_true(7n,
        Constraints.eval(6n, 6n, 7n,
          Examples.vn_binding(IntLib.of_nat(2n), IntLib.of_nat(3n)),
          Examples.vn_env(), Examples.vn_comparison())),
      Constraints.val_is_true(7n,
        Constraints.eval(6n, 6n, 7n,
          Examples.vn_binding(IntLib.of_nat(2n), IntLib.of_nat(2n)),
          Examples.vn_env(), Examples.vn_comparison()))))

# 21. Version comparison fails for (ecu=3, display=2)
def obs_21() -> Nat:
  Logic.bool_to_nat(
    Constraints.val_is_true(7n,
      Constraints.eval(6n, 6n, 7n,
        Examples.vn_binding(IntLib.of_nat(3n), IntLib.of_nat(2n)),
        Examples.vn_env(), Examples.vn_comparison())))

# 22. Forged primitive annotation on version reference class is rejected
def obs_22() -> Nat:
  Logic.bool_to_nat(
    Constraints.support_resolved_bool(6n, 6n, Examples.vn_bad_support(),
      Examples.vn_known_ids(), [1n]))

# [itest->req~clafer-compile-groups~1]
# [itest->req~clafer-integer-extraction~1]
# [itest->req~clafer-finite-checker~1]
def main() -> List<&2, Nat>:
  [obs_00(), obs_01(), obs_02(), obs_03(), obs_04(),
   obs_05(), obs_06(), obs_07(), obs_08(), obs_09(),
   obs_10(), obs_11(), obs_12(), obs_13(), obs_14(),
   obs_15(), obs_16(), obs_17(), obs_18(), obs_19(),
   obs_20(), obs_21(), obs_22()]
