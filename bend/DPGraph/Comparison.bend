import Base
import ../Common/Logic.bend as Logic
import ../Common/Nat.bend as NatLib
import ./Graph.bend as Graph
import ./Span.bend as Span
import ./Predicates.bend as Predicates
import ./Examples.bend as Examples
import ./Candidate.bend as Candidate

# Executable 20-element observation vector matching tests/bend_dpgraph_comparison.lean.
# Expected: [1, 0, 1, 1, 0, 0, 1, 1, 0, 1, 0, 1, 1, 1, 1, 0, 1, 1, 0, 1]
# Mutated:  [1, 0, 1, 1, 0, 0, 1, 1, 0, 1, 0, 1, 1, 1, 1, 0, 1, 0, 0, 1]

# 0. collapse satisfies equalArrows on sourceFormula
def obs_00() -> Nat:
  Logic.bool_to_nat(
    Graph.interp_eval(Examples.MarkSym, 3n, 2n, Examples.equal_arrows(),
      Graph.translate(Examples.MarkSym, 3n, 2n, 3n, 2n,
        Examples.source_formula(), Examples.collapse_map())))

# 1. id fails equalArrows on sourceFormula
def obs_01() -> Nat:
  Logic.bool_to_nat(
    Graph.interp_eval(Examples.MarkSym, 3n, 2n, Examples.equal_arrows(),
      Graph.translate(Examples.MarkSym, 3n, 2n, 3n, 2n,
        Examples.source_formula(), Graph.id_map(3n, 2n))))

# 2. Formula translation composition law on collapse and swap
def obs_02() -> Nat:
  Logic.bool_to_nat(
    Examples.mark_formula_eq(3n, 2n,
      Graph.translate(Examples.MarkSym, 3n, 2n, 3n, 2n,
        Graph.translate(Examples.MarkSym, 3n, 2n, 3n, 2n,
          Examples.source_formula(), Examples.collapse_map()),
        Examples.swap_map()),
      Graph.translate(Examples.MarkSym, 3n, 2n, 3n, 2n,
        Examples.source_formula(),
        Graph.comp_map(3n, 2n, 3n, 2n, 3n, 2n,
          Examples.collapse_map(), Examples.swap_map()))))

# 3. Reduct of targetModel along collapseHom is a sourceGraph model
def obs_03() -> Nat:
  Logic.bool_to_nat(
    Examples.equal_arrows_is_model_bool(3n, 2n, Examples.source_graph(),
      Graph.model_gmap(Examples.MarkSym, 3n, 2n, 3n, 2n, Examples.equal_arrows(),
        Examples.source_graph(), Examples.arity_graph(), Examples.restricted_model())))

# 4. parallel_span is not SetValued
def obs_04() -> Nat:
  Logic.bool_to_nat(Predicates.set_valued_bool(1n, Examples.parallel_span()))

# 5. first.comp second does not commute with reduced relational composite (Q1)
def obs_05() -> Nat:
  Logic.bool_to_nat(
    Predicates.commutation_bool(2n,
      Examples.first_span(), Examples.second_span(), Examples.reduced_comp_span()))

# 6. (first.comp second).red agrees with relationComp first.red second.red (Q1)
def obs_06() -> Nat:
  Logic.bool_to_nat(
    Examples.red_comp_agrees_bool(2n, 2n, 2n, Examples.first_span(), Examples.second_span()))

# 7. TargetMultiplicity [2..2] two
def obs_07() -> Nat:
  Logic.bool_to_nat(
    Predicates.target_mult_bool(1n, Examples.unit_ext(),
      NatLib.exact_range(2n), Examples.two_span()))

# 8. TargetMultiplicity [0..1] two fails
def obs_08() -> Nat:
  Logic.bool_to_nat(
    Predicates.target_mult_bool(1n, Examples.unit_ext(),
      NatLib.optional(), Examples.two_span()))

# 9. SourceMultiplicity [1..1] split
def obs_09() -> Nat:
  Logic.bool_to_nat(
    Predicates.source_mult_bool(2n, Examples.bool_ext(),
      NatLib.mandatory(), Examples.split_span()))

# 10. TargetMultiplicity [1..1] split fails
def obs_10() -> Nat:
  Logic.bool_to_nat(
    Predicates.target_mult_bool(2n, Examples.singleton0_ext(),
      NatLib.mandatory(), Examples.split_span()))

# 11. Inverse two two.inverse and relabeled_inverse
def obs_11() -> Nat:
  Logic.bool_to_nat(
    Bool.and(
      Predicates.inverse_bool(1n, Examples.two_span(),
        Span.inverse(1n, 1n, Examples.two_span())),
      Predicates.inverse_bool(1n, Examples.two_span(),
        Span.inverse(1n, 1n, Examples.lifted_two_span()))))

# 12. Commutation two (identity Unit) two and relabeled_commutation
def obs_12() -> Nat:
  Logic.bool_to_nat(
    Bool.and(
      Predicates.commutation_bool(1n, Examples.two_span(),
        Span.identity(1n), Examples.two_span()),
      Predicates.commutation_bool(1n, Examples.two_span(),
        Span.identity(1n), Examples.lifted_two_span())))

# 13. Cover partition and Disjoint partition (Q8)
def obs_13() -> Nat:
  Logic.bool_to_nat(
    Bool.and(
      Predicates.cover_bool(2n, 2n, Examples.bool_ext(), Examples.partition_legs()),
      Predicates.disjoint_bool(2n, 2n, Examples.partition_legs())))

# 14. Disjoint bagPartition and not SetValued (bagPartition 0)
def obs_14() -> Nat:
  Logic.bool_to_nat(
    Bool.and(
      Predicates.disjoint_bool(2n, 2n, Examples.bag_partition_legs()),
      Bool.not(Predicates.set_valued_bool(2n, Examples.bag_partition_leg0()))))

# 15. Disjoint (repeated singletonImage false) fails (Q8)
def obs_15() -> Nat:
  Logic.bool_to_nat(Predicates.disjoint_bool(2n, 2n, Examples.repeated_legs()))

# 16. Inclusion properInclusion, not Inclusion permutation, not Inclusion duplicatedIdentity
def obs_16() -> Nat:
  Logic.bool_to_nat(
    Bool.and(
      Predicates.inclusion_bool(2n, Examples.singleton0_ext(),
        Examples.bool_ext(), Examples.proper_inclusion()),
      Bool.and(
        Bool.not(Predicates.inclusion_bool(2n, Examples.bool_ext(),
          Examples.bool_ext(), Examples.permutation_span())),
        Bool.not(Predicates.inclusion_bool(1n, Examples.unit_ext(),
          Examples.unit_ext(), Examples.duplicated_identity())))))

# 17. Key [bagKey] via Candidate (flips 1n -> 0n under bag_sensitive_keys mutation)
def obs_17() -> Nat:
  Logic.bool_to_nat(Candidate.check_bag_key_witness())

# 18. Key Remarriage.spouses fails
def obs_18() -> Nat:
  Logic.bool_to_nat(
    Predicates.bag_key_bool(2n, 2n, Examples.bool_ext(), Examples.remarriage_spouses()))

# 19. Key Remarriage.spouseDate holds
def obs_19() -> Nat:
  Logic.bool_to_nat(
    Predicates.bag_key_bool(2n, 3n, Examples.bool_ext(), Examples.remarriage_spouse_date()))

# [itest->req~clafer-finite-checker~1]
# [itest->req~clafer-checker-witnesses~1]
def main() -> List<&2, Nat>:
  [obs_00(), obs_01(), obs_02(), obs_03(), obs_04(),
   obs_05(), obs_06(), obs_07(), obs_08(), obs_09(),
   obs_10(), obs_11(), obs_12(), obs_13(), obs_14(),
   obs_15(), obs_16(), obs_17(), obs_18(), obs_19()]
