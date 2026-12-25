module

import Clafer.Behavioral
public meta import Lean.Elab.Command

/-! The optional source meaning stays independent of compilation and execution. -/
open Lean in
-- [utest->req~behavioral-snapshot-bridge~1]
run_cmd do
  for name in (← getEnv).header.moduleNames do
    if [ `Clafer.Compile, `Clafer.Verification,
         `Clafer.Behavioral.Lasso, `Clafer.Behavioral.Orbit,
         `Clafer.Behavioral.FiniteEvaluation, `Clafer.Behavioral.LassoValidation,
         `Clafer.Behavioral.FiniteSets, `Clafer.Behavioral.Verification,
         `Clafer.Behavioral.FinitePartial, `Clafer.Behavioral.FiniteComposition,
         `Clafer.Behavioral.TransitionSystem, `Clafer.Behavioral.TraceSystem,
         `Clafer.Behavioral.TemporalTester, `Clafer.Behavioral.ModelVerification,
         `Clafer.Behavioral.KInductionExamples,
         `Clafer.Behavioral.L2SStrengtheningExamples,
         `Clafer.Behavioral.BitVectorVerification,
         `Clafer.Behavioral.BitVectorExamples ].any
         (fun executionModule => executionModule.isPrefixOf name) then
      throwError "behavioral source semantics imported {name}"

#check Clafer.Behavioral.Trace.admissible_projection
#check Clafer.Behavioral.StaticCorrespondence.constant_admissible
#check Clafer.Behavioral.Formula.normalize_lower_agrees
#check Clafer.Behavioral.Formula.persistent_eventually_consistent
#check Clafer.Semantics.Groups.ChildObjects
#check Clafer.Semantics.Groups.Holds
#check Clafer.Behavioral.GroupObservation.holds_iff
#check Clafer.Behavioral.ReferenceObservation.snapshot_assignments
#check Clafer.Behavioral.ReferenceObservation.valid_finite_targets
#check Clafer.Behavioral.InheritedReference.Owner.unique
#check Clafer.Behavioral.InheritedReference.shared_head
#check Clafer.Behavioral.IntegerObservation.coerce_defined_iff
#check Clafer.Behavioral.IntegerObservation.agrees_with_extract
#check Clafer.Behavioral.Arithmetic.defined_iff
#check Clafer.Behavioral.Aggregate.fold_defined_iff
#check Clafer.Behavioral.Aggregate.select_singleton
#check Clafer.Behavioral.FilteredAggregate.foldFiltered_defined_iff
#check Clafer.Behavioral.FilteredAggregate.foldFiltered_eq_guarded_sum
#check Clafer.Behavioral.FilteredAggregate.foldFiltered_eq_strictIte_of_total
#check Clafer.Behavioral.FilteredAggregate.foldFiltered_eq_inverse_setRef
#check Clafer.Behavioral.BitVector.Realization.extract_empty_contrasts_integer_coerce
#check Clafer.Behavioral.BitVector.Binary.defined_iff
#check Clafer.Behavioral.BitVector.udiv_vs_smtUDiv
#check Clafer.Behavioral.BitVector.sdiv_intMin_negOne
#check Clafer.Behavioral.BitVector.rotl_negOne_bv6_boundary
#check Clafer.Behavioral.BitVector.literalFits_exact
#check Clafer.Behavioral.BitVector.foldBV_defined_iff
#check Clafer.Behavioral.BitVector.empty_extremeBV_operand
#check Clafer.Behavioral.FiniteSetIntersection.finsetCard_inter_eq_pbCount
#check Clafer.Behavioral.FiniteSetIntersection.ncard_inter_eq_pbCount
#check Clafer.Behavioral.FiniteSetIntersection.cardOp_inter_iff_pbCount
#check Clafer.Behavioral.FiniteSetIntersection.no_inter_iff_pb
#check Clafer.Behavioral.FiniteSetIntersection.some_inter_iff_pb
#check Clafer.Behavioral.FiniteSetIntersection.some_inter_iff_pbCount_ge_one
#check Clafer.Behavioral.FiniteSetIntersection.lone_inter_iff_pb
#check Clafer.Behavioral.FiniteSetIntersection.subsingleton_inter_iff_pbCount_le_one
#check Clafer.Behavioral.FiniteSetIntersection.one_inter_iff_pb
#check Clafer.Behavioral.FiniteSetIntersection.unique_inter_iff_pbCount_eq_one
#check Clafer.Behavioral.FiniteSetIntersection.partialInterCard_eq_guardedPb_of_covered
#check Clafer.Behavioral.FiniteSetIntersection.disjoint_clique_sum_le_card
#check Clafer.Behavioral.FiniteSetIntersection.disjoint_clique_exact_cover
#check Clafer.Behavioral.FiniteSetIntersection.strictMonoOn_cardOp_iff
#check Clafer.Behavioral.FiniteSetIntersection.strictAntiOn_cardOp_iff
#check Clafer.Behavioral.Structural.valid_iff_common
#check Clafer.Behavioral.Structural.Valid.refined_reference_agrees
#check Clafer.Behavioral.StructuralBinding.Resolution.ofRoles
#check Clafer.Behavioral.StructuralBinding.Resolution.coherent
#check Clafer.Behavioral.CapturedStatic.agrees
#check Clafer.Behavioral.PrimitiveExpression.finite_reference_operand
#check Clafer.Behavioral.Formula.extension_agrees
#check Clafer.Behavioral.Formula.total_agrees
#check Clafer.Behavioral.Formula.letSet_next_of_stable
#check Clafer.Behavioral.Formula.letSet_undefined_neither
#check Clafer.Behavioral.QuantifierPruning.implies_shortCircuit_satisfies_iff_defined
#check Clafer.Behavioral.QuantifierPruning.static_singleton_eq_iff_both_empty
#check Clafer.Behavioral.QuantifierPruning.quant_all_disj_symm_fold_satisfies
#check Clafer.Behavioral.QuantifierPruning.one_disj_symm_always_false
#check Clafer.Behavioral.QuantifierPruning.roundMul10_swap_asymm
#check Clafer.Behavioral.Formula.extractCommonNext_satisfies_iff
#check Clafer.Behavioral.Formula.extractNextDepth_satisfies_iff
#check Clafer.Behavioral.Formula.past_polarity_cover
#check Clafer.Behavioral.Formula.frameConstant_letSet_next_satisfies_iff
#check Clafer.Behavioral.Formula.frameConstant_letSet_always_satisfies_iff
#check Clafer.Behavioral.frameConstant_letOcc_sound
#check Clafer.Behavioral.Formula.satisfies_iff_lowered
#check Clafer.Behavioral.StaticObservation.signed_atom_agrees
#check Clafer.Behavioral.Initializers.Legacy.default_rejected
#check Clafer.Behavioral.AbsentReference.raw_empty
#check Clafer.Behavioral.AbsentReference.next_equalValue_live
#check Clafer.Behavioral.AbsentReference.counter_alive
#check Clafer.Behavioral.AbsentReference.forced_disappearance_unsat
#check Clafer.Behavioral.Formula.checkedCore_agrees
#check Clafer.Behavioral.Properties.Model.behavioral_core_iff
#check Clafer.Behavioral.Properties.Model.constant_iff

#check Clafer.Behavioral.Initializers.expansion_agrees
#check Clafer.Behavioral.Initializers.Transport.observation_preserved
#check Clafer.Behavioral.Initializers.Structure.single_fibers
#check Clafer.Behavioral.Initializers.Static.production_constant_agreement
#check Clafer.Behavioral.Initializers.Finality.production_equivalence

-- [utest->req~abstract-multiplicity~1]
#check Clafer.Behavioral.AbstractMultiplicity.valid_iff_global
#check Clafer.Behavioral.AbstractMultiplicity.snapshot_iff
#check Clafer.Behavioral.AbstractMultiplicity.constant_iff
#check Clafer.Behavioral.AbstractMultiplicity.model_satisfies_iff

-- [utest->req~behavioral-integer-aggregates~1]
#check Clafer.Behavioral.SetSumPartition.set_ref_fold_sum_eq_weightedIndicatorSum
#check Clafer.Behavioral.SetSumPartition.structural_set_ref_primitive_fold_eq_weightedIndicatorSum
#check Clafer.Behavioral.SetSumPartition.scopedPartialPartitionEquiv
#check Clafer.Behavioral.SetSumPartition.scopedTotalPartitionEquiv
#check Clafer.Behavioral.SetSumPartition.binPacking_partial_load_conservation
#check Clafer.Behavioral.SetSumPartition.binPacking_total_load_conservation
#check Clafer.Behavioral.SetSumPartition.optional_parent_guarded_sat_vs_unguarded_unsat
