"""Check Bend proofs, compare exact Lean candidates, and challenge a mutation."""

import argparse
import itertools
import json
import os
from pathlib import Path
import re
import shutil
import tempfile
import time

from initializers import check_initializers
from kernel_checks import check_kernel
from parallel import resolve_jobs, run_slices
from runner import SliceSpec, run_slice
from runtime import HERE, ROOT, digest, prepare
from support import run, verdict


COMMON_SPEC = SliceSpec(
    name='common',
    label='Common primitives (Nat/Int/Fin/List/Range)',
    directory='Common',
    modules=(
        'Logic.bend',
        'Nat.bend',
        'Int.bend',
        'Fin.bend',
        'List.bend',
        'Candidate.bend',
        'Comparison.bend',
        'LAWS.bend',
        'PROOF.bend',
    ),
    laws=(
        'bool_eq_refl',
        'bool_eq_sound',
        'bool_eq_complete',
        'true_unique',
        'nat_eq_refl',
        'nat_eq_sound',
        'nat_eq_complete',
        'le_sound',
        'le_complete',
        'in_range_sound',
        'in_range_complete',
        'int_eq_refl',
        'int_eq_sound',
        'int_eq_complete',
        'int_tdiv_zero',
        'fin_eq_refl',
        'fin_eq_sound',
        'fin_eq_complete',
        'vec_ext',
        'str_eq_refl',
        'candidate_range_exact',
        'observations',
    ),
    expected=[1, 1, 0, 1, 0, 1, 1, 0, 1, 1, 1, 1, 1, 0],
    mutated=[1, 1, 0, 1, 0, 1, 1, 0, 1, 1, 1, 1, 1, 1],
    mutation_file='Common/Candidate.bend',
    mutation_before='def check_upper_bounds() -> Bool:\n  True{}',
    mutation_after='def check_upper_bounds() -> Bool:\n  False{}',
    mutation_location='candidate_range_exact',
    lean_oracle='tests/bend_common_comparison.lean',
    mutant_files=(
        'Logic.bend',
        'Nat.bend',
        'Int.bend',
        'Fin.bend',
        'List.bend',
        'Candidate.bend',
        'Comparison.bend',
    ),
    correspondence='Common (Nat/Int/Fin/List/Range)',
)


# [itest->req~clafer-finite-checker~1]
# [itest->req~behavioral-integer-arithmetic~1]
def check_common(command, environment, out):
    run_slice(COMMON_SPEC, command, environment, out)


DPGRAPH_SPEC = SliceSpec(
    name='dpgraph',
    label='DPGraph finite graphs, spans, built-in predicates and counting',
    directory='DPGraph',
    modules=(
        'Graph.bend',
        'Span.bend',
        'Predicates.bend',
        'Examples.bend',
        'Candidate.bend',
        'Comparison.bend',
        'LAWS.bend',
        'PROOF.bend',
    ),
    laws=(
        'translate_id',
        'translate_comp',
        'hom_comp_assoc',
        'reduct_id',
        'reduct_comp',
        'satisfies_translate',
        'inverse_inverse',
        'red_comp',
        'count_in_range_to_in_range',
        'in_range_to_count_in_range',
        'source_target_duality',
        'inverse_symm',
        'one_iff_total_single',
        'inclusion_implies_subset',
        'key_zero_iff_subsingleton',
        'cover_zero_iff_empty',
        'functional_key_iff_bag_key',
        'bag_key_separates_multiplicity',
        'observations',
    ),
    expected=[1, 0, 1, 1, 0, 0, 1, 1, 0, 1, 0, 1, 1, 1, 1, 0, 1, 1, 0, 1],
    mutated=[1, 0, 1, 1, 0, 0, 1, 1, 0, 1, 0, 1, 1, 1, 1, 0, 1, 0, 0, 1],
    mutation_file='DPGraph/Candidate.bend',
    mutation_before='def bag_sensitive_keys() -> Bool:\n  True{}',
    mutation_after='def bag_sensitive_keys() -> Bool:\n  False{}',
    mutation_location='bag_key_separates_multiplicity',
    lean_oracle='tests/bend_dpgraph_comparison.lean',
    mutant_files=(
        'Graph.bend',
        'Span.bend',
        'Predicates.bend',
        'Examples.bend',
        'Candidate.bend',
        'Comparison.bend',
    ),
    correspondence='DPGraph (Graph, Span, Predicates)',
)


# [itest->req~clafer-finite-checker~1]
# [itest->req~clafer-checker-witnesses~1]
def check_dpgraph(command, environment, out):
    run_slice(DPGRAPH_SPEC, command, environment, out)


FORMALCD_SPEC = SliceSpec(
    name='formalcd',
    label='FormalCD finite class diagrams, disciplines, guarded VC and Figure 21b telematics',
    directory='FormalCD',
    modules=(
        'Diagram.bend',
        'Disciplines.bend',
        'IntegerVC.bend',
        'Telematics.bend',
        'Candidate.bend',
        'Comparison.bend',
        'LAWS.bend',
        'PROOF.bend',
    ),
    laws=(
        'well_formed_sound',
        'well_formed_complete',
        'restrict_extend',
        'cd_hom_comp_assoc',
        'cd_reduct_id',
        'cd_reduct_comp',
        'to_of_formula',
        'zero_arrow_not_total',
        'descend_well_formed',
        'decode_encode',
        'extract_encoded',
        'extract_empty',
        'extract_multiple',
        'extract_wrong_domain',
        'guarded_vc_vacuous_unserved',
        'telematics_well_formed',
        'telematics_twelve_declarations',
        'telematics_vc_q7_direction',
        'observations',
    ),
    expected=[1, 0, 0, 0, 0, 0, 0, 1, 1, 1, 0, 1, 1, 1, 1, 1, 0, 1, 1, 1],
    mutated=[1, 0, 0, 0, 0, 0, 0, 1, 1, 1, 0, 1, 1, 1, 0, 1, 1, 1, 1, 1],
    mutation_file='FormalCD/Candidate.bend',
    mutation_before='def vc_q7_direction() -> Bool:\n  True{}',
    mutation_after='def vc_q7_direction() -> Bool:\n  False{}',
    mutation_location='telematics_vc_q7_direction',
    lean_oracle='tests/bend_formalcd_comparison.lean',
    mutant_files=(
        'Diagram.bend',
        'Disciplines.bend',
        'IntegerVC.bend',
        'Telematics.bend',
        'Candidate.bend',
        'Comparison.bend',
    ),
    correspondence='FormalCD (Diagram, Disciplines, IntegerVC, Telematics)',
)


# [itest->req~clafer-finite-checker~1]
# [itest->req~clafer-checker-witnesses~1]
def check_formalcd(command, environment, out):
    run_slice(FORMALCD_SPEC, command, environment, out)


CLAFER_CORE_SPEC = SliceSpec(
    name='clafer_core',
    label='Clafer/Core resolved syntax, MCS, effective groups and constraints',
    directory='Clafer/Core',
    modules=(
        'Syntax.bend',
        'MCS.bend',
        'Groups.bend',
        'Constraints.bend',
        'Examples.bend',
        'Candidate.bend',
        'Comparison.bend',
        'LAWS.bend',
        'PROOF.bend',
    ),
    laws=(
        'role_endpoints_present',
        'root_shape_no_maps',
        'opt_child_default_differs',
        'can_extend_basic_only_basic',
        'erase_preserves_shape',
        'ancestor_refl',
        'empty_group_holds_iff',
        'direct_group_agrees',
        'group_holds_sound',
        'group_holds_complete',
        'widen_denote_invariant',
        'empty_universal_true',
        'nonempty_undefined_universal_none',
        'extract_encoded_singleton',
        'extract_empty_none',
        'extract_wrong_domain_none',
        'compare_versions_not_less',
        'group_overlap_counts_once',
        'observations',
    ),
    expected=[1, 0, 0, 0, 1, 0, 1, 0, 1, 0, 1, 0, 0, 1, 1, 0, 1, 0, 1, 0, 1, 0, 0],
    mutated=[1, 0, 0, 0, 1, 0, 1, 0, 1, 0, 1, 0, 0, 0, 1, 0, 1, 0, 1, 0, 1, 0, 0],
    mutation_file='Clafer/Core/Candidate.bend',
    mutation_before='def union_group_children() -> Bool:\n  True{}',
    mutation_after='def union_group_children() -> Bool:\n  False{}',
    mutation_location='group_overlap_counts_once',
    lean_oracle='tests/bend_clafer_core_comparison.lean',
    mutant_files=(
        'Syntax.bend',
        'MCS.bend',
        'Groups.bend',
        'Constraints.bend',
        'Examples.bend',
        'Candidate.bend',
        'Comparison.bend',
    ),
    correspondence='Clafer/Core (Syntax, MCS, Groups, Constraints)',
)


# [itest->req~clafer-compile-groups~1]
# [itest->req~clafer-integer-extraction~1]
# [itest->req~clafer-finite-checker~1]
def check_clafer_core(command, environment, out):
    run_slice(CLAFER_CORE_SPEC, command, environment, out)


CLAFER_VERIFICATION_SPEC = SliceSpec(
    name='clafer_verification',
    label='Clafer/Verification structural semantics, finite checker, protocol and import',
    directory='Clafer/Verification',
    modules=(
        'Semantics.bend',
        'Finite.bend',
        'Protocol.bend',
        'Import.bend',
        'Examples.bend',
        'Candidate.bend',
        'Comparison.bend',
        'LAWS.bend',
        'PROOF.bend',
    ),
    laws=(
        'structural_valid_sound',
        'structural_valid_complete',
        'check_sound',
        'check_complete',
        'failed_predicates_empty_iff',
        'rename_preserves_check',
        'duplicate_objects_rejected',
        'missing_root_rejected',
        'ill_typed_rejected',
        'success_tables_valid',
        'verify_correct_sound',
        'verify_correct_complete',
        'unused_propagates',
        'admitted_well_formed',
        'admitted_supported',
        'run_correct_sound',
        'run_correct_complete',
        'range_data_injective',
        'candidate_counts_reference_heads',
        'observations',
    ),
    expected=[1, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 1, 0, 0, 1, 0, 1, 0, 2, 5, 8, 1, 0, 0],
    mutated=[1, 0, 1, 1, 0, 0, 0, 1, 0, 0, 0, 1, 1, 0, 0, 1, 0, 1, 0, 2, 5, 8, 1, 0, 0],
    mutation_file='Clafer/Verification/Candidate.bend',
    mutation_before='def count_reference_heads() -> Bool:\n  True{}',
    mutation_after='def count_reference_heads() -> Bool:\n  False{}',
    mutation_location='candidate_counts_reference_heads',
    lean_oracle='tests/bend_clafer_verification_comparison.lean',
    mutant_files=(
        'Semantics.bend',
        'Finite.bend',
        'Protocol.bend',
        'Import.bend',
        'Examples.bend',
        'Candidate.bend',
        'Comparison.bend',
    ),
    correspondence='Clafer/Verification (Semantics, Finite, Protocol, Import)',
)


# [itest->req~clafer-finite-checker~1]
# [itest->req~clafer-checker-witnesses~1]
# [itest->req~clafer-effective-core~1]
def check_clafer_verification(command, environment, out):
    run_slice(CLAFER_VERIFICATION_SPEC, command, environment, out)


BEHAVIORAL_TRACES_SPEC = SliceSpec(
    name='behavioral_traces',
    label='Clafer/Behavioral/TracesLifetime identities, snapshots, lifetimes and past logic',
    directory='Clafer/Behavioral/TracesLifetime',
    modules=(
        'Trace.bend',
        'Snapshot.bend',
        'Lifetime.bend',
        'Past.bend',
        'Examples.bend',
        'Candidate.bend',
        'Comparison.bend',
        'LAWS.bend',
        'PROOF.bend',
    ),
    laws=(
        'parent_stable',
        'end_then_start',
        'root_starts_iff_zero',
        'root_never_ends',
        'constant_starts_iff_zero',
        'constant_never_ends',
        'constant_valid_of_check',
        'next_lower',
        'eventually_lower',
        'always_lower',
        'until_lower',
        'eventually_cancel',
        'always_before_end',
        'previous_dual',
        'historically_dual',
        'triggered_dual',
        'once_lower',
        'once_reset',
        'lifetime_always_stops_at_gap',
        'observations',
    ),
    expected=[1, 1, 1, 1, 0, 0, 1, 1, 0, 1, 1, 0, 1, 1, 0, 1, 0, 0, 1, 1],
    mutated=[1, 1, 1, 1, 0, 0, 1, 1, 0, 1, 1, 0, 1, 1, 0, 0, 0, 0, 1, 1],
    mutation_file='Clafer/Behavioral/TracesLifetime/Candidate.bend',
    mutation_before='def stop_at_parent_gap() -> Bool:\n  True{}',
    mutation_after='def stop_at_parent_gap() -> Bool:\n  False{}',
    mutation_location='lifetime_always_stops_at_gap',
    lean_oracle='tests/bend_behavioral_traces_comparison.lean',
    mutant_files=(
        'Trace.bend',
        'Snapshot.bend',
        'Lifetime.bend',
        'Past.bend',
        'Examples.bend',
        'Candidate.bend',
        'Comparison.bend',
    ),
    correspondence='Clafer/Behavioral/{Trace,Snapshot,Lifetime,Past}',
)


# [itest->req~behavioral-structural-compatibility~1]
# [itest->req~clafer-finite-checker~1]
# [itest->req~clafer-checker-witnesses~1]
def check_behavioral_traces(command, environment, out):
    run_slice(BEHAVIORAL_TRACES_SPEC, command, environment, out)


BEHAVIORAL_FORMULAS_SPEC = SliceSpec(
    name='behavioral_formulas',
    label='Clafer/Behavioral/FormulasIntegers environments, formulas, normalization/lowering and integers',
    directory='Clafer/Behavioral/FormulasIntegers',
    modules=(
        'Environment.bend',
        'Formula.bend',
        'NormLower.bend',
        'Integers.bend',
        'Examples.bend',
        'Candidate.bend',
        'Comparison.bend',
        'LAWS.bend',
        'PROOF.bend',
    ),
    laws=(
        'lookup_push_zero',
        'lookup_push_succ',
        'double_negation',
        'persistent_eventually_consistent',
        'normalize_agrees',
        'lower_agrees',
        'lower_not_agrees',
        'coerce_empty_zero',
        'coerce_singleton',
        'extract_empty_none',
        'divide_zero_none',
        'rem_zero_none',
        'add_unbounded_defined',
        'mul_unbounded_defined',
        'fold_empty_sum_zero',
        'fold_empty_prod_one',
        'extreme_empty_none',
        'signed_tdiv_tmod_identity',
        'source_eval_normalizes_first',
        'observations',
    ),
    expected=[1, 0, 1, 0, 0, 1, 1, 1, 1, 1, 1, 0, 1, 0, 1, 0, 1, 1, 0, 1],
    mutated=[0, 0, 1, 0, 0, 1, 1, 1, 1, 1, 1, 0, 1, 0, 1, 0, 1, 1, 0, 1],
    mutation_file='Clafer/Behavioral/FormulasIntegers/Candidate.bend',
    mutation_before='def normalize_before_lower() -> Bool:\n  True{}',
    mutation_after='def normalize_before_lower() -> Bool:\n  False{}',
    mutation_location='source_eval_normalizes_first',
    lean_oracle='tests/bend_behavioral_formulas_comparison.lean',
    mutant_files=(
        'Environment.bend',
        'Formula.bend',
        'NormLower.bend',
        'Integers.bend',
        'Examples.bend',
        'Candidate.bend',
        'Comparison.bend',
    ),
    correspondence='Clafer/Behavioral/{Environment,Formula,Denotation,Normalization,Lowering,IntegerObservation,Arithmetic,Aggregate}',
)


# [itest->req~behavioral-integer-coercion~1]
# [itest->req~behavioral-integer-arithmetic~1]
# [itest->req~clafer-finite-checker~1]
# [itest->req~clafer-checker-witnesses~1]
def check_behavioral_formulas(command, environment, out):
    run_slice(BEHAVIORAL_FORMULAS_SPEC, command, environment, out)


BEHAVIORAL_OBSERVATION_SPEC = SliceSpec(
    name='behavioral_observation',
    label='Clafer/Behavioral/Observation references, structural compatibility, primitives, partiality and anchors',
    directory='Clafer/Behavioral/Observation',
    modules=(
        'References.bend',
        'Structural.bend',
        'Primitives.bend',
        'Partial.bend',
        'Examples.bend',
        'Candidate.bend',
        'Comparison.bend',
        'LAWS.bend',
        'PROOF.bend',
    ),
    laws=(
        'group_live_count_agrees',
        'absent_parent_heads_empty',
        'absent_head_no_deref',
        'owner_unique',
        'owner_declared_own',
        'shared_head_views_agree',
        'of_effective_preserves_wf',
        'common_fragment_valid_agrees',
        'refined_reference_coherent',
        'target_link_retains_head',
        'captured_static_agrees_singleton',
        'coerce_empty_zero_vs_extract_none',
        'division_zero_none',
        'fold_empty_identities',
        'undefined_neither_sign',
        'total_agrees_partial',
        'completion_independence',
        'checked_core_agrees',
        'let_set_next_of_stable',
        'anchors_births_deaths_iff',
        'strict_boolean_defined_exact',
        'observations',
    ),
    expected=[1, 1, 0, 1, 0, 1, 1, 0, 0, 0, 0, 1, 1, 1, 1, 0, 0, 0, 1, 0, 1, 1, 0, 0],
    mutated=[1, 1, 0, 1, 0, 1, 1, 0, 0, 0, 0, 1, 1, 1, 1, 0, 0, 1, 1, 0, 1, 1, 0, 0],
    mutation_file='Clafer/Behavioral/Observation/Candidate.bend',
    mutation_before='def strict_boolean_definedness() -> Bool:\n  True{}',
    mutation_after='def strict_boolean_definedness() -> Bool:\n  False{}',
    mutation_location='strict_boolean_defined_exact',
    lean_oracle='tests/bend_behavioral_observation_comparison.lean',
    mutant_files=(
        'References.bend',
        'Structural.bend',
        'Primitives.bend',
        'Partial.bend',
        'Examples.bend',
        'Candidate.bend',
        'Comparison.bend',
    ),
    correspondence='Clafer/Behavioral/{GroupObservation,ReferenceObservation,InheritedReference,Structural*,PrimitiveExpression,Partial*,LetCapture,Anchors}',
)


# [itest->req~behavioral-structural-compatibility~1]
# [itest->req~clafer-compile-groups~1]
# [itest->req~clafer-finite-checker~1]
# [itest->req~clafer-checker-witnesses~1]
def check_behavioral_observation(command, environment, out):
    run_slice(BEHAVIORAL_OBSERVATION_SPEC, command, environment, out)


BEHAVIORAL_PATTERNS_SPEC = SliceSpec(
    name='behavioral_patterns',
    label='Clafer/Behavioral/Patterns modifiers, transitions, 30-cell patterns, properties, absent refs and abstract multiplicity',
    directory='Clafer/Behavioral/Patterns',
    modules=(
        'Modifiers.bend',
        'Transitions.bend',
        'Patterns.bend',
        'Properties.bend',
        'AbstractMult.bend',
        'Examples.bend',
        'Candidate.bend',
        'Comparison.bend',
        'LAWS.bend',
        'PROOF.bend',
    ),
    laws=(
        'stable_iff_adjacent',
        'effective_modifier_monotone',
        'final_implies_final_target',
        'modifier_expand_agrees',
        'transition_precondition_step_agrees',
        'transition_chain_sequence_agrees',
        'transition_chain_expand_agrees',
        'pattern_expand_agrees_all_30',
        'pattern_response_interval_and_first_opener',
        'd2_pattern_regressions',
        'counterexample_iff_not_asserts',
        'possible_iff_with_scenario',
        'constraint_root_and_nested_holds',
        'absent_deref_and_capture_empty',
        'next_equal_value_requires_live',
        'next_distinct_and_disappearance_contradiction',
        'absent_arithmetic_vs_value_transition',
        'abstract_mult_source_and_omitted',
        'abstract_mult_valid_iff_global_and_snapshot',
        'observations',
    ),
    expected=[1, 0, 0, 0, 1, 0, 0, 1, 0, 1, 0, 0, 1, 0, 0, 1, 1, 1, 0, 1, 1, 0, 0, 0],
    mutated=[1, 0, 0, 0, 1, 0, 0, 1, 0, 1, 0, 0, 1, 1, 1, 1, 1, 1, 0, 1, 1, 0, 0, 0],
    mutation_file='Clafer/Behavioral/Patterns/Candidate.bend',
    mutation_before='def d2_corrected_patterns() -> Bool:\n  True{}',
    mutation_after='def d2_corrected_patterns() -> Bool:\n  False{}',
    mutation_location='d2_pattern_regressions',
    lean_oracle='tests/bend_behavioral_patterns_comparison.lean',
    mutant_files=(
        'Modifiers.bend',
        'Transitions.bend',
        'Patterns.bend',
        'Properties.bend',
        'AbstractMult.bend',
        'Examples.bend',
        'Candidate.bend',
        'Comparison.bend',
    ),
    correspondence='Clafer/Behavioral/{Modifiers,Properties,Transitions,Patterns,AbsentReference,AbstractMultiplicity}',
)


# [itest->req~behavioral-structural-compatibility~1]
# [itest->req~clafer-finite-checker~1]
# [itest->req~clafer-checker-witnesses~1]
def check_behavioral_patterns(command, environment, out):
    run_slice(BEHAVIORAL_PATTERNS_SPEC, command, environment, out)


BEHAVIORAL_INITIALIZERS_SPEC = SliceSpec(
    name='behavioral_initializers',
    label='Clafer/Behavioral/Initializers transport, bounds, classification, clock selection and lowering',
    directory='Clafer/Behavioral/Initializers',
    modules=(
        'Transport.bend',
        'Bounds.bend',
        'Classification.bend',
        'Lowering.bend',
        'Examples.bend',
        'Candidate.bend',
        'Comparison.bend',
        'LAWS.bend',
        'PROOF.bend',
    ),
    laws=(
        'transport_restore_move',
        'transport_restore_push',
        'transport_choose_defined_iff',
        'transport_attach_parent_root',
        'legacy_default_rejected',
        'guarded_empty_and_undefined',
        'guarded_empty_rhs_rejected',
        'birth_iff_not_previous',
        'past_enclosing_guard_agrees',
        'scalar_sound',
        'aggregate_iff_singletons_scalar',
        'aggregate_iff_singletons_head_bound',
        'choose_preserves_scalar',
        'classification_ordinary_default_single',
        'classification_explicit_bound_independent',
        'classification_explicit_collection_and_constant',
        'bundle_append_iff',
        'constant_trace_compatibility',
        'finalref_births_iff_every',
        'anchor_and_modifier_lowering_free',
        'explicit_clock_overrides_shorthand',
        'observations',
    ),
    expected=[1, 0, 1, 0, 1, 0, 0, 1, 0, 1, 0, 1, 0, 1, 0, 0, 1, 1, 1, 1, 0, 0, 1, 0],
    mutated=[1, 0, 1, 0, 1, 0, 0, 1, 0, 1, 0, 1, 0, 1, 0, 0, 1, 1, 0, 0, 1, 0, 1, 0],
    mutation_file='Clafer/Behavioral/Initializers/Candidate.bend',
    mutation_before='def honor_explicit_clock() -> Bool:\n  True{}',
    mutation_after='def honor_explicit_clock() -> Bool:\n  False{}',
    mutation_location='explicit_clock_overrides_shorthand',
    lean_oracle='tests/bend_behavioral_initializers_comparison.lean',
    mutant_files=(
        'Transport.bend',
        'Bounds.bend',
        'Classification.bend',
        'Lowering.bend',
        'Examples.bend',
        'Candidate.bend',
        'Comparison.bend',
    ),
    correspondence='Clafer/Behavioral/{Initializer*,ExplicitAnchors,ModifierLowering}',
)


# [itest->req~behavioral-structural-compatibility~1]
# [itest->req~clafer-finite-checker~1]
# [itest->req~clafer-checker-witnesses~1]
def check_behavioral_initializers(command, environment, out):
    run_slice(BEHAVIORAL_INITIALIZERS_SPEC, command, environment, out)


BEHAVIORAL_VERIFICATION_SPEC = SliceSpec(
    name='behavioral_verification',
    label='Clafer/Behavioral/Verification finite lassos, orbits, history machines, strict partial programs and composition',
    directory='Clafer/Behavioral/Verification',
    modules=(
        'Lasso.bend',
        'Orbit.bend',
        'Machine.bend',
        'FiniteEval.bend',
        'Composition.bend',
        'Examples.bend',
        'Candidate.bend',
        'Comparison.bend',
        'LAWS.bend',
        'PROOF.bend',
    ),
    laws=(
        'loop_index_none_iff',
        'raw_admit_none_iff',
        'lasso_clock_first',
        'lasso_clock_add',
        'lasso_starts_ends_parent_agree',
        'lasso_valid_iff_unfold',
        'orbit_until_step',
        'orbit_no_goal_of_closed',
        'orbit_scan_agrees',
        'orbit_representative',
        'mstate_encode_inj',
        'machine_previous_agrees',
        'machine_since_agrees',
        'machine_search_until_agrees',
        'quant_finite_agrees',
        'core_finite_agrees',
        'equal_clock_different_past',
        'check_at_correct_and_missing_adapter',
        'checked_obs_and_program_agrees',
        'body_check_and_common_check_correct',
        'strict_domain_guards_partial_check',
        'observations',
    ),
    expected=[1, 0, 0, 1, 1, 1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 0, 1, 1],
    mutated=[1, 0, 0, 1, 1, 1, 0, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 0, 1, 1, 1, 0],
    mutation_file='Clafer/Behavioral/Verification/Candidate.bend',
    mutation_before='def check_strict_domain() -> Bool:\n  True{}',
    mutation_after='def check_strict_domain() -> Bool:\n  False{}',
    mutation_location='strict_domain_guards_partial_check',
    lean_oracle='tests/bend_behavioral_verification_comparison.lean',
    mutant_files=(
        'Lasso.bend',
        'Orbit.bend',
        'Machine.bend',
        'FiniteEval.bend',
        'Composition.bend',
        'Examples.bend',
        'Candidate.bend',
        'Comparison.bend',
    ),
    correspondence='Clafer/Behavioral/{Orbit,FiniteOrbit,FiniteMachine,Lasso*,FiniteEvaluation,FiniteSets,Verification,FinitePartial,Composition,FiniteComposition}',
)


# [itest->req~clafer-finite-checker~1]
# [itest->req~clafer-checker-witnesses~1]
def check_behavioral_verification(command, environment, out):
    run_slice(BEHAVIORAL_VERIFICATION_SPEC, command, environment, out)


BEHAVIORAL_LET_REWRITE_SPEC = SliceSpec(
    name='behavioral_let_rewrite',
    label='Clafer/Behavioral/LetRewrite equality-guarded quantifier vs. let-capture rewrite boundary',
    directory='Clafer/Behavioral/LetRewrite',
    modules=(
        'Rewrite.bend',
        'Examples.bend',
        'Candidate.bend',
        'Comparison.bend',
        'LAWS.bend',
        'PROOF.bend',
    ),
    laws=(
        'undefined_satisfies_neither',
        'res_and_defined_iff',
        'res_imp_defined_iff',
        'mask_eq_refl_and_sound',
        'parent_cancel_next_defined',
        'extract_empty_eq_none',
        'coerce_empty_eq_zero',
        'quant_defined_implies_head_body_defined',
        'quant_head_match_tail_vacuous',
        'can_rewrite_rejects_nonint',
        'div_zero_quant_rejected',
        'observations',
    ),
    expected=[1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1],
    mutated=[1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1],
    mutation_file='Clafer/Behavioral/LetRewrite/Candidate.bend',
    mutation_before='def strict_quant_implication() -> Bool:\n  True{}',
    mutation_after='def strict_quant_implication() -> Bool:\n  False{}',
    mutation_location='div_zero_quant_rejected',
    lean_oracle='tests/bend_behavioral_let_rewrite_comparison.lean',
    mutant_files=(
        'Rewrite.bend',
        'Examples.bend',
        'Candidate.bend',
        'Comparison.bend',
    ),
    correspondence='Clafer/Behavioral/{LetCapture,LetCaptureExamples}',
)


# [utest->req~behavioral-environments~1]
# [utest->req~behavioral-reference-atoms~1]
def check_behavioral_let_rewrite(command, environment, out):
    run_slice(BEHAVIORAL_LET_REWRITE_SPEC, command, environment, out)


BEHAVIORAL_GUARDED_SAFETY_SPEC = SliceSpec(
    name='behavioral_guarded_safety',
    label='Clafer/Behavioral/GuardedSafety 1-step relational safety duality under let/Boolean/list-quantifier guards with T2 cancellation',
    directory='Clafer/Behavioral/GuardedSafety',
    modules=(
        'GuardedSafety.bend',
        'Examples.bend',
        'Candidate.bend',
        'Comparison.bend',
        'LAWS.bend',
        'PROOF.bend',
    ),
    laws=(
        'next_t2_cancelled_def',
        'next_t2_cancelled_denote',
        'neg_next_t2_cancelled',
        'next_imp_t2_cancelled',
        'absent_speed_curr_rejected',
        'absent_speed_next_rejected',
        'ads_decel_step_sound',
        'monitor_step_delayed_equations',
        'observations',
    ),
    expected=[1, 0, 0, 0, 1, 1, 0, 0, 1, 1, 0],
    mutated=[1, 0, 0, 0, 0, 1, 0, 0, 1, 1, 0],
    mutation_file='Clafer/Behavioral/GuardedSafety/Candidate.bend',
    mutation_before=(
        'def next_denote_step(+a: GS.SLForm, +pos: Bool, +env: GS.Env(), +s_next: GS.AdsState) -> Bool:\n'
        '  Logic.imp_bool(GS.st_parent(s_next), eval_sl_denote(a, pos, env, s_next))'
    ),
    mutation_after=(
        'def next_denote_step(+a: GS.SLForm, +pos: Bool, +env: GS.Env(), +s_next: GS.AdsState) -> Bool:\n'
        '  match pos:\n'
        '    case True{}: Logic.imp_bool(GS.st_parent(s_next), eval_sl_denote(a, True{}, env, s_next))\n'
        '    case False{}: Bool.and(GS.st_parent(s_next), eval_sl_denote(a, False{}, env, s_next))'
    ),
    mutation_location='next_t2_cancelled_denote',
    lean_oracle='tests/bend_behavioral_guarded_safety_comparison.lean',
    mutant_files=(
        'GuardedSafety.bend',
        'Examples.bend',
        'Candidate.bend',
        'Comparison.bend',
    ),
    correspondence='Clafer/Behavioral/{TemporalTester,ModelVerification,KInductionExamples}',
)


# [utest->req~behavioral-k-induction~1]
def check_behavioral_guarded_safety(command, environment, out):
    run_slice(BEHAVIORAL_GUARDED_SAFETY_SPEC, command, environment, out)


BEHAVIORAL_CAPACITY_BOUNDS_SPEC = SliceSpec(
    name='behavioral_capacity_bounds',
    label='Clafer/Behavioral/CapacityBounds temporal per-parent capacity bounds and single-leaf collapse',
    directory='Clafer/Behavioral/CapacityBounds',
    modules=(
        'CapacityBounds.bend',
        'Examples.bend',
        'Candidate.bend',
        'Comparison.bend',
        'LAWS.bend',
        'PROOF.bend',
    ),
    laws=(
        'static_cap_sound',
        'final_lane_ever_live_le_one',
        'pigeonhole_add_sub_sound',
        'pigeonhole_list_sound',
        'pigeonhole_saturated_one',
        'pigeonhole_saturated_outside_zero',
        'collapse_preserves_has_wait',
        'collapse_preserves_step_count',
        'collapse_single_slot_p0',
        'collapse_single_slot_p1',
        'collapse_ever_live_le_two',
        'collapse_ever_live_shrinks',
        'single_slot_blocks_two_waits',
        'candidate_collapse_slot_sound',
        'candidate_collapse_single_slot',
        'drop_scope_when_k_gt_s_rejected',
        'observations',
    ),
    expected=[1, 1, 1, 1, 1, 1, 0, 0],
    mutated=[1, 1, 1, 1, 0, 1, 0, 1],
    mutation_file='Clafer/Behavioral/CapacityBounds/Candidate.bend',
    mutation_before='    case CB.Wait1{}: CB.Wait0{}',
    mutation_after='    case CB.Wait1{}: CB.Wait1{}',
    mutation_location='candidate_collapse_slot_sound',
    lean_oracle='tests/bend_behavioral_capacity_bounds_comparison.lean',
    mutant_files=(
        'CapacityBounds.bend',
        'Examples.bend',
        'Candidate.bend',
        'Comparison.bend',
    ),
    correspondence='Clafer/Behavioral/{CapacityBounds,CapacityPoolRestriction,LeafQuotient,CapacityBoundsExamples}',
)


# [utest->req~behavioral-k-induction~1]
# [itest->req~clafer-finite-checker~1]
# [itest->req~clafer-checker-witnesses~1]
def check_behavioral_capacity_bounds(command, environment, out):
    run_slice(BEHAVIORAL_CAPACITY_BOUNDS_SPEC, command, environment, out)


BEHAVIORAL_K_INDUCTION_SPEC = SliceSpec(
    name='behavioral_k_induction',
    label='Clafer/Behavioral/KInduction symbolic transition systems, k-induction, T1 scope latches, temporal testers and l2s',
    directory='Clafer/Behavioral/KInduction',
    modules=(
        'TransitionSystem.bend',
        'TraceSystem.bend',
        'TemporalTester.bend',
        'Examples.bend',
        'Candidate.bend',
        'Comparison.bend',
        'LAWS.bend',
        'PROOF.bend',
    ),
    laws=(
        'k_induction_sound',
        'k_induction_strengthened',
        'counter_step_nonneg',
        'counter_path_nonneg',
        'counter_nonneg',
        'counter_no_lasso',
        'loop_simple_step2_sound',
        'slot_obs_congruence_prop',
        'slot_obs_congruence_trans',
        'slot_obs_simple_step2_sound',
        'buchi_return_inf_fair_obs_congruence',
        'buchi_trap_inv_init',
        'buchi_trap_inv_step',
        'buchi_trap_inv_implies_not_bad',
        'buchi_trap_l2s_never_bad',
        'prev_init_ne_succ',
        'prev_repro_obs_congruence_trans',
        'prev_dec_no_init_path_2',
        'registered_latch_loop_outer_true',
        'user_scope_primitive_unbounded',
        'ever_count_monotone',
        'ever_count_run_monotone',
        'final_adjacent_implies_stable',
        'initial_birth_enforces_child',
        'always_tester_trace_sound',
        'weak_until_tester_trace_sound',
        'strong_until_relax_trace_sound',
        'prev_tester_trace_exact',
        'since_tester_trace_exact',
        'next_tester_trace_exact',
        'liveness_testers_stutter_rejected_by_fairness',
        'safety_duality_next_prev',
        'safety_duality_always_once',
        'safety_duality_weak_until_since',
        'safety_duality_lifetime_next',
        'safety_duality_lifetime_always',
        't2_parent_death_cancels_next',
        'relax_liveness_sound_monotone',
        'one_eventually_syntactic_relax_unsound',
        'registered_inner_latch_blocks_bogus_loop',
        'observations',
    ),
    expected=[1, 1, 0, 1, 1, 0, 1, 0, 1, 1, 1, 0, 1, 1],
    mutated=[1, 1, 0, 1, 1, 0, 1, 0, 1, 1, 1, 1, 1, 1],
    mutation_file='Clafer/Behavioral/KInduction/Candidate.bend',
    mutation_before='def register_inner_edge_latch() -> Bool:\n  True{}',
    mutation_after='def register_inner_edge_latch() -> Bool:\n  False{}',
    mutation_location='registered_inner_latch_blocks_bogus_loop',
    lean_oracle='tests/bend_behavioral_k_induction_comparison.lean',
    mutant_files=(
        'TransitionSystem.bend',
        'TraceSystem.bend',
        'TemporalTester.bend',
        'Examples.bend',
        'Candidate.bend',
        'Comparison.bend',
    ),
    correspondence='Clafer/Behavioral/{TransitionSystem,TraceSystem,TemporalTester,ModelVerification,KInductionExamples}',
)


# [utest->req~behavioral-k-induction~1]
# [itest->req~clafer-finite-checker~1]
# [itest->req~clafer-checker-witnesses~1]
def check_behavioral_k_induction(command, environment, out):
    run_slice(BEHAVIORAL_K_INDUCTION_SPEC, command, environment, out)


BEHAVIORAL_FILTERED_AGGREGATE_SPEC = SliceSpec(
    name='behavioral_filtered_aggregate',
    label='Clafer/Behavioral/FilteredAggregate filtered comprehension aggregates, guarded-term lowering, D3 strict-ite boundary and VM-packing inverse set-reference equivalence',
    directory='Clafer/Behavioral/FilteredAggregate',
    modules=(
        'FilteredAggregate.bend',
        'Examples.bend',
        'Candidate.bend',
        'Comparison.bend',
        'LAWS.bend',
        'PROOF.bend',
    ),
    laws=(
        'eval_filtered_empty',
        'eval_filtered_eq_guarded',
        'strict_ite_agrees_when_total',
        'strict_ite_fails_on_unselected_none',
        'strict_ite_fails_on_vm_packing_witness',
        'filter_none_fails',
        'vm_packing_inverse_agrees',
        'candidate_lower_term_sound',
        'candidate_lower_eq_filtered',
        'observations',
    ),
    expected=[1, 1, 0, 1, 0, 1, 0, 1, 0, 1, 1, 1, 1],
    mutated=[1, 1, 0, 1, 0, 1, 0, 1, 0, 0, 0, 1, 0],
    mutation_file='Clafer/Behavioral/FilteredAggregate/Candidate.bend',
    mutation_before='  FA.guarded_term(op, p, v)',
    mutation_after='  FA.strict_ite_term(op, p, v)',
    mutation_location='candidate_lower_term_sound',
    lean_oracle='tests/bend_behavioral_filtered_aggregate_comparison.lean',
    mutant_files=(
        'FilteredAggregate.bend',
        'Examples.bend',
        'Candidate.bend',
        'Comparison.bend',
    ),
    correspondence='Clafer/Behavioral/{FilteredAggregate,FilteredAggregateExamples}',
)


# [utest->req~behavioral-integer-aggregates~1]
# [itest->req~clafer-finite-checker~1]
# [itest->req~clafer-checker-witnesses~1]
def check_behavioral_filtered_aggregate(command, environment, out):
    run_slice(BEHAVIORAL_FILTERED_AGGREGATE_SPEC, command, environment, out)


BEHAVIORAL_BITVECTOR_SPEC = SliceSpec(
    name='behavioral_bitvector',
    label='Clafer/Behavioral/BitVector fixed-width bitvectors, D3 strict partiality, wrapping folds and rotate boundaries',
    directory='Clafer/Behavioral/BitVector',
    modules=(
        'BitVector.bend',
        'Examples.bend',
        'Candidate.bend',
        'Comparison.bend',
        'LAWS.bend',
        'PROOF.bend',
    ),
    laws=(
        'of_nat_to_nat',
        'of_int_to_int',
        'extract_empty_none',
        'extract_singleton',
        'extract_pair_none',
        'extract_empty_contrasts_int_coerce',
        'bv4_not_not',
        'bv4_and_comm',
        'bv4_or_comm',
        'bv4_xor_comm',
        'bv4_xor_self',
        'bv4_add_comm',
        'bv4_add_zero_r',
        'bv4_sub_self',
        'bv4_mul_comm',
        'bv4_mul_one_r',
        'bv4_shl_ge4',
        'bv4_lshr_ge4',
        'bv4_ashr_ge4',
        'bv4_rotr_rotl',
        'bv4_rotl_rotr',
        'bv4_udiv_zero_none',
        'bv4_urem_zero_none',
        'bv4_sdiv_zero_none',
        'bv4_srem_zero_none',
        'bv4_sdiv_int_min_neg_one',
        'bv4_srem_int_min_neg_one',
        'fold_sum_empty',
        'fold_prod_empty',
        'extreme_min_empty_extract_none',
        'candidate_udiv_zero_none',
        'candidate_extract_empty_none',
        'observations',
    ),
    expected=[1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1],
    mutated=[1, 1, 1, 1, 0, 1, 1, 1, 0, 1, 1, 1],
    mutation_file='Clafer/Behavioral/BitVector/Candidate.bend',
    mutation_before='    case True{}: None{}',
    mutation_after='    case True{}: Some{BV.all_ones()}',
    mutation_location='candidate_udiv_zero_none',
    lean_oracle='tests/bend_behavioral_bitvector_comparison.lean',
    mutant_files=(
        'BitVector.bend',
        'Examples.bend',
        'Candidate.bend',
        'Comparison.bend',
    ),
    correspondence='Clafer/Behavioral/{BitVector,BitVectorVerification,BitVectorExamples}',
)


# [utest->req~behavioral-reference-atoms~1]
# [itest->req~clafer-finite-checker~1]
# [itest->req~clafer-checker-witnesses~1]
def check_behavioral_bitvector(command, environment, out):
    run_slice(BEHAVIORAL_BITVECTOR_SPEC, command, environment, out)


BEHAVIORAL_L2S_STRENGTHENING_SPEC = SliceSpec(
    name='behavioral_l2s_strengthening',
    label='Clafer/Behavioral/L2SStrengthening generalized Buchi l2s invariant strengthening, obs-respecting boundary, emptiness and vacuity',
    directory='Clafer/Behavioral/L2SStrengthening',
    modules=(
        'L2SStrengthening.bend',
        'Examples.bend',
        'Candidate.bend',
        'Comparison.bend',
        'LAWS.bend',
        'PROOF.bend',
    ),
    laws=(
        'strengthen_lemma_init_ok',
        'strengthen_lemma_step_preserved',
        'strengthen_lemma_path_invariant',
        'strengthen_restrict_l2s_seen_viol_step',
        'strengthen_restrict_l2s_never_bad',
        'saved_ok_strengthened_l2s_step1_sound',
        'inf_branch_obs_congruence',
        'inf_branch_lemma_not_invariant',
        'inf_branch_strengthened_certifies_bad',
        'hidden_base_obs_congruence',
        'restrict_preserves_obs_congruence',
        'hidden_non_obs_lemma_breaks_congruence',
        'non_inv_restrict_l2s_never_bad',
        'non_inv_unrestricted_has_bad_lasso',
        'vacuous_all_prefixes_valid',
        'vacuous_emptiness_inv_init',
        'vacuous_emptiness_inv_step',
        'vacuous_emptiness_never_bad',
        'vacuous_asserts_all',
        'vacuous_iff_asserts_false',
        'feasible_inf_obs_congruence',
        'feasible_inf_emptiness_certifies_bad',
        'counter_has_succ',
        'counter_no_loop_012',
        'candidate_admits_only_congruent_lemmas',
        'observations',
    ),
    expected=[1, 0, 1, 1, 0, 0, 1, 1, 1, 0],
    mutated=[1, 0, 1, 1, 1, 0, 1, 1, 1, 0],
    mutation_file='Clafer/Behavioral/L2SStrengthening/Candidate.bend',
    mutation_before='def require_obs_respecting_lemma() -> Bool:\n  True{}',
    mutation_after='def require_obs_respecting_lemma() -> Bool:\n  False{}',
    mutation_location='candidate_admits_only_congruent_lemmas',
    lean_oracle='tests/bend_behavioral_l2s_strengthening_comparison.lean',
    mutant_files=(
        'L2SStrengthening.bend',
        'Examples.bend',
        'Candidate.bend',
        'Comparison.bend',
    ),
    correspondence='Clafer/Behavioral/{TransitionSystem,ModelVerification,L2SStrengtheningExamples}',
)


# [utest->req~behavioral-k-induction~1]
# [itest->req~clafer-finite-checker~1]
# [itest->req~clafer-checker-witnesses~1]
def check_behavioral_l2s_strengthening(command, environment, out):
    run_slice(BEHAVIORAL_L2S_STRENGTHENING_SPEC, command, environment, out)


BEHAVIORAL_INDEXED_SEQUENCE_SPEC = SliceSpec(
    name='behavioral_indexed_sequence',
    label='Clafer/Behavioral/IndexedSequence compile-time indexed sequences, balanced unions, inclusive ranges and monomorphization hygiene',
    directory='Clafer/Behavioral/IndexedSequence',
    modules=(
        'IndexedSequence.bend',
        'Examples.bend',
        'Candidate.bend',
        'Comparison.bend',
        'LAWS.bend',
        'PROOF.bend',
    ),
    laws=(
        'row_major_roundtrip',
        'of_row_major_roundtrip',
        'zero_dim_size_l',
        'zero_dim_size_r',
        'balanced_union_nil',
        'balanced_union_eq_fold_union',
        'rel_image_balanced_union',
        'for_range_empty_of_gt',
        'for_range_mem_sound',
        'for_range_mem_complete',
        'for_range_hi_in_range',
        'mask_card_union_disjoint',
        'mask_sum_union_disjoint',
        'balanced_union_card_disjoint',
        'balanced_union_sum_disjoint',
        'aliasing_slot_discrepancy',
        'candidate_for_range_inclusive',
        'candidate_for_range_contains_hi',
        'zero_dim_no_request',
        'bidirectional_hygiene_preserves_sub',
        'empty_slice_gt_fold_neutral',
        'empty_slice_nil_fold_neutral',
        'observations',
    ),
    expected=[1, 1, 1, 0, 0, 1, 1, 1, 1, 1, 0, 1, 1, 1],
    mutated=[1, 1, 1, 0, 0, 1, 1, 1, 0, 1, 0, 1, 1, 1],
    mutation_file='Clafer/Behavioral/IndexedSequence/Candidate.bend',
    mutation_before='def for_range_len(+lo: Nat, +hi: Nat) -> Nat:\n  1n+IS.nat_sub(hi, lo)',
    mutation_after='def for_range_len(+lo: Nat, +hi: Nat) -> Nat:\n  IS.nat_sub(hi, lo)',
    mutation_location='candidate_for_range_inclusive',
    lean_oracle='tests/bend_behavioral_indexed_sequence_comparison.lean',
    mutant_files=(
        'IndexedSequence.bend',
        'Examples.bend',
        'Candidate.bend',
        'Comparison.bend',
    ),
    correspondence='Clafer/Behavioral/{IndexedSequence,IndexedSequenceExamples}',
)


# [itest->req~behavioral-structural-compatibility~1]
# [utest->req~behavioral-integer-aggregates~1]
def check_behavioral_indexed_sequence(command, environment, out):
    run_slice(BEHAVIORAL_INDEXED_SEQUENCE_SPEC, command, environment, out)


BEHAVIORAL_SYMMETRY_BREAKING_SPEC = SliceSpec(
    name='behavioral_symmetry_breaking',
    label='Clafer/Behavioral/SymmetryBreaking static per-parent disjoint slicing and temporal first-appearance Releases symmetry breaking',
    directory='Clafer/Behavioral/SymmetryBreaking',
    modules=(
        'SymmetryBreaking.bend',
        'Examples.bend',
        'Candidate.bend',
        'Comparison.bend',
        'LAWS.bend',
        'PROOF.bend',
    ),
    laws=(
        'slice_end_le_sum',
        'slice_disjoint_next',
        'slice_fits_pool',
        'releases_1p_eq_ft_le',
        'releases_mp_eq_lex',
        'releases_mp_eq_simple',
        'swap01_preserves_count',
        'swap12_preserves_count',
        'swap01_preserves_parent_live',
        'swap12_preserves_parent_live',
        'sort3_preserves_counts',
        'sort3_preserves_parent_live',
        'sort3_preserves_card1',
        'sort3_satisfies_releases',
        'card1_pair_key_le_implies_releases',
        'releases_1p_blocks_slot1_only_at_0',
        'cyclic_double_break_unsat',
        'candidate_releases_mp_exact',
        'observations',
    ),
    expected=[1, 1, 0, 0, 1, 0, 1, 0, 1, 0, 0],
    mutated=[1, 1, 0, 0, 0, 0, 1, 0, 1, 0, 0],
    mutation_file='Clafer/Behavioral/SymmetryBreaking/Candidate.bend',
    mutation_before=(
        'def release_guard(+p: Bool, +c: Bool, +ok: Bool) -> Bool:\n'
        '  Bool.and(p, Logic.imp_bool(c, ok))'
    ),
    mutation_after=(
        'def release_guard(+p: Bool, +c: Bool, +ok: Bool) -> Bool:\n'
        '  Bool.and(p, ok)'
    ),
    mutation_location='candidate_releases_mp_exact',
    lean_oracle='tests/bend_behavioral_symmetry_breaking_comparison.lean',
    mutant_files=(
        'SymmetryBreaking.bend',
        'Examples.bend',
        'Candidate.bend',
        'Comparison.bend',
    ),
    correspondence='Clafer/Behavioral/{SymmetryBreaking,SymmetryBreakingExamples}',
)


# [utest->req~behavioral-identities~1]
# [utest->req~behavioral-k-induction~1]
# [itest->req~clafer-finite-checker~1]
# [itest->req~clafer-checker-witnesses~1]
def check_behavioral_symmetry_breaking(command, environment, out):
    run_slice(BEHAVIORAL_SYMMETRY_BREAKING_SPEC, command, environment, out)


BEHAVIORAL_QUANTIFIER_PRUNING_SPEC = SliceSpec(
    name='behavioral_quantifier_pruning',
    label='Clafer/Behavioral/QuantifierPruning D3 strict-definedness dead-pair pruning, static singleton inequality and symmetric-pair folding',
    directory='Clafer/Behavioral/QuantifierPruning',
    modules=(
        'QuantifierPruning.bend',
        'Examples.bend',
        'Candidate.bend',
        'Comparison.bend',
        'LAWS.bend',
        'PROOF.bend',
    ),
    laws=(
        'undefined_satisfies_neither',
        'res_imp_defined_iff',
        'res_and_defined_iff',
        'res_or_defined_iff',
        'imp_false_short_circuit_of_defined',
        'imp_false_undef_diverges',
        'and_false_short_circuit_of_defined',
        'and_false_undef_diverges',
        'or_true_short_circuit_of_defined',
        'or_true_undef_diverges',
        'static_singleton_ne_of_nonempty',
        'optional_both_empty_eq_true',
        'all_disj_symm_fold',
        'all_non_disj_symm_fold',
        'some_disj_symm_fold',
        'some_non_disj_symm_fold',
        'no_disj_symm_fold',
        'no_non_disj_symm_fold',
        'count_disj_symm_even',
        'one_lone_disj_fold_diverges',
        'defined_asymm_fold_diverges',
        'round_mul10_comm',
        'round_mul10_non_assoc_and_fold_diverges',
        'candidate_dead_branch_sound',
        'observations',
    ),
    expected=[1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1],
    mutated=[1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1],
    mutation_file='Clafer/Behavioral/QuantifierPruning/Candidate.bend',
    mutation_before='def guard_dead_branch_defined() -> Bool:\n  True{}',
    mutation_after='def guard_dead_branch_defined() -> Bool:\n  False{}',
    mutation_location='candidate_dead_branch_sound',
    lean_oracle='tests/bend_behavioral_quantifier_pruning_comparison.lean',
    mutant_files=(
        'QuantifierPruning.bend',
        'Examples.bend',
        'Candidate.bend',
        'Comparison.bend',
    ),
    correspondence='Clafer/Behavioral/{QuantifierPruning,QuantifierPruningExamples}',
)


# [utest->req~behavioral-reference-atoms~1]
# [utest->req~behavioral-formula-denotation~1]
def check_behavioral_quantifier_pruning(command, environment, out):
    run_slice(BEHAVIORAL_QUANTIFIER_PRUNING_SPEC, command, environment, out)


BEHAVIORAL_FINITE_SET_INTERSECTION_SPEC = SliceSpec(
    name='behavioral_finite_set_intersection',
    label='Clafer/Behavioral/FiniteSetIntersection PB lowering, exact disjoint clique covers and monotonic lookup rewrites',
    directory='Clafer/Behavioral/FiniteSetIntersection',
    modules=(
        'FiniteSetIntersection.bend',
        'Examples.bend',
        'Candidate.bend',
        'Comparison.bend',
        'LAWS.bend',
        'PROOF.bend',
    ),
    laws=(
        'pb_count_eq_true_card',
        'pb_count_le_dom_card',
        'pb_no_2sat_eq_zero',
        'pb_some_eq_ge_one',
        'pb_lone_eq_le_one',
        'pb_one_eq_one',
        'partial_inter_card_none_l',
        'partial_inter_card_none_r',
        'partial_inter_card_eq_guarded_pb',
        'pb_card_le_neg_false',
        'disjoint_clique_sum_le_dom_card',
        'disjoint_clique_exact_cover',
        'strict_mono_preserves_card_op',
        'strict_anti_flips_card_op',
        'candidate_lower_inter_card_sound',
        'candidate_mono_rewrite_sound',
        'observations',
    ),
    expected=[1, 1, 1, 1, 0, 1, 1, 0, 1, 1, 1, 0, 1],
    mutated=[1, 1, 1, 1, 0, 1, 1, 0, 1, 1, 1, 1, 1],
    mutation_file='Clafer/Behavioral/FiniteSetIntersection/Candidate.bend',
    mutation_before='def is_safe_increasing_table(+n: Nat, +tbl: FinLib.Vec(IntLib.Integer, n)) -> Bool:\n  FSI.is_strict_mono_vec(n, tbl)',
    mutation_after='def is_safe_increasing_table(+n: Nat, +tbl: FinLib.Vec(IntLib.Integer, n)) -> Bool:\n  FSI.is_weak_mono_vec(n, tbl)',
    mutation_location='candidate_mono_rewrite_sound',
    lean_oracle='tests/bend_behavioral_finite_set_intersection_comparison.lean',
    mutant_files=(
        'FiniteSetIntersection.bend',
        'Examples.bend',
        'Candidate.bend',
        'Comparison.bend',
    ),
    correspondence='Clafer/Behavioral/{FiniteSetIntersection,FiniteSetIntersectionExamples}',
)


# [utest->req~behavioral-reference-atoms~1]
def check_behavioral_finite_set_intersection(command, environment, out):
    run_slice(BEHAVIORAL_FINITE_SET_INTERSECTION_SPEC, command, environment, out)


BEHAVIORAL_SET_SUM_PARTITION_SPEC = SliceSpec(
    name='behavioral_set_sum_partition',
    label='Clafer/Behavioral/SetSumPartition set-reference weighted indicator sums, bag multiplicity, functional-partition duality and optional-parent guarding',
    directory='Clafer/Behavioral/SetSumPartition',
    modules=(
        'SetSumPartition.bend',
        'Examples.bend',
        'Candidate.bend',
        'Comparison.bend',
        'LAWS.bend',
        'PROOF.bend',
    ),
    laws=(
        'int_add_comm',
        'int_add_assoc',
        'count_head_target_eq_bool_of_distinct',
        'set_ref_fold_sum_eq_indicator_sum',
        'unselected_head_entry_irrelevant',
        'bag_dup_occ_ne_indicator',
        'bag_dup_occ_is_ten',
        'bag_dup_indicator_is_five',
        'owner_rel_roundtrip',
        'rel_owner_roundtrip',
        'rel_of_owner_is_lone',
        'rel_of_total_owner_is_one',
        'owner_of_one_is_total',
        'is_one_implies_is_lone',
        'bin_packing_partial_conservation',
        'bin_packing_unused_conservation',
        'bin_packing_total_conservation',
        'bin_load_absent_parent_zero',
        'guarded_vacuous_when_opt_absent',
        'unguarded_false_unsat_when_item_mandatory',
        'candidate_compile_ref_sum_sound',
        'candidate_opt_guard_sound',
        'observations',
    ),
    expected=[1, 1, 1, 0, 1, 1, 1, 0, 1, 0],
    mutated=[1, 1, 0, 0, 1, 1, 1, 0, 1, 0],
    mutation_file='Clafer/Behavioral/SetSumPartition/Candidate.bend',
    mutation_before='    case SSP.BagRef{}: SSP.fold_sum_heads(heads, targets)',
    mutation_after='    case SSP.BagRef{}: SSP.indicator_sum_targets(targets, heads)',
    mutation_location='candidate_compile_ref_sum_sound',
    lean_oracle='tests/bend_behavioral_set_sum_partition_comparison.lean',
    mutant_files=(
        'SetSumPartition.bend',
        'Examples.bend',
        'Candidate.bend',
        'Comparison.bend',
    ),
    correspondence='Clafer/Behavioral/{SetSumPartition,SetSumPartitionExamples}',
)


# [utest->req~behavioral-integer-aggregates~1]
# [itest->req~clafer-finite-checker~1]
# [itest->req~clafer-checker-witnesses~1]
def check_behavioral_set_sum_partition(command, environment, out):
    run_slice(BEHAVIORAL_SET_SUM_PARTITION_SPEC, command, environment, out)


BEHAVIORAL_NEXT_DISTRIBUTION_SPEC = SliceSpec(
    name='behavioral_next_distribution',
    label='Clafer/Behavioral/NextDistribution general X-distribution, extractCommonNext and polarity coverage',
    directory='Clafer/Behavioral/NextDistribution',
    modules=(
        'NextDistribution.bend',
        'Examples.bend',
        'Candidate.bend',
        'Comparison.bend',
        'LAWS.bend',
        'PROOF.bend',
    ),
    laws=(
        'not_next_sat_eq',
        'bin_next_sat_eq',
        'ite_next_sat_eq',
        'or_next_eq_not_imp_next',
        'denote_polarity_cover',
        'extract_common_next_def_sound',
        'extract_common_next_denote_sound',
        'extract_common_next_sound',
        'extract_next_depth_sound',
        'mutable_let_breaks_next_pull',
        'mutable_quant_breaks_next_pull',
        'frame_const_let_next_sat_eq',
        'frame_const_let_always_sat_eq',
        'let_occ_preserves_bag_sum',
        'let_occ_bag_drop_breaks_sum',
        'let_occ_shadow_clears_outer',
        'let_occ_shadow_leak_breaks_sum',
        'observations',
    ),
    expected=[1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 1, 1, 1, 1],
    mutated=[0, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 1, 1, 1, 1],
    mutation_file='Clafer/Behavioral/NextDistribution/Candidate.bend',
    mutation_before='    case ND.FLetDom{body}: None{}',
    mutation_after='    case ND.FLetDom{body}: map_let_dom(extract_common_next(body))',
    mutation_location='extract_common_next_def_sound',
    lean_oracle='tests/bend_behavioral_next_distribution_comparison.lean',
    mutant_files=(
        'NextDistribution.bend',
        'Examples.bend',
        'Candidate.bend',
        'Comparison.bend',
    ),
    correspondence='Clafer/Behavioral/{NextDistribution,NextDistributionExamples}',
)


# [utest->req~behavioral-formula-denotation~1]
# [utest->req~behavioral-signed-normalization~1]
# [utest->req~behavioral-reference-atoms~1]
# [utest->req~behavioral-past-formulas~1]
def check_behavioral_next_distribution(command, environment, out):
    run_slice(BEHAVIORAL_NEXT_DISTRIBUTION_SPEC, command, environment, out)


SLICES = (
    check_initializers,
    check_common,
    check_dpgraph,
    check_formalcd,
    check_clafer_core,
    check_clafer_verification,
    check_behavioral_traces,
    check_behavioral_formulas,
    check_behavioral_observation,
    check_behavioral_patterns,
    check_behavioral_initializers,
    check_behavioral_verification,
    check_behavioral_let_rewrite,
    check_behavioral_guarded_safety,
    check_behavioral_capacity_bounds,
    check_behavioral_k_induction,
    check_behavioral_filtered_aggregate,
    check_behavioral_bitvector,
    check_behavioral_l2s_strengthening,
    check_behavioral_indexed_sequence,
    check_behavioral_symmetry_breaking,
    check_behavioral_quantifier_pruning,
    check_behavioral_finite_set_intersection,
    check_behavioral_set_sum_partition,
    check_behavioral_next_distribution,
)


def candidates():
    return [{"optional": optional, "counts": list(counts)}
            for optional in (True, False) for size in range(4)
            for counts in itertools.product(range(4), repeat=size)]


def evaluate(command, directory, environment, cases, log):
    calls = []
    for case in cases:
        counts = ", ".join(f"{n}n" for n in case["counts"])
        mode = "Optional" if case["optional"] else "Mandatory"
        calls.append(f"Checker.check([{counts}], Model.{mode}{{}})")
    main = directory / "evaluate.bend"
    main.write_text('import Base\nimport ./checker.bend as Checker\n'
                    'import ./model.bend as Model\n\ndef main() -> List<&2, Bool>:\n  [' +
                    ",\n   ".join(calls) + "]\n")
    output = run([*command, str(main)], directory, environment, log).strip()
    if not re.fullmatch(r"\[(?:True\{\}|False\{\})(?:, (?:True\{\}|False\{\}))*\]", output):
        raise RuntimeError("Unexpected Bend result representation")
    return [value == "True{}" for value in output[1:-1].split(", ")]


def mutate(source):
    """Replace only checker code, retaining the independent meaning and laws."""
    marker = "def check("
    if source.count(marker) != 1:
        raise RuntimeError("Missing unique multiplicity checker mutation site")
    before = source[:source.index(marker)]
    return before + '''def total(xs: List<&2, Nat>) -> Nat:
  match xs:
    case Nil{}:
      0n
    case Con{n, rest}:
      Nat.add(n, total(rest))

def global(total: Nat, parents: Nat, mode: Model.Mode) -> Bool:
  match mode:
    case Model.Optional{}:
      Nat.is_le(total, parents)
    case Model.Mandatory{}:
      Nat.is_eq(total, parents)

def check(+xs: List<&2, Nat>, mode: Model.Mode) -> Bool:
  global(total(xs), List.length(&2, Nat, xs), mode)
'''


# [itest->req~clafer-finite-checker~1]
# [itest->req~clafer-checker-witnesses~1]
def check(out, cache, jobs=None):
    workers = resolve_jobs(jobs)
    out = Path(out).resolve()
    if out.is_relative_to(ROOT):
        raise ValueError("Keep Bend evidence outside the repository")
    out.mkdir(parents=True, exist_ok=False)
    command, environment = prepare(cache)
    original = out / "original"
    original.mkdir()
    for source in HERE.rglob("*.bend"):
        destination = original / source.relative_to(HERE)
        destination.parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(source, destination)
    check_kernel(command, environment, out, cache)
    verdict(command, original / "PROOF.bend", environment, out / "proof.log")
    verdict(command, original / "examples.bend", environment, out / "examples.log")
    # Retain the elaboration consumed by BendTT for inspection as well as its verdict.
    run([*command, str(original / "PROOF.bend"), "-o", str(out / "proof.bendtt")],
        original, environment, out / "elaboration.log")
    elaborated = (out / "proof.bendtt").read_text()
    for law in ("sound", "complete"):
        if not re.search(r"^LAWS_3a_" + law + r" :", elaborated, re.MULTILINE):
            raise RuntimeError(f"Required law absent from kernel input: {law}")
    cases = candidates()
    fixtures = out / "candidates.json"
    fixtures.write_text(json.dumps(cases) + "\n")
    bend = evaluate(command, original, environment, cases, out / "bend.log")
    lean = json.loads(run(["lake", "env", "lean", "--run", "tests/bend_comparison.lean", str(fixtures)],
                          ROOT, environment, out / "lean.log"))
    expected = [all(n <= 1 if case["optional"] else n == 1 for n in case["counts"])
                for case in cases]
    if bend != lean or bend != expected:
        raise RuntimeError("Bend, Lean and independently specified fixture outcomes disagree")
    mutant = out / "mutant"
    shutil.copytree(original, mutant)
    (mutant / "checker.bend").write_text(mutate((original / "checker.bend").read_text()))
    for name in ("model.bend", "LAWS.bend", "PROOF.bend"):
        if digest(mutant / name) != digest(original / name):
            raise RuntimeError(f"Mutation changed {name}")
    verdict(command, mutant / "checker.bend", environment, out / "mutant-checker.log")
    bad = evaluate(command, mutant, environment, cases, out / "mutant-results.log")
    witness = cases.index({"optional": False, "counts": [2, 0]})
    balanced = cases.index({"optional": False, "counts": [1, 1]})
    if not (bad[witness] and bad[balanced] and not bend[witness] and bend[balanced]):
        raise RuntimeError("Global-count mutation did not exhibit the intended defect")
    failure = run([*command, str(mutant / "PROOF.bend"), "--verdict"], mutant, environment,
                  out / "mutation-proof.log", success=False)
    if not all(token in failure for token in ("SOME PROOFS FAIL", "expected", "observed", "Location: Laws.sound")):
        raise RuntimeError("Mutation failed outside the intended soundness obligation")
    verdict(command, original / "PROOF.bend", environment, out / "restored-proof.log")
    (out / "result.json").write_text(json.dumps({
        "toolchain": json.loads((HERE / "toolchain.json").read_text()),
        "sources": {p.name: digest(p) for p in HERE.glob("*.bend")},
        "cases": len(cases), "agreement": True, "global_mutation_rejected": True,
        "cross_language_equivalence_proved": False}, indent=2) + "\n")
    print("Bend kernel proofs, Lean comparison and global-count mutation passed.", flush=True)
    started = time.monotonic()
    print(f"[bend] Running {len(SLICES)} slice checks across {min(workers, len(SLICES))} workers.", flush=True)
    timings = run_slices(SLICES, command, environment, out, jobs=workers)
    slowest = ", ".join(f"{name}={secs:.1f}s" for name, secs in sorted(timings, key=lambda x: -x[1])[:5])
    print(f"[bend] All {len(SLICES)} slice checks passed in {time.monotonic() - started:.1f}s (slowest: {slowest}).", flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--out", type=Path, default=os.environ.get("CLAFER_BEND_EVIDENCE"))
    parser.add_argument("--cache", type=Path, default=Path(os.environ.get(
        "CLAFER_BEND_CACHE", str(Path.home() / ".cache/clafer-bend"))))
    parser.add_argument("--jobs", type=int, default=None)
    args = parser.parse_args()
    output = args.out or Path(tempfile.mkdtemp(prefix="clafer-bend-evidence-")) / "run"
    check(output, args.cache, jobs=args.jobs)
