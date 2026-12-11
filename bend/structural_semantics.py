"""Check structural effective core, relational satisfaction, abstract multiplicity, local MCS bridge, SpanModel normalization, and an unrelated-class overlap mutation."""

import json
import re
import shutil
import stat

from parallel import run_tasks
from runtime import ROOT, digest
from support import check_only, run, verdict, verdict_bundle
from semantic_equality import observations


LAWS = (
    'ancestor_to_bounded',
    'bounded_to_ancestor',
    'wf_to_family_wf',
    'erase_shape_preserved',
    'erase_well_formed',
    'declaration_disjoint_to',
    'declaration_disjoint_of',
    'abstract_cover_to',
    'abstract_cover_of',
    'abstract_disjoint_to',
    'abstract_disjoint_of',
    'unused_abstract_empty',
    'structural_reaches',
    'structural_rename_forward',
    'structural_rename_backward',
    'unrestricted_holds',
    'abstract_multiplicity_omitted',
    'global_fin_to',
    'global_fin_of',
    'per_parent_fin_at_to',
    'per_parent_fin_at_of',
    'subview_upper',
    'inherited_union_to',
    'inherited_union_of',
    'per_parent_of_multiplicities',
    'head_set_valued',
    'deref_set_valued',
    'parent_inverse',
    'target_commutes',
    'parent_one_to',
    'parent_one_of',
    'deref_one_to',
    'deref_one_of',
    'head_multiplicity_to',
    'head_multiplicity_of',
    'key_local_to_keys',
    'key_local_of_keys',
    'structural_split_to',
    'structural_split_of',
    'local_model',
    'local_model_backward',
    'structural_model_to',
    'structural_model_of',
    'compiled_bank_to',
    'compiled_bank_of',
    'erasure_correspondence_to',
    'erasure_correspondence_of',
    'equal_erasure_satisfaction_to',
    'equal_erasure_satisfaction_of',
    'normalize_typed',
    'normalize_local_conditions',
    'normalize_satisfies',
    'fixture_satisfies_true',
    'fixture_satisfies_ast_true',
    'fixture_equal_erasure_alt_satisfies',
    'fixture_overlap_compiled_model_accepted',
    'fixture_overlap_satisfies_rejected',
    'fixture_overlap_satisfies_ast_rejected',
    'fixture_abstract_mult_omitted',
    'fixture_abstract_mult_exact',
    'fixture_abstract_mult_tight_rejected',
    'fixture_all_objects_reachable',
    'fixture_renamed_satisfies',
    'fixture_normalized_satisfies',
    'candidate_selected_exact',
    'candidate_selected_compiled_model',
    'observations',
)

EXPECTED = [1, 1, 1, 1, 0, 0, 0, 1, 1, 0, 1, 1, 1, 1, 1, 1, 1]
MUTATED = [1, 1, 1, 1, 0, 0, 0, 1, 1, 0, 1, 1, 1, 1, 1, 1, 0]
MUTATION_FILE = 'Clafer/structural_semantics/Candidate.bend'


def source_snapshot(directory):
    """Pin every copied source file and mode, including immutable proof files."""
    return {path.relative_to(directory).as_posix():
            (digest(path), stat.S_IMODE(path.stat().st_mode))
            for path in directory.rglob('*') if path.is_file()}


def assert_single_mutation(before, after):
    if set(before) != set(after):
        raise RuntimeError('Structural semantics mutation changed the source file inventory')
    changed = {name for name in before if before[name] != after[name]}
    if changed != {MUTATION_FILE} or before[MUTATION_FILE][1] != after[MUTATION_FILE][1]:
        raise RuntimeError(f'Structural semantics mutation changed files outside its exact site: {sorted(changed)}')


# [itest->req~clafer-effective-core~1]
def check_structural_semantics(command, environment, out):
    evidence = out / 'structural-semantics'
    evidence.mkdir()
    original = out / 'original'
    directory = original / 'Clafer/structural_semantics'
    proof = directory / 'PROOF.bend'
    declared = re.findall(r'^law ([A-Za-z_][A-Za-z_0-9]*):',
                          (directory / 'LAWS.bend').read_text(), re.MULTILINE)
    if len(declared) != len(LAWS) or set(declared) != set(LAWS):
        raise RuntimeError('Structural semantics laws differ from the checked inventory')
    baseline = source_snapshot(original)
    mutant = evidence / 'mutant'
    shutil.copytree(original, mutant)
    candidate = mutant / MUTATION_FILE
    source = candidate.read_text()
    before = 'def preserve_disjointness() -> Bool:\n  True{}'
    after = 'def preserve_disjointness() -> Bool:\n  False{}'
    if source.count(before) != 1:
        raise RuntimeError('Missing unique structural semantics mutation site')
    candidate.write_text(source.replace(before, after))
    assert_single_mutation(baseline, source_snapshot(mutant))

    def check_direct():
        book = evidence / 'proof.bendtt'
        run([*command, str(proof), '-o', str(book)], directory, environment, evidence / 'elaboration.log')
        exported = book.read_text()
        for name in LAWS:
            if not re.search(r'^LAWS_3a_' + name.replace('_', '__') + r' :', exported, re.MULTILINE):
                raise RuntimeError(f'Structural semantics law absent from kernel input: {name}')
        if not re.search(r'^Comparison_3a_main :', exported, re.MULTILINE):
            raise RuntimeError('Comparison main absent from kernel input')
        direct = run([environment['BENDTT'], str(book)], evidence, environment, evidence / 'direct.log')
        if direct.strip() != 'ALL PROOFS CHECK':
            raise RuntimeError('Missing direct structural semantics kernel verdict')

    mutant_files = ('Source.bend', 'Candidate.bend', 'Fixture.bend', 'Comparison.bend')
    results = run_tasks([
        lambda: verdict(command, proof, environment, evidence / 'proof.log'),
        lambda: check_only(command, directory / 'Comparison.bend', environment, evidence / 'comparison-proof.log'),
        check_direct,
        lambda: observations(command, environment, directory, evidence / 'bend.log', 'Comparison.bend'),
        lambda: json.loads(run(['lake', 'env', 'lean', '--run', 'tests/bend_structural_semantics_comparison.lean'],
                               ROOT, environment, evidence / 'lean.log')),
        lambda: observations(command, environment, candidate.parent,
                             evidence / 'mutant-observations.log', 'Comparison.bend'),
        lambda: run([*command, str(candidate.parent / 'PROOF.bend'), '--verdict'],
                    candidate.parent, environment, evidence / 'mutation-proof.log', success=False),
        lambda: verdict_bundle(
            command, [candidate.parent / name for name in mutant_files],
            environment, evidence, evidence / 'mutant-bundle.log'),
    ])
    bend, lean, observed, failure = results[3], results[4], results[5], results[6]
    if bend != lean or bend != EXPECTED:
        raise RuntimeError('Bend, Lean and specified structural semantics observations disagree')
    if observed != MUTATED or observed[:-1] != bend[:-1]:
        raise RuntimeError('Mutation did not activate unrelated-class overlap while preserving the remaining observations')
    if (not all(token in failure for token in ('SOME PROOFS FAIL', 'expected', 'observed'))
            or not re.search(r'Location: Laws\.candidate_selected_exact\b', failure)):
        raise RuntimeError('Structural semantics mutation failed outside the selected disjoint configuration law')
    assert_single_mutation(baseline, source_snapshot(mutant))
    if source_snapshot(original) != baseline:
        raise RuntimeError('Structural semantics mutation altered the original source tree')
    verdict(command, proof, environment, evidence / 'restored-proof.log')
    (evidence / 'result.json').write_text(json.dumps({
        'sources': {p.relative_to(original).as_posix(): digest(p)
                    for p in original.rglob('*.bend')},
        'structural_semantics_laws_kernel_checked': True,
        'observations_agree': True,
        'original_observations': bend,
        'mutant_observations': observed,
        'unrelated_class_overlap_mutation_rejected': True,
        'mutant_compiled_local_model_accepted': True,
        'whole_source_mutation_guard': True,
        'mathematical_correspondence': 'Clafer.BendStructuralSemantics',
        'cross_language_equivalence_proved': False,
    }, indent=2) + '\n')
    print('Bend structural semantics, Lean comparison and unrelated-class overlap mutation passed.', flush=True)
