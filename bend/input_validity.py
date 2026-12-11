"""Check full resolved input validity and a typed duplicate-ID mutation."""

import json
import re
import shutil
import stat

from parallel import run_tasks
from runtime import ROOT, digest
from support import check_only, run, verdict, verdict_bundle
from semantic_equality import observations


LAWS = (
    'occurrence_known_member',
    'occurrence_known_occurrence',
    'facts_matches_sound',
    'facts_matches_complete',
    'facts_parent_cell',
    'facts_super_cell',
    'facts_parent_lower',
    'facts_super_lower',
    'project_unique_ids',
    'project_root_exists',
    'project_root_origin',
    'project_root_shape',
    'project_parent_exists',
    'project_parentless_abstract',
    'project_nested_abstract',
    'project_primitive_shape',
    'project_unique_domains',
    'project_targets_resolved',
    'project_supers_resolved',
    'project_inheritance_kind',
    'project_inheritance_parent',
    'project_valid_bounds',
    'project_defaults',
    'project_constraints_resolved',
    'consequences_parent_lower',
    'consequences_no_self_parent',
    'consequences_no_self_super',
    'consequences_rank_witness',
    'measures_depth_at',
    'measures_rank_at',
    'measure_accessible',
    'access_parent_accessible',
    'access_super_accessible',
    'access_parent_wellFounded',
    'access_super_wellFounded',
    'access_parent_next',
    'access_super_next',
    'induction_parent_bounded',
    'induction_parent',
    'induction_super_bounded',
    'induction_super',
    'induction_super_from_valid',
    'candidate_wellformed',
    'positive_sample_valid',
    'positions_unique',
    'positions_recover_index',
    'positions_select',
    'fixture_occurrence_count',
    'fixture_repeated_names',
    'fixture_distinct_ids',
    'fixture_reference_cycle',
    'negative_duplicate',
    'negative_orphan',
    'negative_bad_parents',
    'negative_bad_kind',
    'negative_self_super',
    'negative_cyclic_super',
    'negative_bad_primitive',
    'negative_bad_scope',
    'negative_bad_domain',
    'negative_candidate_duplicate',
    'inductionfixture_parent_actual_path',
    'inductionfixture_super_actual_path',
    'observations',
)
EXPECTED = [1, 9, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2]
MUTATED = [1, 9, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3]
MUTATION_FILE = 'Clafer/validity/Candidate.bend'



def source_snapshot(directory):
    """Pin every copied source file and mode, including immutable proof files."""
    return {path.relative_to(directory).as_posix():
            (digest(path), stat.S_IMODE(path.stat().st_mode))
            for path in directory.rglob('*') if path.is_file()}


def assert_single_mutation(before, after):
    if set(before) != set(after):
        raise RuntimeError('Input validity identity mutation changed the source file inventory')
    changed = {name for name in before if before[name] != after[name]}
    if changed != {MUTATION_FILE} or before[MUTATION_FILE][1] != after[MUTATION_FILE][1]:
        raise RuntimeError(f'Input validity identity mutation changed files outside its exact site: {sorted(changed)}')


# [itest->req~clafer-input-wellformedness~1]
# [itest->req~clafer-finite-traversal~1]
# [itest->req~clafer-resolved-syntax~1]
# [itest->req~clafer-constraint-boundary~1]
def check_input_validity(command, environment, out):
    evidence = out / 'input-validity'
    evidence.mkdir()
    original = out / 'original'
    directory = original / 'Clafer/validity'
    proof = directory / 'PROOF.bend'
    declared = re.findall(r'^law ([A-Za-z_][A-Za-z_0-9]*):',
                          (directory / 'LAWS.bend').read_text(), re.MULTILINE)
    if len(declared) != len(LAWS) or set(declared) != set(LAWS):
        raise RuntimeError('Input validity laws differ from the checked inventory')
    baseline = source_snapshot(original)
    mutant = evidence / 'mutant'
    shutil.copytree(original, mutant)
    candidate = mutant / MUTATION_FILE
    source = candidate.read_text()
    before = 'def basic_id() -> Nat:\n  2n'
    after = 'def basic_id() -> Nat:\n  3n'
    if source.count(before) != 1:
        raise RuntimeError('Missing unique resolved identity mutation site')
    candidate.write_text(source.replace(before, after))
    assert_single_mutation(baseline, source_snapshot(mutant))

    def check_direct():
        book = evidence / 'proof.bendtt'
        run([*command, str(proof), '-o', str(book)], directory, environment, evidence / 'elaboration.log')
        exported = book.read_text()
        for name in LAWS:
            if not re.search(r'^LAWS_3a_' + name.replace('_', '__') + r' :', exported, re.MULTILINE):
                raise RuntimeError(f'Input validity law absent from kernel input: {name}')
        if not re.search(r'^Comparison_3a_main :', exported, re.MULTILINE):
            raise RuntimeError('Comparison main absent from kernel input')
        direct = run([environment['BENDTT'], str(book)], evidence, environment, evidence / 'direct.log')
        if direct.strip() != 'ALL PROOFS CHECK':
            raise RuntimeError('Missing direct input validity kernel verdict')

    mutant_files = ('Candidate.bend', 'SourceFixture.bend', 'Positive.bend', 'Negative.bend', 'Fixture.bend', 'InductionFixture.bend', 'Comparison.bend')
    results = run_tasks([
        lambda: verdict(command, proof, environment, evidence / 'proof.log'),
        lambda: check_only(command, directory / 'Comparison.bend', environment, evidence / 'comparison-proof.log'),
        check_direct,
        lambda: observations(command, environment, directory, evidence / 'bend.log', 'Comparison.bend'),
        lambda: json.loads(run(['lake', 'env', 'lean', '--run', 'tests/bend_input_validity_comparison.lean'],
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
        raise RuntimeError('Bend, Lean and specified input validity observations disagree')
    if observed != MUTATED or observed[:-1] != bend[:-1]:
        raise RuntimeError('Mutation did not change the actual resolved ID while preserving the forest count and other observations')
    if (not all(token in failure for token in ('SOME PROOFS FAIL', 'expected', 'observed'))
            or not re.search(r'Location: Laws\.candidate_wellformed\b', failure)):
        raise RuntimeError('Input validity identity mutation failed outside the fixed complete well-formedness law')
    assert_single_mutation(baseline, source_snapshot(mutant))
    if source_snapshot(original) != baseline:
        raise RuntimeError('Input validity identity mutation altered the original source tree')
    verdict(command, proof, environment, evidence / 'restored-proof.log')
    (evidence / 'result.json').write_text(json.dumps({
        'sources': {p.relative_to(original).as_posix(): digest(p)
                    for p in original.rglob('*.bend')},
        'input_validity_laws_kernel_checked': True,
        'observations_agree': True,
        'original_observations': bend,
        'mutant_observations': observed,
        'duplicate_identity_mutation_rejected': True,
        'mutant_raw_syntax_and_shape_retained': True,
        'whole_source_mutation_guard': True,
        'mathematical_correspondence': 'Clafer.BendInputValidity',
        'cross_language_equivalence_proved': False,
    }, indent=2) + '\n')
    print('Bend full resolved input validity, Lean comparison and identity mutation passed.', flush=True)
