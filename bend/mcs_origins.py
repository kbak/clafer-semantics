"""Check canonical MCS origin annotations, derived naming, and a user-promotion mutation."""

import json
import re
import shutil
import stat

from parallel import run_tasks
from runtime import ROOT, digest
from support import check_only, run, verdict, verdict_bundle
from semantic_equality import observations


LAWS = (
    'registry_origin_roundtrip',
    'registry_annotation_roundtrip',
    'registry_injective',
    'registry_live',
    'headinverse_right',
    'headinverse_live',
    'headinverse_independent',
    'headinverse_left',
    'annotations_canonical',
    'annotations_observe',
    'annotations_head',
    'annotations_independent',
    'annotations_origins_live',
    'rules_names',
    'rules_unique',
    'clauses_predefined',
    'clauses_user',
    'clauses_unique',
    'inclusion_named',
    'naming_derive',
    'construct_owners',
    'construct_annotations',
    'construct_owner_at',
    'construct_annotations_head',
    'construct_naming_of_valid',
    'construct_of_valid',
    'construct_annotations_independent',
    'candidate_annotations',
    'candidate_live_at',
    'spellingfixture_ignores_name',
    'richfixture_valid',
    'richfixture_owner_at',
    'richfixture_live',
    'richfixture_head_action',
    'richfixture_naming',
    'richfixture_root_annotation',
    'richfixture_primitive_annotation',
    'threeownerfixture_naming',
    'threeownerfixture_annotation_exact',
    'threeownerfixture_compatible',
    'threeownerfixture_defaults',
    'threeownerfixture_diagram',
    'fixture_original_exact',
    'fixture_changed_user',
    'fixture_canonical_user',
    'fixture_changed_origin_rejected',
    'fixture_changed_naming_rejected',
    'observations',
)

EXPECTED = [1, 1, 1, 2, 3, 4, 0, 0, 0, 0, 0, 0]
MUTATED = [1, 1, 1, 2, 3, 4, 0, 0, 0, 0, 0, 1]
MUTATION_FILE = 'Clafer/mcs_origins/Candidate.bend'


def source_snapshot(directory):
    """Pin every copied source file and mode, including immutable proof files."""
    return {path.relative_to(directory).as_posix():
            (digest(path), stat.S_IMODE(path.stat().st_mode))
            for path in directory.rglob('*') if path.is_file()}


def assert_single_mutation(before, after):
    if set(before) != set(after):
        raise RuntimeError('MCS origin annotation mutation changed the source file inventory')
    changed = {name for name in before if before[name] != after[name]}
    if changed != {MUTATION_FILE} or before[MUTATION_FILE][1] != after[MUTATION_FILE][1]:
        raise RuntimeError(f'MCS origin annotation mutation changed files outside its exact site: {sorted(changed)}')


# [itest->req~clafer-gluing-examples~1]
def check_mcs_origins(command, environment, out):
    evidence = out / 'mcs-origins'
    evidence.mkdir()
    original = out / 'original'
    directory = original / 'Clafer/mcs_origins'
    proof = directory / 'PROOF.bend'
    declared = re.findall(r'^law ([A-Za-z_][A-Za-z_0-9]*):',
                          (directory / 'LAWS.bend').read_text(), re.MULTILINE)
    if len(declared) != len(LAWS) or set(declared) != set(LAWS):
        raise RuntimeError('MCS origin annotation laws differ from the checked inventory')
    baseline = source_snapshot(original)
    mutant = evidence / 'mutant'
    shutil.copytree(original, mutant)
    candidate = mutant / MUTATION_FILE
    source = candidate.read_text()
    before = 'def preserve_users() -> Bool:\n  True{}'
    after = 'def preserve_users() -> Bool:\n  False{}'
    if source.count(before) != 1:
        raise RuntimeError('Missing unique MCS origin annotation mutation site')
    candidate.write_text(source.replace(before, after))
    assert_single_mutation(baseline, source_snapshot(mutant))

    def check_direct():
        book = evidence / 'proof.bendtt'
        run([*command, str(proof), '-o', str(book)], directory, environment, evidence / 'elaboration.log')
        exported = book.read_text()
        for name in LAWS:
            if not re.search(r'^LAWS_3a_' + name.replace('_', '__') + r' :', exported, re.MULTILINE):
                raise RuntimeError(f'MCS origin annotation law absent from kernel input: {name}')
        if not re.search(r'^Comparison_3a_main :', exported, re.MULTILINE):
            raise RuntimeError('Comparison main absent from kernel input')
        direct = run([environment['BENDTT'], str(book)], evidence, environment, evidence / 'direct.log')
        if direct.strip() != 'ALL PROOFS CHECK':
            raise RuntimeError('Missing direct MCS origin annotation kernel verdict')

    mutant_files = ('Candidate.bend', 'SpellingFixture.bend', 'RichFixture.bend', 'ThreeOwnerFixture.bend', 'Fixture.bend', 'Comparison.bend')
    results = run_tasks([
        lambda: verdict(command, proof, environment, evidence / 'proof.log'),
        lambda: check_only(command, directory / 'Comparison.bend', environment, evidence / 'comparison-proof.log'),
        check_direct,
        lambda: observations(command, environment, directory, evidence / 'bend.log', 'Comparison.bend'),
        lambda: json.loads(run(['lake', 'env', 'lean', '--run', 'tests/bend_mcs_origins_comparison.lean'],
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
        raise RuntimeError('Bend, Lean and specified MCS origin annotation observations disagree')
    if observed != MUTATED or observed[:-1] != bend[:-1]:
        raise RuntimeError('Mutation did not promote the user annotation while preserving the remaining observations')
    if (not all(token in failure for token in ('SOME PROOFS FAIL', 'expected', 'observed'))
            or not re.search(r'Location: Laws\.candidate_annotations\b', failure)):
        raise RuntimeError('MCS origin annotation mutation failed outside the canonical annotation identity law')
    assert_single_mutation(baseline, source_snapshot(mutant))
    if source_snapshot(original) != baseline:
        raise RuntimeError('MCS origin annotation mutation altered the original source tree')
    verdict(command, proof, environment, evidence / 'restored-proof.log')
    (evidence / 'result.json').write_text(json.dumps({
        'sources': {p.relative_to(original).as_posix(): digest(p)
                    for p in original.rglob('*.bend')},
        'mcs_origins_laws_kernel_checked': True,
        'observations_agree': True,
        'original_observations': bend,
        'mutant_observations': observed,
        'user_promotion_mutation_rejected': True,
        'mutant_realization_admitted': True,
        'whole_source_mutation_guard': True,
        'mathematical_correspondence': 'Clafer.BendMCSOrigins',
        'cross_language_equivalence_proved': False,
    }, indent=2) + '\n')
    print('Bend MCS origin annotations, Lean comparison and user-promotion mutation passed.', flush=True)
