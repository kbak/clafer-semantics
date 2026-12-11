"""Check local shape roles, full realizations and a typed target-mode mutation."""

import json
import re
import shutil
import stat

from parallel import run_tasks
from runtime import ROOT, digest
from support import check_only, run, verdict, verdict_bundle
from semantic_equality import observations


LAWS = (
    'roles_graph_valid',
    'roles_source_incidence',
    'roles_target_incidence',
    'roles_bag_target',
    'roles_set_ordinary',
    'roles_bag_dereference',
    'indexing_class_roundtrip',
    'indexing_class_position',
    'indexing_map_roundtrip',
    'indexing_map_position',
    'presence_class_present',
    'presence_map_present',
    'presence_no_basic_target',
    'presence_no_parent_source',
    'presence_no_parent_maps',
    'presence_root_only_head',
    'presence_root_no_maps',
    'presence_no_head_from_head',
    'recipe_head',
    'recipe_name_exact',
    'recipe_bounds_exact',
    'recipe_parentless_no_source',
    'recipe_class_roundtrip',
    'recipe_map_roundtrip',
    'realization_graph_valid',
    'realization_modes',
    'realization_mode_at',
    'shared_head',
    'shared_sub_role',
    'shared_super_role',
    'shared_roundtrip',
    'shared_position',
    'shared_no_source',
    'shared_head_sub',
    'shared_head_super',
    'inclusions_no_super_realized',
    'inclusions_with_super',
    'inclusions_declared',
    'inclusions_declared_raw',
    'inclusions_declared_supported',
    'candidate_realization',
    'targetfixture_diagram',
    'targetfixture_mode_observed',
    'targetfixture_isolated_source',
    'targetfixture_isolated_target',
    'fixture_local_name',
    'fixture_local_bounds',
    'fixture_abstract_head',
    'fixture_root_only_head',
    'fixture_root_no_maps',
    'fixture_reference_root_only_deref',
    'fixture_head_source',
    'fixture_head_target',
    'fixture_shared_head',
    'fixture_shared_no_source',
    'realizationfixture_graph_valid',
    'realizationfixture_modes',
    'realizationfixture_valid',
    'realizationfixture_realization',
    'realizationfixture_wrong_mode_rejected',
    'realizationfixture_inclusions',
    'realizationfixture_included',
    'realizationfixture_no_super',
    'realizationfixture_has_super',
    'observations',
)
EXPECTED = [2, 2, 3, 4, 3, 4, 1, 0, 2, 1, 2, 1, 2, 1, 2]
MUTATED = [2, 2, 3, 4, 3, 4, 1, 0, 2, 1, 2, 1, 2, 1, 0]
MUTATION_FILE = 'Clafer/shape/Candidate.bend'



def source_snapshot(directory):
    """Pin every copied source file and mode, including immutable proof files."""
    return {path.relative_to(directory).as_posix():
            (digest(path), stat.S_IMODE(path.stat().st_mode))
            for path in directory.rglob('*') if path.is_file()}


def assert_single_mutation(before, after):
    if set(before) != set(after):
        raise RuntimeError('Shape realization mode mutation changed the source file inventory')
    changed = {name for name in before if before[name] != after[name]}
    if changed != {MUTATION_FILE} or before[MUTATION_FILE][1] != after[MUTATION_FILE][1]:
        raise RuntimeError(f'Shape realization mode mutation changed files outside its exact site: {sorted(changed)}')


# [itest->req~clafer-individual-shapes~1]
# [itest->req~clafer-finite-traversal~1]
def check_shape_roles(command, environment, out):
    evidence = out / 'shape-roles'
    evidence.mkdir()
    original = out / 'original'
    directory = original / 'Clafer/shape'
    proof = directory / 'PROOF.bend'
    declared = re.findall(r'^law ([A-Za-z_][A-Za-z_0-9]*):',
                          (directory / 'LAWS.bend').read_text(), re.MULTILINE)
    if len(declared) != len(LAWS) or set(declared) != set(LAWS):
        raise RuntimeError('Shape realization laws differ from the checked inventory')
    baseline = source_snapshot(original)
    mutant = evidence / 'mutant'
    shutil.copytree(original, mutant)
    candidate = mutant / MUTATION_FILE
    source = candidate.read_text()
    before = 'def bag_mode() -> Bool:\n  True{}'
    after = 'def bag_mode() -> Bool:\n  False{}'
    if source.count(before) != 1:
        raise RuntimeError('Missing unique target-mode mutation site')
    candidate.write_text(source.replace(before, after))
    assert_single_mutation(baseline, source_snapshot(mutant))

    def check_direct():
        book = evidence / 'proof.bendtt'
        run([*command, str(proof), '-o', str(book)], directory, environment, evidence / 'elaboration.log')
        exported = book.read_text()
        for name in LAWS:
            if not re.search(r'^LAWS_3a_' + name.replace('_', '__') + r' :', exported, re.MULTILINE):
                raise RuntimeError(f'Shape realization law absent from kernel input: {name}')
        if not re.search(r'^Comparison_3a_main :', exported, re.MULTILINE):
            raise RuntimeError('Comparison main absent from kernel input')
        direct = run([environment['BENDTT'], str(book)], evidence, environment, evidence / 'direct.log')
        if direct.strip() != 'ALL PROOFS CHECK':
            raise RuntimeError('Missing direct shape role kernel verdict')

    mutant_files = ('Candidate.bend', 'TargetFixture.bend', 'Fixture.bend', 'RealizationFixture.bend', 'Comparison.bend')
    results = run_tasks([
        lambda: verdict(command, proof, environment, evidence / 'proof.log'),
        lambda: check_only(command, directory / 'Comparison.bend', environment, evidence / 'comparison-proof.log'),
        check_direct,
        lambda: observations(command, environment, directory, evidence / 'bend.log', 'Comparison.bend'),
        lambda: json.loads(run(['lake', 'env', 'lean', '--run', 'tests/bend_shape_roles_comparison.lean'],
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
        raise RuntimeError('Bend, Lean and specified shape role observations disagree')
    if observed != MUTATED or observed[:-1] != bend[:-1]:
        raise RuntimeError('Mutation did not change the actual target mode while preserving role inventories, graph binding and derived declarations')
    if (not all(token in failure for token in ('SOME PROOFS FAIL', 'expected', 'observed'))
            or not re.search(r'Location: Laws\.candidate_realization\b', failure)):
        raise RuntimeError('Shape realization mode mutation failed outside the fixed full realization law')
    assert_single_mutation(baseline, source_snapshot(mutant))
    if source_snapshot(original) != baseline:
        raise RuntimeError('Shape realization mode mutation altered the original source tree')
    verdict(command, proof, environment, evidence / 'restored-proof.log')
    (evidence / 'result.json').write_text(json.dumps({
        'sources': {p.relative_to(original).as_posix(): digest(p)
                    for p in original.rglob('*.bend')},
        'shape_roles_laws_kernel_checked': True,
        'observations_agree': True,
        'original_observations': bend,
        'mutant_observations': observed,
        'target_mode_mutation_rejected': True,
        'mutant_graph_counts_and_target_cd_validity_retained': True,
        'whole_source_mutation_guard': True,
        'mathematical_correspondence': 'Clafer.BendShapeRoles',
        'cross_language_equivalence_proved': False,
    }, indent=2) + '\n')
    print('Bend local shape roles, Lean comparison and target-mode mutation passed.', flush=True)
