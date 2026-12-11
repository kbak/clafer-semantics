"""Check unbounded MCS families, complete role graphs and actual cojoining."""

import json
import re
import shutil
import stat

from parallel import run_tasks
from runtime import ROOT, digest
from support import check_only, run, verdict, verdict_bundle
from semantic_equality import observations


LAWS = (
    'reference_target_iff',
    'family_group_observation',
    'rank_no_self',
    'wellformed_no_self_parent',
    'wellformed_no_self_super',
    'shared_sub_role',
    'shared_super_role',
    'occurrence_owner_unique',
    'roles_local_graph_valid',
    'roles_binding_at',
    'roles_binding_valid',
    'roles_arrow_identity',
    'live_endpoints',
    'canonical_parent',
    'canonical_target',
    'canonical_cojoining',
    'canonical_live',
    'canonical_endpoints',
    'inclusions_no_super',
    'inclusions_head',
    'inclusions_head_role',
    'inclusions_head_owner',
    'inclusions_inclusion_mode',
    'inclusions_ordinary_disjoint',
    'inclusions_selected_super',
    'inclusions_incidence',
    'guards_missing_sub_source',
    'guards_missing_super_source',
    'guards_missing_sub_target',
    'guards_missing_super_target',
    'consequences_root_no_maps',
    'consequences_root_has_head',
    'consequences_primitive_no_target',
    'consequences_primitive_cojoins_root',
    'candidate_cojoining',
    'sourcefixture_live',
    'sourcefixture_cycle',
    'sourcefixture_group_retained',
    'positivefixture_valid',
    'rolefixture_live',
    'rolefixture_endpoints',
    'rolefixture_local_valid',
    'movedfixture_endpoints',
    'movedfixture_rejected',
    'guardfixture_head_only',
    'guardfixture_super_head_only',
    'guardfixture_cojoining',
    'guardfixture_endpoints',
    'fixture_cojoining',
    'fixture_endpoints',
    'fixture_head_exact',
    'fixture_head_incidence',
    'fixture_source_incidence',
    'fixture_target_incidence',
    'fixture_no_super',
    'fixture_root_no_maps',
    'fixture_inclusion_mode',
    'fixture_ordinary_owner',
    'fixture_inclusion_owner',
    'fixture_parallel_endpoints',
    'fixture_parallel_distinct',
    'observations',
)

EXPECTED = [1, 1, 25, 2, 1, 0, 0, 1, 2, 2, 1, 0]
MUTATED = [1, 1, 25, 2, 1, 0, 0, 1, 2, 2, 1, 1]
MUTATION_FILE = 'Clafer/mcs_family/Candidate.bend'



def source_snapshot(directory):
    """Pin every copied source file and mode, including immutable proof files."""
    return {path.relative_to(directory).as_posix():
            (digest(path), stat.S_IMODE(path.stat().st_mode))
            for path in directory.rglob('*') if path.is_file()}


def assert_single_mutation(before, after):
    if set(before) != set(after):
        raise RuntimeError('MCS parent cojoining mutation changed the source file inventory')
    changed = {name for name in before if before[name] != after[name]}
    if changed != {MUTATION_FILE} or before[MUTATION_FILE][1] != after[MUTATION_FILE][1]:
        raise RuntimeError(f'MCS parent cojoining mutation changed files outside its exact site: {sorted(changed)}')


# [itest->req~clafer-mcs-disciplines~1]
def check_mcs_families(command, environment, out):
    evidence = out / 'mcs-families'
    evidence.mkdir()
    original = out / 'original'
    directory = original / 'Clafer/mcs_family'
    proof = directory / 'PROOF.bend'
    declared = re.findall(r'^law ([A-Za-z_][A-Za-z_0-9]*):',
                          (directory / 'LAWS.bend').read_text(), re.MULTILINE)
    if len(declared) != len(LAWS) or set(declared) != set(LAWS):
        raise RuntimeError('MCS family laws differ from the checked inventory')
    baseline = source_snapshot(original)
    mutant = evidence / 'mutant'
    shutil.copytree(original, mutant)
    candidate = mutant / MUTATION_FILE
    source = candidate.read_text()
    before = 'def parent_resolved() -> Bool:\n  True{}'
    after = 'def parent_resolved() -> Bool:\n  False{}'
    if source.count(before) != 1:
        raise RuntimeError('Missing unique parent-role mutation site')
    candidate.write_text(source.replace(before, after))
    assert_single_mutation(baseline, source_snapshot(mutant))

    def check_direct():
        book = evidence / 'proof.bendtt'
        run([*command, str(proof), '-o', str(book)], directory, environment, evidence / 'elaboration.log')
        exported = book.read_text()
        for name in LAWS:
            if not re.search(r'^LAWS_3a_' + name.replace('_', '__') + r' :', exported, re.MULTILINE):
                raise RuntimeError(f'MCS family law absent from kernel input: {name}')
        if not re.search(r'^Comparison_3a_main :', exported, re.MULTILINE):
            raise RuntimeError('Comparison main absent from kernel input')
        direct = run([environment['BENDTT'], str(book)], evidence, environment, evidence / 'direct.log')
        if direct.strip() != 'ALL PROOFS CHECK':
            raise RuntimeError('Missing direct MCS family kernel verdict')

    mutant_files = ('Candidate.bend', 'SourceFixture.bend', 'PositiveFixture.bend', 'MovedFixture.bend', 'RoleFixture.bend', 'GuardFixture.bend', 'Fixture.bend', 'Comparison.bend')
    results = run_tasks([
        lambda: verdict(command, proof, environment, evidence / 'proof.log'),
        lambda: check_only(command, directory / 'Comparison.bend', environment, evidence / 'comparison-proof.log'),
        check_direct,
        lambda: observations(command, environment, directory, evidence / 'bend.log', 'Comparison.bend'),
        lambda: json.loads(run(['lake', 'env', 'lean', '--run', 'tests/bend_mcs_families_comparison.lean'],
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
        raise RuntimeError('Bend, Lean and specified MCS family observations disagree')
    if observed != MUTATED or observed[:-1] != bend[:-1]:
        raise RuntimeError('Mutation did not move the actual parent source while preserving original occurrences and local graph validity')
    if (not all(token in failure for token in ('SOME PROOFS FAIL', 'expected', 'observed'))
            or not re.search(r'Location: Laws\.candidate_cojoining\b', failure)):
        raise RuntimeError('MCS parent cojoining mutation failed outside the fixed cojoining law')
    assert_single_mutation(baseline, source_snapshot(mutant))
    if source_snapshot(original) != baseline:
        raise RuntimeError('MCS parent cojoining mutation altered the original source tree')
    verdict(command, proof, environment, evidence / 'restored-proof.log')
    (evidence / 'result.json').write_text(json.dumps({
        'sources': {p.relative_to(original).as_posix(): digest(p)
                    for p in original.rglob('*.bend')},
        'mcs_families_laws_kernel_checked': True,
        'observations_agree': True,
        'original_observations': bend,
        'mutant_observations': observed,
        'parent_cojoining_mutation_rejected': True,
        'mutant_all_local_bindings_and_original_occurrences_retained': True,
        'whole_source_mutation_guard': True,
        'mathematical_correspondence': 'Clafer.BendMCSFamilies',
        'cross_language_equivalence_proved': False,
    }, indent=2) + '\n')
    print('Bend MCS family, Lean comparison and parent cojoining mutation passed.', flush=True)
