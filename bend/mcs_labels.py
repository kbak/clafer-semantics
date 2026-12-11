"""Check complete MCS naming, independent referents and an actual map-name mutation."""

import json
import re
import shutil
import stat

from parallel import run_tasks
from runtime import ROOT, digest
from support import check_only, run, verdict, verdict_bundle
from semantic_equality import observations


LAWS = (
    'code_role_cover',
    'code_role_disjoint',
    'code_class_label',
    'code_map_label',
    'code_live',
    'naming_ordinary',
    'naming_ordinary_name',
    'facts_head_name',
    'facts_inclusion_name',
    'facts_sing_forward',
    'facts_sing_backward',
    'facts_primitive_forward',
    'facts_primitive_backward',
    'facts_target_name_via_head',
    'reserved_users',
    'reserved_reserved_names_exclude_users',
    'target_head_for_target',
    'target_target_name_via_actual_head',
    'candidate_naming',
    'namefixture_class_live',
    'namefixture_map_live',
    'namefixture_class_ref_live',
    'namefixture_map_ref_live',
    'namefixture_role_live',
    'namefixture_role_class',
    'namefixture_role_map',
    'positivefixture_sing_forward',
    'positivefixture_sing_backward',
    'positivefixture_primitive_forward',
    'positivefixture_primitive_backward',
    'positivefixture_valid',
    'candidate_class_refs_retained',
    'candidate_map_refs_retained',
    'candidate_class_names_retained',
    'negativefixture_moved_rejected',
    'fixture_parent_names',
    'fixture_dref_names',
    'fixture_inclusion_names',
    'fixture_class_names',
    'fixture_unicode_target',
    'fixture_target_via_head',
    'fixture_parents_distinct',
    'fixture_drefs_distinct',
    'fixture_inclusions_distinct',
    'fixture_class_refs_distinct',
    'fixture_parent_refs_distinct',
    'fixture_dref_refs_distinct',
    'fixture_inclusion_refs_distinct',
    'fixture_role_cover',
    'fixture_role_disjoint',
    'fixture_user_reserved_rejected',
    'fixture_graph_valid',
    'observations',
)

EXPECTED = [1, 4, 3, 6, 4, 1, 1, 1, 1, 0]
MUTATED = [1, 4, 3, 6, 4, 1, 1, 1, 1, 1]
MUTATION_FILE = 'Clafer/mcs_labels/Candidate.bend'



def source_snapshot(directory):
    """Pin every copied source file and mode, including immutable proof files."""
    return {path.relative_to(directory).as_posix():
            (digest(path), stat.S_IMODE(path.stat().st_mode))
            for path in directory.rglob('*') if path.is_file()}


def assert_single_mutation(before, after):
    if set(before) != set(after):
        raise RuntimeError('MCS map naming mutation changed the source file inventory')
    changed = {name for name in before if before[name] != after[name]}
    if changed != {MUTATION_FILE} or before[MUTATION_FILE][1] != after[MUTATION_FILE][1]:
        raise RuntimeError(f'MCS map naming mutation changed files outside its exact site: {sorted(changed)}')


# [itest->req~clafer-mcs-disciplines~1]
def check_mcs_labels(command, environment, out):
    evidence = out / 'mcs-labels'
    evidence.mkdir()
    original = out / 'original'
    directory = original / 'Clafer/mcs_labels'
    proof = directory / 'PROOF.bend'
    declared = re.findall(r'^law ([A-Za-z_][A-Za-z_0-9]*):',
                          (directory / 'LAWS.bend').read_text(), re.MULTILINE)
    if len(declared) != len(LAWS) or set(declared) != set(LAWS):
        raise RuntimeError('MCS labels laws differ from the checked inventory')
    baseline = source_snapshot(original)
    mutant = evidence / 'mutant'
    shutil.copytree(original, mutant)
    candidate = mutant / MUTATION_FILE
    source = candidate.read_text()
    before = 'def parent_named() -> Bool:\n  True{}'
    after = 'def parent_named() -> Bool:\n  False{}'
    if source.count(before) != 1:
        raise RuntimeError('Missing unique map-name mutation site')
    candidate.write_text(source.replace(before, after))
    assert_single_mutation(baseline, source_snapshot(mutant))

    def check_direct():
        book = evidence / 'proof.bendtt'
        run([*command, str(proof), '-o', str(book)], directory, environment, evidence / 'elaboration.log')
        exported = book.read_text()
        for name in LAWS:
            if not re.search(r'^LAWS_3a_' + name.replace('_', '__') + r' :', exported, re.MULTILINE):
                raise RuntimeError(f'MCS labels law absent from kernel input: {name}')
        if not re.search(r'^Comparison_3a_main :', exported, re.MULTILINE):
            raise RuntimeError('Comparison main absent from kernel input')
        direct = run([environment['BENDTT'], str(book)], evidence, environment, evidence / 'direct.log')
        if direct.strip() != 'ALL PROOFS CHECK':
            raise RuntimeError('Missing direct MCS labels kernel verdict')

    mutant_files = ('Candidate.bend', 'SourceFixture.bend', 'NameFixture.bend', 'PositiveFixture.bend', 'MovedFixture.bend', 'NegativeFixture.bend', 'Fixture.bend', 'Comparison.bend')
    results = run_tasks([
        lambda: verdict(command, proof, environment, evidence / 'proof.log'),
        lambda: check_only(command, directory / 'Comparison.bend', environment, evidence / 'comparison-proof.log'),
        check_direct,
        lambda: observations(command, environment, directory, evidence / 'bend.log', 'Comparison.bend'),
        lambda: json.loads(run(['lake', 'env', 'lean', '--run', 'tests/bend_mcs_labels_comparison.lean'],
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
        raise RuntimeError('Bend, Lean and specified MCS labels observations disagree')
    if observed != MUTATED or observed[:-1] != bend[:-1]:
        raise RuntimeError('Mutation did not change the actual parent name while preserving role identities, referents and class names')
    if (not all(token in failure for token in ('SOME PROOFS FAIL', 'expected', 'observed'))
            or not re.search(r'Location: Laws\.candidate_naming\b', failure)):
        raise RuntimeError('MCS map naming mutation failed outside the fixed complete naming law')
    assert_single_mutation(baseline, source_snapshot(mutant))
    if source_snapshot(original) != baseline:
        raise RuntimeError('MCS map naming mutation altered the original source tree')
    verdict(command, proof, environment, evidence / 'restored-proof.log')
    (evidence / 'result.json').write_text(json.dumps({
        'sources': {p.relative_to(original).as_posix(): digest(p)
                    for p in original.rglob('*.bend')},
        'mcs_labels_laws_kernel_checked': True,
        'observations_agree': True,
        'original_observations': bend,
        'mutant_observations': observed,
        'map_naming_mutation_rejected': True,
        'mutant_role_identities_referents_and_class_names_retained': True,
        'whole_source_mutation_guard': True,
        'mathematical_correspondence': 'Clafer.BendMCSLabels',
        'cross_language_equivalence_proved': False,
    }, indent=2) + '\n')
    print('Bend MCS labels, Lean comparison and map naming mutation passed.', flush=True)
