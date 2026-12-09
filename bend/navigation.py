"""Check navigation, relational and finite-count laws with duplicate-link mutation."""

import json
import re
import shutil

from runtime import ROOT, digest
from support import run, verdict
from semantic_equality import observations


LAWS = (
    'checker_complete',
    'checker_sound',
    'image_image_span_forward',
    'image_image_span_backward',
    'image_empty',
    'image_subset',
    'image_singleton_forward',
    'image_singleton_backward',
    'image_walk',
    'join_forward',
    'join_backward',
    'invariance_relation_forward',
    'invariance_relation_backward',
    'invariance_image_forward',
    'invariance_image_backward',
    'one_characterize',
    'one_to_inhabited',
    'one_to_single',
    'one_of_inhabited_single',
    'onespan_to_total',
    'onespan_to_single',
    'onespan_of_total_single',
    'onespan_function_one',
    'unique_of_one',
    'unique_to_one',
    'unique_to_total',
    'singleton_of_path',
    'singleton_one',
    'singleton_function',
    'compositefiber_projected',
    'compositefiber_lift',
    'compositefiber_multiplicity_forward',
    'compositefiber_multiplicity_backward',
    'finiteorder_compare',
    'finiteorder_widen_value',
    'finiteembedding_of_le',
    'finiteembedding_to_le',
    'finiteembedding_no_successor',
    'finitecount_index_forward',
    'finitecount_index_backward',
    'finitecount_forward',
    'finitecount_backward',
    'finitecount_fiber_forward',
    'finitecount_fiber_backward',
    'finitecount_zero_unbounded',
    'finitecount_exact',
    'finitefixture_singleton',
    'finitefixture_fiber_presentation',
    'finitefixture_fiber_exact',
    'finitefixture_fiber_count',
    'finitefixture_infinite_supports',
    'finitefixture_empty',
    'finitefixture_finite',
    'finitefixture_unbounded',
    'finitefixture_lower_rejected',
    'finitefixture_upper_rejected',
    'compositefixture_functional',
    'compositefixture_exact_two',
    'compositefixture_first_action',
    'compositefixture_joined',
    'compositefixture_joined_first',
    'compositefixture_joined_second',
    'fixture_repeated',
    'fixture_image_target',
    'fixture_parallel_not_single',
    'fixture_parallel_not_one',
    'fixture_unique_values',
    'fixture_branching_image',
    'fixture_branching_not_singleton',
    'fixture_empty_not_singleton',
    'fixture_nat_function',
    'fixture_nat_one',
    'inclusionnormalization_valid',
    'inclusionnormalization_link_key',
    'inclusionnormalization_of_subset',
    'inclusionnormalization_to_subset',
    'inclusionnormalization_normalize',
    'pairkey_bag_of_shared',
    'pairkey_to_criterion',
    'pairkey_shared',
    'pairkey_of_criterion',
    'pairkey_indexed_bags',
    'pairkey_from_family_key',
    'normalizationfixture_normalized',
    'normalizationfixture_source_action',
    'normalizationfixture_pair_key',
    'normalizationfixture_pair_criterion',
    'normalizationfixture_constants_rejected',
    'normalizationfixture_literal_relation',
    'observations',
)


# [itest->req~reusable-span-laws~1]
def check_navigation(command, environment, out):
    evidence = out / 'navigation'
    evidence.mkdir()
    original = out / 'original/DPGraph'
    directory = original / 'navigation'
    proof = directory / 'PROOF.bend'
    declared = set(re.findall(r'^law ([A-Za-z_][A-Za-z_0-9]*):',
                              (directory / 'LAWS.bend').read_text(), re.MULTILINE))
    if declared != set(LAWS):
        raise RuntimeError('Navigation law declarations differ from the checked inventory')
    verdict(command, proof, environment, evidence / 'proof.log')
    book = evidence / 'proof.bendtt'
    run([*command, str(proof), '-o', str(book)], directory, environment, evidence / 'elaboration.log')
    exported = book.read_text()
    for name in LAWS:
        if not re.search(r'^LAWS_3a_' + name.replace('_', '__') + r' :', exported, re.MULTILINE):
            raise RuntimeError(f'Navigation law absent from kernel input: {name}')
    direct = run([environment['BENDTT'], str(book)], evidence, environment, evidence / 'direct.log')
    if direct.strip() != 'ALL PROOFS CHECK':
        raise RuntimeError('Missing direct navigation kernel verdict')

    bend = observations(command, environment, directory, evidence / 'bend.log')
    lean = json.loads(run(['lake', 'env', 'lean', '--run', 'tests/bend_navigation_comparison.lean'],
                          ROOT, environment, evidence / 'lean.log'))
    if bend != lean or bend != [1, 0, 12, 1, 3, 3, 0]:
        raise RuntimeError('Bend, Lean and specified navigation observations disagree')

    mutant = evidence / 'mutant/DPGraph'
    shutil.copytree(original, mutant)
    fixture = mutant / 'navigation/Candidate.bend'
    source = fixture.read_text()
    before = '  Bool.or(first,second)\n'
    if source.count(before) != 1:
        raise RuntimeError('Missing unique duplicate-link mutation site')
    fixture.write_text(source.replace(before, '  Bool.and(first,Bool.not(second))\n'))
    for path in original.rglob('*.bend'):
        relative = path.relative_to(original)
        if relative.as_posix() != 'navigation/Candidate.bend' and digest(mutant / relative) != digest(path):
            raise RuntimeError(f'Navigation mutation changed {relative}')
    verdict(command, fixture.parent / 'Fixture.bend', environment, evidence / 'mutant-code.log')
    if observations(command, environment, fixture.parent, evidence / 'mutant-observations.log') != [0, 0, 12, 1, 3, 3, 0]:
        raise RuntimeError('Mutation did not change the actual repeated-link navigation result')
    failure = run([*command, str(fixture.parent / 'PROOF.bend'), '--verdict'], fixture.parent, environment,
                  evidence / 'mutation-proof.log', success=False)
    if not all(token in failure for token in
               ('SOME PROOFS FAIL', 'expected', 'observed', 'Location: Laws.checker_complete')):
        raise RuntimeError('Navigation mutation failed outside the fixed navigation completeness law')
    verdict(command, proof, environment, evidence / 'restored-proof.log')
    (evidence / 'result.json').write_text(json.dumps({
        'sources': {p.relative_to(original).as_posix(): digest(p) for p in original.rglob('*.bend')},
        'navigation_laws_kernel_checked': True,
        'observations_agree': True,
        'duplicate_link_mutation_rejected': True,
        'mathematical_correspondence': 'DPGraph.BendNavigation',
        'cross_language_equivalence_proved': False,
    }, indent=2) + '\n')
    print('Bend navigation laws, Lean comparison and duplicate-link mutation passed.', flush=True)
