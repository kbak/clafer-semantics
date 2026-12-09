"""Check link-fiber multiplicity, cardinal bounds and distinct-value mutation."""

import json
import re
import shutil

from runtime import ROOT, digest
from support import run, verdict
from semantic_equality import observations


LAWS = (
    'checker_sound',
    'checker_complete',
    'finite_collision',
    'finite_no_injection',
    'finite_get_naturals',
    'finite_index_value_injective',
    'finite_naturals_injective',
    'batch_forth_pair',
    'batch_back_pair',
    'batch_identity',
    'batch_joined',
    'batch_flipped',
    'batch_get',
    'batched_iso_to_paired',
    'batched_iso_refl',
    'batched_iso_symm',
    'batched_iso_inverse',
    'batched_iso_forward',
    'batched_iso_backward',
    'embedding_of_iso',
    'embedding_refl',
    'embedding_trans',
    'embedding_forward',
    'embedding_empty',
    'embedding_forward_batch',
    'range_transport',
    'range_iso_forward',
    'range_iso_backward',
    'range_zero_unbounded',
    'range_exact_finite',
    'meaning_source_to_target_inverse',
    'meaning_source_of_target_inverse',
    'meaning_target_to_source_inverse',
    'meaning_target_of_source_inverse',
    'fiber_lift_forward_vector',
    'fiber_lift_backward_vector',
    'fiber_lift_lift',
    'transport_target_forward',
    'transport_target_backward',
    'transport_source_forward',
    'transport_source_backward',
    'distinct_values_to_keys',
    'distinct_keys_to_values',
    'distinct_iso',
    'distinct_target_forward',
    'distinct_target_backward',
    'distinct_inverse_respect',
    'distinct_inverse_set',
    'distinct_source_forward',
    'distinct_source_backward',
    'constant_fiber_iso',
    'natural_lower',
    'natural_unbounded',
    'natural_no_finite',
    'obstruction_nat_no_finite',
    'fixture_parallel_valid',
    'fixture_one_raw',
    'fixture_one_multiplicity',
    'fixture_two_no_upper',
    'fixture_two_no_raw',
    'fixture_two_no_multiplicity',
    'fixture_exact_finite',
    'fixture_reversal_target',
    'fixture_reversal_no_source',
    'fixture_infinite_unbounded',
    'fixture_infinite_no_finite',
    'observations',
)


# [itest->req~span-representation~1]
# [itest->req~span-family-correspondence~1]
# [itest->req~span-set-valuedness~1]
# [itest->req~predicate-multiplicity~1]
# [itest->req~predicate-examples~1]
def check_multiplicity_bounds(command, environment, out):
    evidence = out / 'multiplicity-bounds'
    evidence.mkdir()
    original = out / 'original/DPGraph'
    directory = original / 'multiplicity'
    proof = directory / 'PROOF.bend'
    declared = set(re.findall(r'^law ([A-Za-z_][A-Za-z_0-9]*):',
                              (directory / 'LAWS.bend').read_text(), re.MULTILINE))
    if declared != set(LAWS):
        raise RuntimeError('Multiplicity bound law declarations differ from the checked inventory')
    verdict(command, proof, environment, evidence / 'proof.log')
    book = evidence / 'proof.bendtt'
    run([*command, str(proof), '-o', str(book)], directory, environment, evidence / 'elaboration.log')
    exported = book.read_text()
    for name in LAWS:
        if not re.search(r'^LAWS_3a_' + name.replace('_', '__') + r' :', exported, re.MULTILINE):
            raise RuntimeError(f'Multiplicity bound law absent from kernel input: {name}')
    direct = run([environment['BENDTT'], str(book)], evidence, environment, evidence / 'direct.log')
    if direct.strip() != 'ALL PROOFS CHECK':
        raise RuntimeError('Missing direct multiplicity bound kernel verdict')

    bend = observations(command, environment, directory, evidence / 'bend.log')
    lean = json.loads(run(['lake', 'env', 'lean', '--run', 'tests/bend_multiplicity_bounds_comparison.lean'],
                          ROOT, environment, evidence / 'lean.log'))
    if bend != lean or bend != [1, 0, 0, 1, 0, 1, 5]:
        raise RuntimeError('Bend, Lean and specified multiplicity bound observations disagree')

    mutant = evidence / 'mutant/DPGraph'
    shutil.copytree(original, mutant)
    fixture = mutant / 'multiplicity/TwoSupport.bend'
    source = fixture.read_text()
    before = 'def candidate(two: Bool) -> Bool:\n  Bool.not(two)'
    if source.count(before) != 1:
        raise RuntimeError('Missing unique distinct-value mutation site')
    fixture.write_text(source.replace(before, 'def candidate(two: Bool) -> Bool:\n  True{}'))
    for path in original.rglob('*.bend'):
        relative = path.relative_to(original)
        if relative.as_posix() != 'multiplicity/TwoSupport.bend' and digest(mutant / relative) != digest(path):
            raise RuntimeError(f'Distinct-value mutation changed {relative}')
    verdict(command, fixture, environment, evidence / 'mutant-code.log')
    verdict(command, fixture.parent / 'Fixture.bend', environment, evidence / 'mutant-fixture.log')
    if observations(command, environment, fixture.parent, evidence / 'mutant-observations.log') != [1, 1, 0, 1, 0, 1, 5]:
        raise RuntimeError('Mutation did not incorrectly accept two parallel link identities')
    failure = run([*command, str(fixture.parent / 'PROOF.bend'), '--verdict'], fixture.parent, environment,
                  evidence / 'mutation-proof.log', success=False)
    if not all(token in failure for token in
               ('SOME PROOFS FAIL', 'expected', 'observed', 'Location: Laws.checker_sound')):
        raise RuntimeError('Distinct-value mutation failed outside the fixed multiplicity soundness law')
    verdict(command, proof, environment, evidence / 'restored-proof.log')
    (evidence / 'result.json').write_text(json.dumps({
        'sources': {p.relative_to(original).as_posix(): digest(p) for p in original.rglob('*.bend')},
        'multiplicity_bound_laws_kernel_checked': True,
        'observations_agree': True,
        'distinct_value_mutation_rejected': True,
        'mathematical_correspondence': 'DPGraph.BendMultiplicityBounds',
        'cross_language_equivalence_proved': False,
    }, indent=2) + '\n')
    print('Bend multiplicity-bound laws, Lean comparison and distinct-value mutation passed.', flush=True)
