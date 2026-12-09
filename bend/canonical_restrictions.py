"""Check canonical support and literal key and a typed full-identity mutation."""

import json
import re
import shutil

from runtime import ROOT, digest
from support import run, verdict
from semantic_equality import observations


LAWS = (
    'fixture_full_valid',
    'fixture_zero_valid',
    'fixture_positive_admitted',
    'fixture_collision_admitted',
    'fixture_empty_admitted',
    'fixture_zero_admitted',
    'fixture_mixed_admitted',
    'fixture_empty_total',
    'fixture_empty_key',
    'fixture_zero_not_total',
    'fixture_positive_total',
    'fixture_positive_key',
    'fixture_collision_arguments_same',
    'fixture_collision_not_key',
    'fixture_same_symbol_bags',
    'fixture_distinct_symbols_rejected',
    'fixture_isolated_exact',
    'fixture_original_count',
    'fixture_distinct_occurrences',
    'fixture_occurrences_complete',
    'fixture_same_bags_sound',
    'fixture_same_bags_complete',
    'fixture_full_injective',
    'fixture_full_distinct',
    'fixture_identity_sound',
    'fixture_identity_complete',
    'identitylaw_full_identity_sound',
    'identitylaw_full_identity_complete',
    'identitylaw_empty_checker_sound',
    'identitylaw_positive_checker_sound',
    'identitylaw_collision_checker_sound',
    'identitylaw_empty_checker_complete',
    'identitylaw_positive_checker_complete',
    'identitylaw_collision_checker_complete',
    'support_total_of_inhabited',
    'support_inhabited_of_total',
    'support_total_of_supported',
    'support_supported_of_total',
    'support_witness_index',
    'support_empty_index_refutes_total',
    'support_empty_arity_refutes_total',
    'support_empty_supported',
    'support_empty_total',
    'source_refl',
    'source_symm',
    'source_respect',
    'arguments_forth_rel',
    'arguments_back_key',
    'arguments_back_rel',
    'arguments_bridge',
    'arguments_to_encoded',
    'arguments_from_encoded',
    'arguments_to_packet',
    'arguments_from_packet',
    'wrappedfunction_certificate',
    'wrappedfunction_single',
    'wrappedfunction_respect',
    'wrappedfunction_iso',
    'wrappedfunction_to_value',
    'wrappedfunction_of_value',
    'predicate_to_symbol',
    'predicate_of_symbol',
    'choice_of_pair',
    'choice_map',
    'pair_to_pair',
    'pair_to_bags',
    'pair_from_bags',
    'pair_key_of_choice',
    'pair_choice_of_key',
    'keypacket_vertex_exact',
    'keypacket_edge_exact',
    'keypacket_binding_exact',
    'keypacket_to_pair',
    'full_key_exact',
    'full_args_exact',
    'literalkey_packet_to_key',
    'literalkey_packet_of_key',
    'literalkey_to_packet_bags',
    'literalkey_from_packet_bags',
    'literalkey_of_separated',
    'literalkey_to_separated',
    'observations',
)


# [itest->req~formalcd-metamodel-realization~1]
# [itest->req~formalcd-realization-boundaries~1]
# [itest->req~formalcd-formula-identity~1]
# [itest->req~predicate-key~1]
def check_canonical_restrictions(command, environment, out):
    evidence = out / 'canonical_restrictions'
    evidence.mkdir()
    original = out / 'original'
    directory = original / 'FormalCD/canonical_restrictions'
    proof = directory / 'PROOF.bend'
    declared = set(re.findall(r'^law ([A-Za-z_][A-Za-z_0-9]*):',
                              (directory / 'LAWS.bend').read_text(), re.MULTILINE))
    if declared != set(LAWS):
        raise RuntimeError('CanonicalRestrictions law declarations differ from the checked inventory')
    verdict(command, proof, environment, evidence / 'proof.log')
    book = evidence / 'proof.bendtt'
    run([*command, str(proof), '-o', str(book)], directory, environment, evidence / 'elaboration.log')
    exported = book.read_text()
    for name in LAWS:
        if not re.search(r'^LAWS_3a_' + name.replace('_', '__') + r' :', exported, re.MULTILINE):
            raise RuntimeError(f'CanonicalRestrictions law absent from kernel input: {name}')
    direct = run([environment['BENDTT'], str(book)], evidence, environment, evidence / 'direct.log')
    if direct.strip() != 'ALL PROOFS CHECK':
        raise RuntimeError('Missing direct canonical_restrictions kernel verdict')

    bend = observations(command, environment, directory, evidence / 'bend.log', 'Comparison.bend')
    lean = json.loads(run(['lake', 'env', 'lean', '--run', 'tests/bend_canonical_restrictions_comparison.lean'],
                          ROOT, environment, evidence / 'lean.log'))
    if bend != lean or bend != [1, 0, 1, 1, 0, 2, 1, 0, 0, 1]:
        raise RuntimeError('Bend, Lean and specified canonical_restrictions observations disagree')

    mutant = evidence / 'mutant'
    shutil.copytree(original, mutant)
    fixture = mutant / 'FormalCD/canonical_restrictions/Candidate.bend'
    source = fixture.read_text()
    before = 'def full_identity(a: Bool,b: Bool) -> Bool:\n  Fixture.bool_eq(Fixture.isolated_image(a),Fixture.isolated_image(b))\n'
    if source.count(before) != 1:
        raise RuntimeError('Missing unique full-identity mutation site')
    fixture.write_text(source.replace(before, 'def full_identity(a: Bool,b: Bool) -> Bool:\n  Fixture.same_bags(a,b)\n'))
    for path in original.rglob('*.bend'):
        relative = path.relative_to(original)
        if relative.as_posix() != 'FormalCD/canonical_restrictions/Candidate.bend' and digest(mutant / relative) != digest(path):
            raise RuntimeError(f'CanonicalRestrictions mutation changed {relative}')
    verdict(command, fixture, environment, evidence / 'mutant-context.log')
    verdict(command, fixture.parent / 'Comparison.bend', environment, evidence / 'mutant-code.log')
    if observations(command, environment, fixture.parent, evidence / 'mutant-observations.log', 'Comparison.bend') != [1, 0, 1, 1, 1, 2, 1, 0, 0, 1]:
        raise RuntimeError('Mutation did not change the actual full-formula identity decision')
    failure = run([*command, str(fixture.parent / 'PROOF.bend'), '--verdict'], fixture.parent, environment,
                  evidence / 'mutation-proof.log', success=False)
    if not (all(token in failure for token in ('SOME PROOFS FAIL', 'expected', 'observed'))
            and any(name in failure for name in ('full_identity_sound', 'full__identity__sound'))):
        raise RuntimeError('CanonicalRestrictions mutation failed outside the fixed full-formula identity law')
    verdict(command, proof, environment, evidence / 'restored-proof.log')
    (evidence / 'result.json').write_text(json.dumps({
        'sources': {p.relative_to(original).as_posix(): digest(p) for p in original.rglob('*.bend')},
        'canonical_restrictions_laws_kernel_checked': True,
        'observations_agree': True,
        'full_identity_mutation_rejected': True,
        'mathematical_correspondence': 'FormalCD.BendCanonicalRestrictions',
        'cross_language_equivalence_proved': False,
    }, indent=2) + '\n')
    print('Bend canonical support and literal key, Lean comparison and full-identity mutation passed.', flush=True)
