"""Check explicit integer realization and partial extraction with a wrong-result mutation."""

import json
import re
import shutil

from runtime import ROOT, digest
from support import run, verdict
from semantic_equality import observations


LAWS = (
    'candidate_result',
    'realization_injective',
    'realization_domain_valid',
    'realization_image_inverse',
    'realization_domain_roundtrip',
    'realization_integer_roundtrip',
    'realization_member_forward',
    'realization_member_backward',
    'singleton_single_same',
    'singleton_extracts',
    'singleton_defined',
    'singleton_encoded_extracts',
    'singleton_singleton_valid',
    'singleton_encoded_valid',
    'uniqueness_unique',
    'uniqueness_multiple',
    'failure_empty_rejected',
    'failure_off_domain',
    'failure_empty_valid',
    'result_success_forward',
    'result_success_backward',
    'result_failure_forward',
    'result_failure_backward',
    'result_unique',
    'result_encoded',
    'result_empty',
    'result_multiple',
    'result_off_domain',
    'fixture_valid',
    'fixture_absent',
    'fixture_certified',
    'fixture_empty_result',
    'fixture_all_valid',
    'fixture_multiple_result',
    'fixture_off_result',
    'fixture_wrong_result',
    'certified_value',
    'decoded_encode',
    'off_decode',
    'observations',
)


# [itest->req~formalcd-integer-realization~1]
def check_integer_realization(command, environment, out):
    evidence = out / 'integer_realization'
    evidence.mkdir()
    original = out / 'original'
    directory = original / 'FormalCD/integer'
    proof = directory / 'PROOF.bend'
    declared = set(re.findall(r'^law ([A-Za-z_][A-Za-z_0-9]*):',
                              (directory / 'LAWS.bend').read_text(), re.MULTILINE))
    if declared != set(LAWS):
        raise RuntimeError('IntegerRealization law declarations differ from the checked inventory')
    verdict(command, proof, environment, evidence / 'proof.log')
    book = evidence / 'proof.bendtt'
    run([*command, str(proof), '-o', str(book)], directory, environment, evidence / 'elaboration.log')
    exported = book.read_text()
    for name in LAWS:
        if not re.search(r'^LAWS_3a_' + name.replace('_', '__') + r' :', exported, re.MULTILINE):
            raise RuntimeError(f'IntegerRealization law absent from kernel input: {name}')
    direct = run([environment['BENDTT'], str(book)], evidence, environment, evidence / 'direct.log')
    if direct.strip() != 'ALL PROOFS CHECK':
        raise RuntimeError('Missing direct integer_realization kernel verdict')

    bend = observations(command, environment, directory, evidence / 'bend.log', 'Candidate.bend')
    lean = json.loads(run(['lake', 'env', 'lean', '--run', 'tests/bend_integer_comparison.lean'],
                          ROOT, environment, evidence / 'lean.log'))
    if bend != lean or bend != [1, 5, 7, 0, 0, 0, 0]:
        raise RuntimeError('Bend, Lean and specified integer_realization observations disagree')

    mutant = evidence / 'mutant'
    shutil.copytree(original, mutant)
    fixture = mutant / 'FormalCD/integer/Candidate.bend'
    source = fixture.read_text()
    before = 'def recovered(value: Z.Integer) -> Z.Integer:\n  value\n'
    if source.count(before) != 1:
        raise RuntimeError('Missing unique integer recovery mutation site')
    fixture.write_text(source.replace(before, 'def recovered(value: Z.Integer) -> Z.Integer:\n  Z.Nonnegative{0n}\n'))
    for path in original.rglob('*.bend'):
        relative = path.relative_to(original)
        if relative.as_posix() != 'FormalCD/integer/Candidate.bend' and digest(mutant / relative) != digest(path):
            raise RuntimeError(f'IntegerRealization mutation changed {relative}')
    verdict(command, fixture, environment, evidence / 'mutant-code.log')
    if observations(command, environment, fixture.parent, evidence / 'mutant-observations.log', 'Candidate.bend') != [0, 0, 7, 0, 0, 0, 0]:
        raise RuntimeError('Mutation did not change the actual recovered integer')
    failure = run([*command, str(fixture.parent / 'PROOF.bend'), '--verdict'], fixture.parent, environment,
                  evidence / 'mutation-proof.log', success=False)
    if not all(token in failure for token in
               ('SOME PROOFS FAIL', 'expected', 'observed', 'Location: Laws.candidate_result')):
        raise RuntimeError('IntegerRealization mutation failed outside the fixed extraction law')
    verdict(command, proof, environment, evidence / 'restored-proof.log')
    (evidence / 'result.json').write_text(json.dumps({
        'sources': {p.relative_to(original).as_posix(): digest(p) for p in original.rglob('*.bend')},
        'integer_realization_laws_kernel_checked': True,
        'observations_agree': True,
        'wrong_integer_mutation_rejected': True,
        'mathematical_correspondence': 'FormalCD.BendInteger',
        'cross_language_equivalence_proved': False,
    }, indent=2) + '\n')
    print('Bend integer realization laws, Lean comparison and wrong-result mutation passed.', flush=True)
