"""Check full candidate admission and formula identity with reconstruction mutation."""

import json
import re
import shutil

from runtime import ROOT, digest
from support import run, verdict
from semantic_equality import observations


LAWS = (
    'reconstruction',
    'reconstruction_full',
    'incidence_admit',
    'incidence_incidence',
    'incidence_actions',
    'transport_valid',
    'admission_reflexive',
    'admission_same',
    'admission_transport',
    'admission_represents',
    'admission_admitted',
    'identity_reconstruct',
    'identity_describe',
    'identity_admitted',
    'identity_candidate_roundtrip',
    'identity_formula_roundtrip',
    'identity_identity_forward',
    'identity_identity_backward',
    'identity_symbol',
    'fixture_ordered_valid',
    'fixture_repeated_valid',
    'fixture_changed_position',
    'fixture_changed_symbol',
    'fixture_semantic_representation',
    'fixture_semantic_admission',
    'fixture_malformed_actions',
    'fixture_bad_source',
    'fixture_bad_target',
    'fixture_source_has_no_formula',
    'fixture_target_has_no_formula',
    'fixture_isolated_valid',
    'fixture_changed_isolated',
    'fixture_isolated_arrow_equal',
    'fixture_infinite_valid',
    'fixture_infinite_observation',
    'fixture_repeated_occurrences',
    'projection_argument_projection',
    'projection_argument_iso',
    'projection_equal_bags',
    'projection_bag_does_not_identify',
    'observations',
)


# [itest->req~formalcd-formula-identity~1]
def check_formula_identity(command, environment, out):
    evidence = out / 'formula_identity'
    evidence.mkdir()
    original = out / 'original'
    directory = original / 'FormalCD/binding'
    proof = directory / 'PROOF.bend'
    declared = set(re.findall(r'^law ([A-Za-z_][A-Za-z_0-9]*):',
                              (directory / 'LAWS.bend').read_text(), re.MULTILINE))
    if declared != set(LAWS):
        raise RuntimeError('FormulaIdentity law declarations differ from the checked inventory')
    verdict(command, proof, environment, evidence / 'proof.log')
    book = evidence / 'proof.bendtt'
    run([*command, str(proof), '-o', str(book)], directory, environment, evidence / 'elaboration.log')
    exported = book.read_text()
    for name in LAWS:
        if not re.search(r'^LAWS_3a_' + name.replace('_', '__') + r' :', exported, re.MULTILINE):
            raise RuntimeError(f'FormulaIdentity law absent from kernel input: {name}')
    direct = run([environment['BENDTT'], str(book)], evidence, environment, evidence / 'direct.log')
    if direct.strip() != 'ALL PROOFS CHECK':
        raise RuntimeError('Missing direct formula_identity kernel verdict')

    bend = observations(command, environment, directory, evidence / 'bend.log')
    lean = json.loads(run(['lake', 'env', 'lean', '--run', 'tests/bend_formula_identity_comparison.lean'],
                          ROOT, environment, evidence / 'lean.log'))
    if bend != lean or bend != [0, 1, 1, 7, 37]:
        raise RuntimeError('Bend, Lean and specified formula_identity observations disagree')

    mutant = evidence / 'mutant'
    shutil.copytree(original, mutant)
    fixture = mutant / 'FormalCD/binding/Candidate.bend'
    source = fixture.read_text()
    before = '  value\n'
    if source.count(before) != 1:
        raise RuntimeError('Missing unique reconstruction mutation site')
    fixture.write_text(source.replace(before, '  0n\n'))
    for path in original.rglob('*.bend'):
        relative = path.relative_to(original)
        if relative.as_posix() != 'FormalCD/binding/Candidate.bend' and digest(mutant / relative) != digest(path):
            raise RuntimeError(f'FormulaIdentity mutation changed {relative}')
    verdict(command, fixture.parent / 'Fixture.bend', environment, evidence / 'mutant-code.log')
    if observations(command, environment, fixture.parent, evidence / 'mutant-observations.log') != [0, 1, 1, 0, 37]:
        raise RuntimeError('Mutation did not change the actual reconstructed isolated vertex')
    failure = run([*command, str(fixture.parent / 'PROOF.bend'), '--verdict'], fixture.parent, environment,
                  evidence / 'mutation-proof.log', success=False)
    if not all(token in failure for token in
               ('SOME PROOFS FAIL', 'expected', 'observed', 'Location: Laws.reconstruction')):
        raise RuntimeError('FormulaIdentity mutation failed outside the fixed full reconstruction law')
    verdict(command, proof, environment, evidence / 'restored-proof.log')
    (evidence / 'result.json').write_text(json.dumps({
        'sources': {p.relative_to(original).as_posix(): digest(p) for p in original.rglob('*.bend')},
        'formula_identity_laws_kernel_checked': True,
        'observations_agree': True,
        'reconstruction_mutation_rejected': True,
        'mathematical_correspondence': 'FormalCD.BendFormulaIdentity',
        'cross_language_equivalence_proved': False,
    }, indent=2) + '\n')
    print('Bend full formula-identity laws, Lean comparison and reconstruction mutation passed.', flush=True)
