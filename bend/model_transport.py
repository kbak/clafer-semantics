"""Check split model transport, inverse directions and a wrong preimage mutant."""

import json
import re
import shutil

from runtime import ROOT, digest
from support import run, verdict
from semantic_equality import observations


LAWS = (
    'injective', 'surjective', 'split', 'reverse_split_fails',
    'projection_injective', 'inclusion_surjective', 'inclusion_not_injective',
    'projection_no_identity_preimage', 'candidate_preimage', 'candidate_restricts',
    'infinite_vertices', 'observations', 'nonempty_declaration',
)


# [itest->req~model-reduct-injective~1]
# [itest->req~model-reduct-surjective~1]
def check_model_transport(command, environment, out):
    evidence = out / 'model-transport'
    evidence.mkdir()
    original = out / 'original/DPGraph'
    directory = original / 'transport'
    proof = directory / 'PROOF.bend'
    verdict(command, proof, environment, evidence / 'proof.log')
    book = evidence / 'proof.bendtt'
    run([*command, str(proof), '-o', str(book)], directory, environment, evidence / 'elaboration.log')
    exported = book.read_text()
    for name in LAWS:
        if not re.search(r'^LAWS_3a_' + name.replace('_', '__') + r' :', exported, re.MULTILINE):
            raise RuntimeError(f'Model transport law absent from kernel input: {name}')
    direct = run([environment['BENDTT'], str(book)], evidence, environment, evidence / 'direct.log')
    if direct.strip() != 'ALL PROOFS CHECK':
        raise RuntimeError('Missing direct model transport kernel verdict')

    bend = observations(command, environment, directory, evidence / 'bend.log')
    lean = json.loads(run(['lake', 'env', 'lean', '--run', 'tests/bend_transport_comparison.lean'],
                          ROOT, environment, evidence / 'lean.log'))
    if bend != lean or bend != [1, 1, 1, 0, 0, 5]:
        raise RuntimeError('Bend, Lean and specified transport observations disagree')

    mutant = evidence / 'mutant/DPGraph'
    shutil.copytree(original, mutant)
    fixture = mutant / 'transport/Fixture.bend'
    source = fixture.read_text()
    before = '  preimage_model(small(True{}),inclusion_surjective(small(True{})))'
    if source.count(before) != 1:
        raise RuntimeError('Missing unique preimage mutation site')
    fixture.write_text(source.replace(before, '  constant(False{})'))
    for path in original.rglob('*.bend'):
        relative = path.relative_to(original)
        if relative.as_posix() != 'transport/Fixture.bend' and digest(mutant / relative) != digest(path):
            raise RuntimeError(f'Preimage mutation changed {relative}')
    verdict(command, fixture, environment, evidence / 'mutant-code.log')
    if observations(command, environment, fixture.parent, evidence / 'mutant-observations.log') != [0, 0, 1, 0, 0, 5]:
        raise RuntimeError('Mutation did not change the supplied preimage')
    failure = run([*command, str(fixture.parent / 'PROOF.bend'), '--verdict'], fixture.parent, environment,
                  evidence / 'mutation-proof.log', success=False)
    if not all(token in failure for token in
               ('SOME PROOFS FAIL', 'expected', 'observed', 'Location: Laws.candidate_preimage')):
        raise RuntimeError('Preimage mutation failed outside the candidate-preimage law')
    verdict(command, proof, environment, evidence / 'restored-proof.log')
    (evidence / 'result.json').write_text(json.dumps({
        'sources': {p.relative_to(original).as_posix(): digest(p) for p in original.rglob('*.bend')},
        'split_model_laws_kernel_checked': True,
        'observations_agree': True,
        'wrong_preimage_mutation_rejected': True,
        'mathematical_correspondence': 'DPGraph.BendRestriction and DPGraph.ModelTransport',
        'cross_language_equivalence_proved': False,
    }, indent=2) + '\n')
    print('Bend split model laws, Lean comparison and wrong preimage mutation passed.', flush=True)
