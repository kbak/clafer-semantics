"""Check pullback composition and an identity-losing pair mutation."""

import json
import re
import shutil

from runtime import ROOT, digest
from support import run, verdict
from semantic_equality import observations


LAWS = (
    'iso_identity', 'iso_symm', 'iso_trans', 'old_iso', 'compose',
    'red_forward', 'red_backward', 'certificate_independent',
    'left_unit', 'right_unit', 'associator', 'family_equivalence',
    'two_paths', 'two_paths_distinct', 'parallel_distinct', 'empty_composite',
    'infinite_indices', 'candidate_indices', 'observations',
    'compose_code', 'associator_action', 'joined_indices',
)


# [itest->req~span-representation~1]
# [itest->req~span-family-correspondence~1]
# [itest->req~span-composition~1]
# [itest->req~span-relation-composition~1]
# [itest->req~span-examples~1]
def check_composition(command, environment, out):
    evidence = out / 'composition'
    evidence.mkdir()
    original = out / 'original/DPGraph'
    directory = original / 'admitted'
    proof = directory / 'PROOF.bend'
    verdict(command, proof, environment, evidence / 'proof.log')
    book = evidence / 'proof.bendtt'
    run([*command, str(proof), '-o', str(book)], directory, environment, evidence / 'elaboration.log')
    exported = book.read_text()
    for name in LAWS:
        if not re.search(r'^LAWS_3a_' + name.replace('_', '__') + r' :', exported, re.MULTILINE):
            raise RuntimeError(f'Composition law absent from kernel input: {name}')
    direct = run([environment['BENDTT'], str(book)], evidence, environment, evidence / 'direct.log')
    if direct.strip() != 'ALL PROOFS CHECK':
        raise RuntimeError('Missing direct composition kernel verdict')

    bend = observations(command, environment, directory, evidence / 'bend.log')
    lean = json.loads(run(['lake', 'env', 'lean', '--run', 'tests/bend_composition_comparison.lean'],
                          ROOT, environment, evidence / 'lean.log'))
    if bend != lean or bend != [0, 1, 0, 1, 5, 1, 1]:
        raise RuntimeError('Bend, Lean and specified composition observations disagree')

    mutant = evidence / 'mutant/DPGraph'
    shutil.copytree(original, mutant)
    fixture = mutant / 'admitted/Fixture.bend'
    source = fixture.read_text()
    before = 'first(),second(),x,Unit{},(Unit{},(Unit{},{==})))'
    if source.count(before) != 1:
        raise RuntimeError('Missing unique identity-losing mutation site')
    fixture.write_text(source.replace(before, 'first(),second(),False{},Unit{},(Unit{},(Unit{},{==})))'))
    for path in original.rglob('*.bend'):
        relative = path.relative_to(original)
        if relative.as_posix() != 'admitted/Fixture.bend' and digest(mutant / relative) != digest(path):
            raise RuntimeError(f'Identity-losing mutation changed {relative}')
    verdict(command, fixture, environment, evidence / 'mutant-code.log')
    if observations(command, environment, fixture.parent, evidence / 'mutant-observations.log') != [0, 0, 0, 1, 5, 1, 1]:
        raise RuntimeError('Mutation did not lose the supplied True link')
    failure = run([*command, str(fixture.parent / 'PROOF.bend'), '--verdict'], fixture.parent, environment,
                  evidence / 'mutation-proof.log', success=False)
    if not all(token in failure for token in
               ('SOME PROOFS FAIL', 'expected', 'observed', 'Location: Laws.candidate_indices')):
        raise RuntimeError('Identity-losing mutation failed outside the candidate pair identity law')
    verdict(command, proof, environment, evidence / 'restored-proof.log')
    (evidence / 'result.json').write_text(json.dumps({
        'sources': {p.relative_to(original).as_posix(): digest(p) for p in original.rglob('*.bend')},
        'composition_laws_kernel_checked': True,
        'observations_agree': True,
        'identity_losing_mutation_rejected': True,
        'mathematical_correspondence': 'DPGraph.BendComposition',
        'cross_language_equivalence_proved': False,
    }, indent=2) + '\n')
    print('Bend composition laws, Lean comparison and identity-losing mutation passed.', flush=True)
