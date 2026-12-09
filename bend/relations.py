"""Check relation reduction and a witness-losing inverse mutation."""

import json
import re
import shutil

from runtime import ROOT, digest
from support import run, verdict
from semantic_equality import observations


LAWS = (
    'of_relation',
    'red_forward',
    'red_backward',
    'injective',
    'injective_respects',
    'respects_injective',
    'forward_respects',
    'inverse_forward',
    'forward_inverse',
    'of_injective',
    'to_injective',
    'forward_value',
    'preimage',
    'of_joint',
    'to_joint',
    'no_parallel',
    'no_two_paths',
    'subset_iso',
    'infinite_iso',
    'empty_relation',
    'forward_endpoints',
    'backward_endpoints',
    'infinite_indices',
    'candidate_indices',
    'observations',
    'relation_code',
)


# [itest->req~span-representation~1]
# [itest->req~span-family-correspondence~1]
# [itest->req~span-set-valuedness~1]
# [itest->req~span-relation-composition~1]
# [itest->req~span-examples~1]
def check_relations(command, environment, out):
    evidence = out / 'relations'
    evidence.mkdir()
    original = out / 'original/DPGraph'
    directory = original / 'relation'
    proof = directory / 'PROOF.bend'
    verdict(command, proof, environment, evidence / 'proof.log')
    book = evidence / 'proof.bendtt'
    run([*command, str(proof), '-o', str(book)], directory, environment, evidence / 'elaboration.log')
    exported = book.read_text()
    for name in LAWS:
        if not re.search(r'^LAWS_3a_' + name.replace('_', '__') + r' :', exported, re.MULTILINE):
            raise RuntimeError(f'Relation law absent from kernel input: {name}')
    direct = run([environment['BENDTT'], str(book)], evidence, environment, evidence / 'direct.log')
    if direct.strip() != 'ALL PROOFS CHECK':
        raise RuntimeError('Missing direct relation kernel verdict')

    bend = observations(command, environment, directory, evidence / 'bend.log')
    lean = json.loads(run(['lake', 'env', 'lean', '--run', 'tests/bend_relation_comparison.lean'],
                          ROOT, environment, evidence / 'lean.log'))
    if bend != lean or bend != [0, 1, 5, 0]:
        raise RuntimeError('Bend, Lean and specified relation observations disagree')

    mutant = evidence / 'mutant/DPGraph'
    shutil.copytree(original, mutant)
    fixture = mutant / 'relation/Fixture.bend'
    source = fixture.read_text()
    before = '  Reduction.witness(Unit,Unit,Bool,y => Unit,Paths.first(),Pair.LinkPair{Unit{},Unit{}},red)'
    if source.count(before) != 1:
        raise RuntimeError('Missing unique witness-losing mutation site')
    fixture.write_text(source.replace(before, '  False{}'))
    for path in original.rglob('*.bend'):
        relative = path.relative_to(original)
        if relative.as_posix() != 'relation/Fixture.bend' and digest(mutant / relative) != digest(path):
            raise RuntimeError(f'Witness-losing mutation changed {relative}')
    verdict(command, fixture, environment, evidence / 'mutant-code.log')
    if observations(command, environment, fixture.parent, evidence / 'mutant-observations.log') != [0, 0, 5, 0]:
        raise RuntimeError('Mutation did not lose the True witness')
    failure = run([*command, str(fixture.parent / 'PROOF.bend'), '--verdict'], fixture.parent, environment,
                  evidence / 'mutation-proof.log', success=False)
    if not all(token in failure for token in
               ('SOME PROOFS FAIL', 'expected', 'observed', 'Location: Laws.candidate_indices')):
        raise RuntimeError('Witness-losing mutation failed outside the candidate witness law')
    verdict(command, proof, environment, evidence / 'restored-proof.log')
    (evidence / 'result.json').write_text(json.dumps({
        'sources': {p.relative_to(original).as_posix(): digest(p) for p in original.rglob('*.bend')},
        'relation_laws_kernel_checked': True,
        'observations_agree': True,
        'witness_losing_mutation_rejected': True,
        'mathematical_correspondence': 'DPGraph.BendRelation',
        'cross_language_equivalence_proved': False,
    }, indent=2) + '\n')
    print('Bend relation laws, Lean comparison and witness-losing mutation passed.', flush=True)
