"""Check indexed-family correspondence and an ownership-losing map mutation."""

import json
import re
import shutil

from runtime import ROOT, digest
from support import run, verdict
from semantic_equality import observations


LAWS = (
    'span_roundtrip',
    'family_roundtrip',
    'fibers',
    'assemble',
    'assemble_families',
    'red_from_span',
    'red_to_span',
    'fiber_refl',
    'fiber_sym',
    'fiber_trans',
    'certificate_independent',
    'eval_respects',
    'dependent_sum',
    'dependent_member',
    'parallel_distinct',
    'empty_fiber',
    'nonconstant_family',
    'infinite_indices',
    'candidate_indices',
    'observations',
    'head_actions',
    'fiber_forward_action',
    'fiber_backward_action',
)


# [itest->req~span-family-correspondence~1]
# [itest->req~span-examples~1]
def check_families(command, environment, out):
    evidence = out / 'families'
    evidence.mkdir()
    original = out / 'original/DPGraph'
    directory = original / 'family'
    proof = directory / 'PROOF.bend'
    verdict(command, proof, environment, evidence / 'proof.log')
    book = evidence / 'proof.bendtt'
    run([*command, str(proof), '-o', str(book)], directory, environment, evidence / 'elaboration.log')
    exported = book.read_text()
    for name in LAWS:
        if not re.search(r'^LAWS_3a_' + name.replace('_', '__') + r' :', exported, re.MULTILINE):
            raise RuntimeError(f'Family law absent from kernel input: {name}')
    direct = run([environment['BENDTT'], str(book)], evidence, environment, evidence / 'direct.log')
    if direct.strip() != 'ALL PROOFS CHECK':
        raise RuntimeError('Missing direct family kernel verdict')

    bend = observations(command, environment, directory, evidence / 'bend.log')
    lean = json.loads(run(['lake', 'env', 'lean', '--run', 'tests/bend_family_comparison.lean'],
                          ROOT, environment, evidence / 'lean.log'))
    if bend != lean or bend != [0, 1, 0, 5, 1]:
        raise RuntimeError('Bend, Lean and specified family observations disagree')

    mutant = evidence / 'mutant/DPGraph'
    shutil.copytree(original, mutant)
    fixture = mutant / 'family/Fixture.bend'
    source = fixture.read_text()
    before = '  mapping(owned(),owned(),routed())'
    if source.count(before) != 1:
        raise RuntimeError('Missing unique ownership-losing mutation site')
    fixture.write_text(source.replace(before, '  Mapping{Fn.Code{x => False{}},x => (False{},{==})}'))
    for path in original.rglob('*.bend'):
        relative = path.relative_to(original)
        if relative.as_posix() != 'family/Fixture.bend' and digest(mutant / relative) != digest(path):
            raise RuntimeError(f'Ownership-losing mutation changed {relative}')
    verdict(command, fixture, environment, evidence / 'mutant-code.log')
    if observations(command, environment, fixture.parent, evidence / 'mutant-observations.log') != [0, 0, 0, 5, 1]:
        raise RuntimeError('Mutation did not lose the True-owned index')
    failure = run([*command, str(fixture.parent / 'PROOF.bend'), '--verdict'], fixture.parent, environment,
                  evidence / 'mutation-proof.log', success=False)
    if not all(token in failure for token in
               ('SOME PROOFS FAIL', 'expected', 'observed', 'Location: Laws.candidate_indices')):
        raise RuntimeError('Ownership-losing mutation failed outside the candidate index law')
    verdict(command, proof, environment, evidence / 'restored-proof.log')
    (evidence / 'result.json').write_text(json.dumps({
        'sources': {p.relative_to(original).as_posix(): digest(p) for p in original.rglob('*.bend')},
        'family_laws_kernel_checked': True,
        'observations_agree': True,
        'ownership_losing_mutation_rejected': True,
        'mathematical_correspondence': 'DPGraph.BendFamily',
        'cross_language_equivalence_proved': False,
    }, indent=2) + '\n')
    print('Bend family laws, Lean comparison and ownership-losing mutation passed.', flush=True)
