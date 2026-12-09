"""Check used referents, exact declaration images and parallel-arrow mutation."""

import json
import re
import shutil

from runtime import ROOT, digest
from support import run, verdict
from semantic_equality import observations


LAWS = (
    'image_eq_forward',
    'image_eq_backward',
    'image_surjective',
    'representative_independence',
    'full_label',
    'used_endpoint_totality',
    'vertex_surjection',
    'arrow_surjection',
    'declaration_image',
    'declaration_hom',
    'model_reflection',
    'candidate_exact',
    'shared_referent',
    'parallel_distinct',
    'inconsistent_rejected',
    'infinite_vertex_preimage',
    'used_arrow_preimage',
    'repeated_declarations',
    'translated_collision',
    'reflected_model',
    'restricted_model',
    'extra_obligation_preserving',
    'extra_obligation_rejected',
    'observations',
)


# [itest->req~dpgraph-referent-image~1]
# [itest->req~dpgraph-declaration-image~1]
def check_referent_image(command, environment, out):
    evidence = out / 'referent-image'
    evidence.mkdir()
    original = out / 'original/DPGraph'
    directory = original / 'referent'
    proof = directory / 'PROOF.bend'
    declared = set(re.findall(r'^law ([A-Za-z_][A-Za-z_0-9]*):',
                              (directory / 'LAWS.bend').read_text(), re.MULTILINE))
    if declared != set(LAWS):
        raise RuntimeError('Referent image law declarations differ from the checked inventory')
    verdict(command, proof, environment, evidence / 'proof.log')
    book = evidence / 'proof.bendtt'
    run([*command, str(proof), '-o', str(book)], directory, environment, evidence / 'elaboration.log')
    exported = book.read_text()
    for name in LAWS:
        if not re.search(r'^LAWS_3a_' + name.replace('_', '__') + r' :', exported, re.MULTILINE):
            raise RuntimeError(f'Referent image law absent from kernel input: {name}')
    direct = run([environment['BENDTT'], str(book)], evidence, environment, evidence / 'direct.log')
    if direct.strip() != 'ALL PROOFS CHECK':
        raise RuntimeError('Missing direct referent image kernel verdict')

    bend = observations(command, environment, directory, evidence / 'bend.log', filename='Models.bend')
    lean = json.loads(run(['lake', 'env', 'lean', '--run', 'tests/bend_referent_image_comparison.lean'],
                          ROOT, environment, evidence / 'lean.log'))
    if bend != lean or bend != [5, 0, 1, 1, 0, 1, 5, 5]:
        raise RuntimeError('Bend, Lean and specified referent image observations disagree')

    mutant = evidence / 'mutant/DPGraph'
    shutil.copytree(original, mutant)
    fixture = mutant / 'referent/Fixture.bend'
    source = fixture.read_text()
    before = 'def candidate_key(b: Bool) -> Bool:\n  b\n'
    if source.count(before) != 1:
        raise RuntimeError('Missing unique referent mutation site')
    fixture.write_text(source.replace(before, 'def candidate_key(b: Bool) -> Bool:\n  False{}\n'))
    for path in original.rglob('*.bend'):
        relative = path.relative_to(original)
        if relative.as_posix() != 'referent/Fixture.bend' and digest(mutant / relative) != digest(path):
            raise RuntimeError(f'Referent mutation changed {relative}')
    verdict(command, fixture, environment, evidence / 'mutant-code.log')
    if observations(command, environment, fixture.parent, evidence / 'mutant-observations.log', filename='Models.bend') != [5, 0, 0, 0, 0, 1, 5, 5]:
        raise RuntimeError('Mutation did not change the actual parallel-arrow identity')
    failure = run([*command, str(fixture.parent / 'PROOF.bend'), '--verdict'], fixture.parent, environment,
                  evidence / 'mutation-proof.log', success=False)
    if not all(token in failure for token in
               ('SOME PROOFS FAIL', 'expected', 'observed', 'Location: Laws.candidate_exact')):
        raise RuntimeError('Referent mutation failed outside the fixed original-referent law')
    verdict(command, proof, environment, evidence / 'restored-proof.log')
    (evidence / 'result.json').write_text(json.dumps({
        'sources': {p.relative_to(original).as_posix(): digest(p) for p in original.rglob('*.bend')},
        'referent_image_laws_kernel_checked': True,
        'observations_agree': True,
        'parallel_referent_mutation_rejected': True,
        'mathematical_correspondence': 'DPGraph.BendReferentImage',
        'cross_language_equivalence_proved': False,
    }, indent=2) + '\n')
    print('Bend referent-image laws, Lean comparison and referent mutation passed.', flush=True)
