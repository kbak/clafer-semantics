"""Check whole-model amalgamation, exact reducts and isolated-map mutation."""

import json
import re
import shutil

from runtime import ROOT, digest
from support import run, verdict
from semantic_equality import observations


LAWS = (
    'satisfaction_image',
    'satisfaction_holds',
    'amalgamation_from_mediation',
    'amalgamation_build',
    'amalgamation_of_compatible',
    'amalgamation_left_factor',
    'amalgamation_right_factor',
    'amalgamation_unique',
    'restriction_forward',
    'restriction_left_projection',
    'restriction_right_projection',
    'roundtrip_right_inverse',
    'roundtrip_left_inverse',
    'universal',
    'bank_valid',
    'respects',
    'compatible',
    'amalgamated',
    'actual_holds',
    'wrong_model',
    'forward',
    'right_inverse',
    'left_inverse',
    'incompatible',
    'nonidentity',
    'parallel_distinct',
    'candidate_left_factor',
    'candidate_vertex',
    'candidate_edge',
    'restricted_left',
    'restricted_right',
    'observations',
)


# [itest->req~dpgraph-model-amalgamation~1]
# [itest->req~dpgraph-pushout-data~1]
# [itest->req~dpgraph-model-reduct~1]
# [itest->req~dpgraph-interpretation~1]
def check_model_amalgamation(command, environment, out):
    evidence = out / 'model-amalgamation'
    evidence.mkdir()
    original = out / 'original/DPGraph'
    directory = original / 'amalgamation'
    proof = directory / 'PROOF.bend'
    declared = set(re.findall(r'^law ([A-Za-z_][A-Za-z_0-9]*):',
                              (directory / 'LAWS.bend').read_text(), re.MULTILINE))
    if declared != set(LAWS):
        raise RuntimeError('Model amalgamation law declarations differ from the checked inventory')
    verdict(command, proof, environment, evidence / 'proof.log')
    book = evidence / 'proof.bendtt'
    run([*command, str(proof), '-o', str(book)], directory, environment, evidence / 'elaboration.log')
    exported = book.read_text()
    for name in LAWS:
        if not re.search(r'^LAWS_3a_' + name.replace('_', '__') + r' :', exported, re.MULTILINE):
            raise RuntimeError(f'Model amalgamation law absent from kernel input: {name}')
    direct = run([environment['BENDTT'], str(book)], evidence, environment, evidence / 'direct.log')
    if direct.strip() != 'ALL PROOFS CHECK':
        raise RuntimeError('Missing direct model amalgamation kernel verdict')

    bend = observations(command, environment, directory, evidence / 'bend.log')
    lean = json.loads(run(['lake', 'env', 'lean', '--run', 'tests/bend_model_amalgamation_comparison.lean'],
                          ROOT, environment, evidence / 'lean.log'))
    if bend != lean or bend != [5, 1, 0, 5, 0]:
        raise RuntimeError('Bend, Lean and specified model amalgamation observations disagree')

    mutant = evidence / 'mutant/DPGraph'
    shutil.copytree(original, mutant)
    fixture = mutant / 'amalgamation/Fixture.bend'
    source = fixture.read_text()
    before = '  amalgamated_model()\n'
    if source.count(before) != 1:
        raise RuntimeError('Missing unique mediator mutation site')
    fixture.write_text(source.replace(before, '  wrong_model()\n'))
    for path in original.rglob('*.bend'):
        relative = path.relative_to(original)
        if relative.as_posix() != 'amalgamation/Fixture.bend' and digest(mutant / relative) != digest(path):
            raise RuntimeError(f'Mediator mutation changed {relative}')
    verdict(command, fixture, environment, evidence / 'mutant-code.log')
    if observations(command, environment, fixture.parent, evidence / 'mutant-observations.log') != [0, 1, 0, 5, 0]:
        raise RuntimeError('Mutation did not change the actual isolated-vertex action')
    failure = run([*command, str(fixture.parent / 'PROOF.bend'), '--verdict'], fixture.parent, environment,
                  evidence / 'mutation-proof.log', success=False)
    if not all(token in failure for token in
               ('SOME PROOFS FAIL', 'expected', 'observed', 'Location: Laws.candidate_left_factor')):
        raise RuntimeError('Mediator mutation failed outside the fixed full-map factorization law')
    verdict(command, proof, environment, evidence / 'restored-proof.log')
    (evidence / 'result.json').write_text(json.dumps({
        'sources': {p.relative_to(original).as_posix(): digest(p) for p in original.rglob('*.bend')},
        'model_amalgamation_laws_kernel_checked': True,
        'observations_agree': True,
        'isolated_vertex_mutation_rejected': True,
        'mathematical_correspondence': 'DPGraph.BendModelAmalgamation',
        'cross_language_equivalence_proved': False,
    }, indent=2) + '\n')
    print('Bend model-amalgamation laws, Lean comparison and mediator mutation passed.', flush=True)
