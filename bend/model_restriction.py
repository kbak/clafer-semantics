"""Check whole-model restriction and a well-typed reversed-precomposition mutant."""

import json
import re
import shutil

from runtime import ROOT, digest
from support import run, verdict
from semantic_equality import observations


LAWS = (
    'model_holds', 'model_refl', 'model_sym', 'model_trans',
    'certificate_independent', 'isModel_reduct', 'reduct_map', 'reduct_id',
    'reduct_comp', 'reduct_cong', 'interpreted_model', 'interpretation_respects',
    'identity_fails', 'bare_graph_map_fails', 'reflection_fails', 'empty_inclusion',
    'candidate_restriction', 'observations', 'infinite_vertices', 'explicit_composition',
    'explicit_identity', 'empty_model',
)


# [itest->req~dpgraph-interpretation~1]
# [itest->req~dpgraph-model-reduct~1]
# [itest->req~dpgraph-semantics-examples~1]
def check_model_restriction(command, environment, out):
    evidence = out / 'model-restriction'
    evidence.mkdir()
    original = out / 'original/DPGraph'
    directory = original / 'restriction'
    proof = directory / 'PROOF.bend'
    verdict(command, proof, environment, evidence / 'proof.log')
    book = evidence / 'proof.bendtt'
    run([*command, str(proof), '-o', str(book)], directory, environment, evidence / 'elaboration.log')
    exported = book.read_text()
    for name in LAWS:
        if not re.search(r'^LAWS_3a_' + name.replace('_', '__') + r' :', exported, re.MULTILINE):
            raise RuntimeError(f'Model restriction law absent from kernel input: {name}')
    direct = run([environment['BENDTT'], str(book)], evidence, environment, evidence / 'direct.log')
    if direct.strip() != 'ALL PROOFS CHECK':
        raise RuntimeError('Missing direct model restriction kernel verdict')

    bend = observations(command, environment, directory, evidence / 'bend.log')
    lean = json.loads(run(['lake', 'env', 'lean', '--run', 'tests/bend_restriction_comparison.lean'],
                          ROOT, environment, evidence / 'lean.log'))
    if bend != lean or bend != [1, 1, 2, 1, 1, 0, 5]:
        raise RuntimeError('Bend, Lean and specified restriction observations disagree')

    mutant = evidence / 'mutant/DPGraph'
    shutil.copytree(original, mutant)
    fixture = mutant / 'restriction/Fixture.bend'
    source = fixture.read_text()
    before = '  restricted_map(restricted_model())'
    if source.count(before) != 1:
        raise RuntimeError('Missing unique restriction observation mutation site')
    fixture.write_text(source.replace(before, '  reversed_candidate()'))
    for path in original.rglob('*.bend'):
        relative = path.relative_to(original)
        if relative.as_posix() != 'restriction/Fixture.bend' and digest(mutant / relative) != digest(path):
            raise RuntimeError(f'Restriction mutation changed {relative}')
    verdict(command, fixture, environment, evidence / 'mutant-code.log')
    if observations(command, environment, fixture.parent, evidence / 'mutant-observations.log') != [0, 0, 2, 1, 1, 0, 5]:
        raise RuntimeError('Mutation did not reverse the supplied precomposition')
    failure = run([*command, str(fixture.parent / 'PROOF.bend'), '--verdict'], fixture.parent, environment,
                  evidence / 'mutation-proof.log', success=False)
    if not all(token in failure for token in
               ('SOME PROOFS FAIL', 'expected', 'observed', 'Location: Laws.candidate_restriction')):
        raise RuntimeError('Restriction mutation failed outside the candidate-map law')
    verdict(command, proof, environment, evidence / 'restored-proof.log')
    (evidence / 'result.json').write_text(json.dumps({
        'sources': {p.relative_to(original).as_posix(): digest(p) for p in original.rglob('*.bend')},
        'model_laws_kernel_checked': True,
        'observations_agree': True,
        'reversed_precomposition_mutation_rejected': True,
        'mathematical_correspondence': 'DPGraph.BendRestriction',
        'cross_language_equivalence_proved': False,
    }, indent=2) + '\n')
    print('Bend model restriction laws, Lean comparison and reversed precomposition mutation passed.', flush=True)
