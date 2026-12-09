"""Check full-map pushout universality and a well-typed mediator mutation."""

import json
import re
import shutil

from runtime import ROOT, digest
from support import run, verdict
from semantic_equality import observations


LAWS = (
    'candidate_left_factor_at',
    'candidate_left_factor',
    'candidate_right_factor',
    'candidate_unique',
    'carrier_descend',
    'preservation_factor_transport',
    'preservation_image',
    'lift_preserves',
    'lift_from_mediation',
    'lift_build',
    'lift_for_cocone',
    'lift_left_factor',
    'lift_right_factor',
    'lift_unique',
    'identity_right_factor',
    'identity_unique',
    'identity_mediation',
    'identity_universal',
    'fixture_universal',
    'fixture_mediated',
    'fixture_input_hom',
    'fixture_left_declaration',
    'fixture_right_declaration',
    'fixture_bad_rejected',
    'fixture_missing_right_rejected',
    'fixture_edge_noninjective',
    'observations',
)


# [itest->req~dpgraph-pushout-universal~1]
# [itest->req~dpgraph-pushout-data~1]
# [itest->req~dpgraph-morphisms~1]
# [itest->req~formula-translation~1]
def check_pushout_universal(command, environment, out):
    evidence = out / 'pushout-universal'
    evidence.mkdir()
    original = out / 'original/DPGraph'
    directory = original / 'pushoutuniversal'
    proof = directory / 'PROOF.bend'
    declared = set(re.findall(r'^law ([A-Za-z_][A-Za-z_0-9]*):',
                              (directory / 'LAWS.bend').read_text(), re.MULTILINE))
    if declared != set(LAWS):
        raise RuntimeError('Pushout universal law declarations differ from the checked inventory')
    verdict(command, proof, environment, evidence / 'proof.log')
    book = evidence / 'proof.bendtt'
    run([*command, str(proof), '-o', str(book)], directory, environment, evidence / 'elaboration.log')
    exported = book.read_text()
    for name in LAWS:
        if not re.search(r'^LAWS_3a_' + name.replace('_', '__') + r' :', exported, re.MULTILINE):
            raise RuntimeError(f'Pushout universal law absent from kernel input: {name}')
    direct = run([environment['BENDTT'], str(book)], evidence, environment, evidence / 'direct.log')
    if direct.strip() != 'ALL PROOFS CHECK':
        raise RuntimeError('Missing direct pushout universal kernel verdict')

    bend = observations(command, environment, directory, evidence / 'bend.log')
    lean = json.loads(run(['lake', 'env', 'lean', '--run', 'tests/bend_pushout_universal_comparison.lean'],
                          ROOT, environment, evidence / 'lean.log'))
    if bend != lean or bend != [3, 3, 0, 5]:
        raise RuntimeError('Bend, Lean and specified pushout universal observations disagree')

    mutant = evidence / 'mutant/DPGraph'
    shutil.copytree(original, mutant)
    fixture = mutant / 'pushoutuniversal/Candidate.bend'
    source = fixture.read_text()
    before = '      3n+n\n'
    if source.count(before) != 1:
        raise RuntimeError('Missing unique mediator mutation site')
    fixture.write_text(source.replace(before, '      4n+n\n'))
    for path in original.rglob('*.bend'):
        relative = path.relative_to(original)
        if relative.as_posix() != 'pushoutuniversal/Candidate.bend' and digest(mutant / relative) != digest(path):
            raise RuntimeError(f'Mediator mutation changed {relative}')
    verdict(command, fixture, environment, evidence / 'mutant-code.log')
    verdict(command, fixture.parent / 'Fixture.bend', environment, evidence / 'mutant-fixture.log')
    if observations(command, environment, fixture.parent, evidence / 'mutant-observations.log') != [4, 3, 0, 5]:
        raise RuntimeError('Mutation did not change the actual isolated-vertex action')
    failure = run([*command, str(fixture.parent / 'PROOF.bend'), '--verdict'], fixture.parent, environment,
                  evidence / 'mutation-proof.log', success=False)
    if not all(token in failure for token in
               ('SOME PROOFS FAIL', 'expected', 'observed', 'Location: Laws.candidate_left_factor_at')):
        raise RuntimeError('Mediator mutation failed outside the fixed full-map factorization law')
    verdict(command, proof, environment, evidence / 'restored-proof.log')
    (evidence / 'result.json').write_text(json.dumps({
        'sources': {p.relative_to(original).as_posix(): digest(p) for p in original.rglob('*.bend')},
        'pushout_universal_laws_kernel_checked': True,
        'observations_agree': True,
        'isolated_vertex_mutation_rejected': True,
        'mathematical_correspondence': 'DPGraph.BendPushoutUniversal',
        'cross_language_equivalence_proved': False,
    }, indent=2) + '\n')
    print('Bend pushout-universal laws, Lean comparison and mediator mutation passed.', flush=True)
