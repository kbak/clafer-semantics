"""Check semantic morphism equality, mathematical witnesses and false admission."""

import json
import re
import shutil

from runtime import ROOT, digest
from support import run, verdict


LAWS = (
    'hom_refl', 'hom_sym', 'hom_trans', 'hom_ext', 'proof_insensitive',
    'hom_identity_left', 'hom_identity_right', 'hom_associative',
    'hom_compose_cong', 'declaration_preserved',
    'map_refl', 'map_sym', 'map_trans', 'translation_cong',
    'translation_identity', 'translation_compose',
    'satisfaction_respects', 'satisfaction_respects_backward',
    'satisfaction_translate_forward', 'satisfaction_translate_backward',
    'noninjective_witness', 'no_missing_declaration', 'parallel_distinct',
    'parallel_equal_images', 'isolated_vertex', 'infinite_vertices',
    'equivalent_descriptions', 'same_satisfaction', 'checker_sound',
    'checker_complete', 'retain_arrow_actions', 'retain_isolated_actions',
    'certified_signature', 'certified_objects',
    'certified_respects', 'certified_respects_backward',
    'certified_translate_forward', 'certified_translate_backward',
    'finite_morphism', 'finite_composed', 'finite_translation_comp', 'finite_observations',
    'finite_no_missing',
)


def observations(command, environment, directory, log, filename='Fixture.bend'):
    output = run([*command, str(directory / filename)], directory, environment, log).strip()
    if not re.fullmatch(r'\[\d+n(?:, \d+n)*\]', output):
        raise RuntimeError('Unexpected semantic-map observation representation')
    return json.loads(re.sub(r'(\d+)n', r'\1', output))


# [itest->req~dpgraph-core~1]
# [itest->req~dpgraph-morphisms~1]
# [itest->req~dpgraph-category~1]
# [itest->req~dpgraph-examples~1]
# [itest->req~formula-translation~1]
# [itest->req~dpgraph-interpretation~1]
def check_semantic_equality(command, environment, out):
    evidence = out / 'semantic-equality'
    evidence.mkdir()
    original = out / 'original/DPGraph/semantic'
    proof = original / 'PROOF.bend'
    verdict(command, proof, environment, evidence / 'proof.log')
    book = evidence / 'proof.bendtt'
    run([*command, str(proof), '-o', str(book)], original, environment, evidence / 'elaboration.log')
    exported = book.read_text()
    for name in LAWS:
        if not re.search(r'^LAWS_3a_' + name.replace('_', '__') + r' :', exported, re.MULTILINE):
            raise RuntimeError(f'Semantic equality law absent from kernel input: {name}')
    direct = run([environment['BENDTT'], str(book)], evidence, environment, evidence / 'direct.log')
    if direct.strip() != 'ALL PROOFS CHECK':
        raise RuntimeError('Missing direct semantic equality kernel verdict')

    bend = observations(command, environment, original, evidence / 'bend.log')
    lean = json.loads(run(['lake', 'env', 'lean', '--run', 'tests/bend_morphism_comparison.lean'],
                          ROOT, environment, evidence / 'lean.log'))
    # Infinite vertex identity is proved separately. These observations exercise
    # the isolated vertex, both parallel arrows, and absent/present declarations.
    finite = observations(command, environment, original, evidence / 'finite.log', 'Finite.bend')
    if (bend != lean['infinite'] or bend != [2, 0, 0, 0, 1] or
            finite != lean['finite'] or finite != [0, 1, 2, 0, 0, 1, 1]):
        raise RuntimeError('Bend, Lean and specified morphism observations disagree')

    mutant = evidence / 'mutant'
    shutil.copytree(original, mutant)
    fixture = mutant / 'Fixture.bend'
    source = fixture.read_text()
    before = 'def accepts(present: Bool) -> Bool:\n  present'
    if source.count(before) != 1:
        raise RuntimeError('Missing unique declaration-admission mutation site')
    fixture.write_text(source.replace(before, 'def accepts(present: Bool) -> Bool:\n  True{}'))
    for path in original.glob('*.bend'):
        if path.name != 'Fixture.bend' and digest(mutant / path.name) != digest(path):
            raise RuntimeError(f'Admission mutation changed {path.name}')
    verdict(command, fixture, environment, evidence / 'mutant-code.log')
    if observations(command, environment, mutant, evidence / 'mutant-observations.log') != [2, 0, 0, 1, 1]:
        raise RuntimeError('Mutation did not admit the missing target declaration')
    failure = run([*command, str(mutant / 'PROOF.bend'), '--verdict'], mutant, environment,
                  evidence / 'mutation-proof.log', success=False)
    if not all(token in failure for token in
               ('SOME PROOFS FAIL', 'expected', 'observed', 'Location: Laws.checker_sound')):
        raise RuntimeError('Admission mutation failed outside checker soundness')
    verdict(command, proof, environment, evidence / 'restored-proof.log')
    (evidence / 'result.json').write_text(json.dumps({
        'sources': {p.name: digest(p) for p in original.glob('*.bend')},
        'semantic_laws_kernel_checked': True,
        'observations_agree': True,
        'missing_declaration_mutation_rejected': True,
        'mathematical_correspondence': 'DPGraph.BendMorphism',
        'cross_language_equivalence_proved': False,
    }, indent=2) + '\n')
    print('Bend semantic morphism laws, Lean comparison and admission mutation passed.', flush=True)
