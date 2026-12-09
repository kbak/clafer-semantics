"""Check declaration unions, Lean agreement and omission of the right image."""

import json
import re
import shutil

from runtime import ROOT, digest
from support import run, verdict
from semantic_equality import observations


LAWS = (
    'checker_complete',
    'checker_sound',
    'bank_extensional',
    'bank_declared',
    'bank_translate_binding',
    'bank_translate_valid',
    'union_left_member',
    'union_right_member',
    'union_extensional',
    'union_left_preserves',
    'union_right_preserves',
    'union_inl',
    'union_inr',
    'union_object',
    'cocone_lift',
    'cocone_object',
    'cocone_commutes',
    'models_restrict',
    'models_restrict_left',
    'models_restrict_right',
    'fixture_declared_left',
    'fixture_declared_right',
    'fixture_isolated_distinct',
    'fixture_square',
    'fixture_shared',
    'fixture_shared_left',
    'fixture_shared_right',
    'fixture_shared_declared_right',
    'fixture_natural_declared',
    'fixture_natural_union',
    'fixture_compatible',
    'fixture_restricted',
    'fixture_left_only_rejects',
    'fixture_different_models',
    'observations',
)


# [itest->req~dpgraph-pushout-data~1]
# [itest->req~dpgraph-morphisms~1]
# [itest->req~formula-translation~1]
# [itest->req~dpgraph-model-reduct~1]
def check_pushout_data(command, environment, out):
    evidence = out / 'pushout-data'
    evidence.mkdir()
    original = out / 'original/DPGraph'
    directory = original / 'pushout'
    proof = directory / 'PROOF.bend'
    declared = set(re.findall(r'^law ([A-Za-z_][A-Za-z_0-9]*):',
                              (directory / 'LAWS.bend').read_text(), re.MULTILINE))
    if declared != set(LAWS):
        raise RuntimeError('Declaration union law declarations differ from the checked inventory')
    verdict(command, proof, environment, evidence / 'proof.log')
    book = evidence / 'proof.bendtt'
    run([*command, str(proof), '-o', str(book)], directory, environment, evidence / 'elaboration.log')
    exported = book.read_text()
    for name in LAWS:
        if not re.search(r'^LAWS_3a_' + name.replace('_', '__') + r' :', exported, re.MULTILINE):
            raise RuntimeError(f'Declaration union law absent from kernel input: {name}')
    direct = run([environment['BENDTT'], str(book)], evidence, environment, evidence / 'direct.log')
    if direct.strip() != 'ALL PROOFS CHECK':
        raise RuntimeError('Missing direct declaration union kernel verdict')

    bend = observations(command, environment, directory, evidence / 'bend.log')
    lean = json.loads(run(['lake', 'env', 'lean', '--run', 'tests/bend_pushout_data_comparison.lean'],
                          ROOT, environment, evidence / 'lean.log'))
    if bend != lean or bend != [1, 1, 0, 1, 5]:
        raise RuntimeError('Bend, Lean and specified declaration union observations disagree')

    mutant = evidence / 'mutant/DPGraph'
    shutil.copytree(original, mutant)
    fixture = mutant / 'pushout/Candidate.bend'
    source = fixture.read_text()
    before = 'def check(+isolated: Bool) -> Bool:\n  Bool.or(Bool.not(isolated),isolated)'
    if source.count(before) != 1:
        raise RuntimeError('Missing unique right-image mutation site')
    fixture.write_text(source.replace(before, 'def check(+isolated: Bool) -> Bool:\n  Bool.not(isolated)'))
    for path in original.rglob('*.bend'):
        relative = path.relative_to(original)
        if relative.as_posix() != 'pushout/Candidate.bend' and digest(mutant / relative) != digest(path):
            raise RuntimeError(f'Right-image mutation changed {relative}')
    verdict(command, fixture, environment, evidence / 'mutant-code.log')
    verdict(command, fixture.parent / 'Fixture.bend', environment, evidence / 'mutant-fixture.log')
    if observations(command, environment, fixture.parent, evidence / 'mutant-observations.log') != [1, 0, 0, 1, 5]:
        raise RuntimeError('Mutation did not reject the right-only declaration')
    failure = run([*command, str(fixture.parent / 'PROOF.bend'), '--verdict'], fixture.parent, environment,
                  evidence / 'mutation-proof.log', success=False)
    if not all(token in failure for token in
               ('SOME PROOFS FAIL', 'expected', 'observed', 'Location: Laws.checker_complete')):
        raise RuntimeError('Right-image mutation failed outside the fixed declaration-union completeness law')
    verdict(command, proof, environment, evidence / 'restored-proof.log')
    (evidence / 'result.json').write_text(json.dumps({
        'sources': {p.relative_to(original).as_posix(): digest(p) for p in original.rglob('*.bend')},
        'pushout_data_laws_kernel_checked': True,
        'observations_agree': True,
        'right_image_mutation_rejected': True,
        'mathematical_correspondence': 'DPGraph.BendPushoutData',
        'cross_language_equivalence_proved': False,
    }, indent=2) + '\n')
    print('Bend pushout-data laws, Lean comparison and right-image mutation passed.', flush=True)
