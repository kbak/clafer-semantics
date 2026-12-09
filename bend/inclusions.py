"""Check literal inclusion, Lean agreement and ambient-identity mutation."""

import json
import re
import shutil

from runtime import ROOT, digest
from support import run, verdict
from semantic_equality import observations


LAWS = (
    'ambient_identity', 'from_standard', 'to_total', 'to_single', 'to_set',
    'to_literal', 'subset', 'identity', 'iso_forward', 'iso_backward',
    'identity_inclusion', 'literal', 'selected_valid', 'moving_rejected',
    'duplicate', 'duplicate_valid', 'distinct_rejected', 'empty',
    'proper_source_valid', 'proper_valid', 'proper',
    'checker_sound', 'checker_complete', 'infinite_target', 'observations',
)


# [itest->req~span-representation~1]
# [itest->req~span-examples~1]
# [itest->req~predicate-unary-maps~1]
# [itest->req~predicate-examples~1]
def check_inclusions(command, environment, out):
    evidence = out / 'inclusions'
    evidence.mkdir()
    original = out / 'original/DPGraph'
    directory = original / 'inclusion'
    proof = directory / 'PROOF.bend'
    declared = set(re.findall(r'^law ([A-Za-z_][A-Za-z_0-9]*):',
                              (directory / 'LAWS.bend').read_text(), re.MULTILINE))
    if declared != set(LAWS):
        raise RuntimeError('Inclusion law declarations differ from the checked inventory')
    verdict(command, proof, environment, evidence / 'proof.log')
    book = evidence / 'proof.bendtt'
    run([*command, str(proof), '-o', str(book)], directory, environment, evidence / 'elaboration.log')
    exported = book.read_text()
    for name in LAWS:
        if not re.search(r'^LAWS_3a_' + name.replace('_', '__') + r' :', exported, re.MULTILINE):
            raise RuntimeError(f'Inclusion law absent from kernel input: {name}')
    direct = run([environment['BENDTT'], str(book)], evidence, environment, evidence / 'direct.log')
    if direct.strip() != 'ALL PROOFS CHECK':
        raise RuntimeError('Missing direct inclusion kernel verdict')

    bend = observations(command, environment, directory, evidence / 'bend.log')
    lean = json.loads(run(['lake', 'env', 'lean', '--run', 'tests/bend_inclusion_comparison.lean'],
                          ROOT, environment, evidence / 'lean.log'))
    if bend != lean or bend != [1, 0, 0, 1, 5, 1, 0]:
        raise RuntimeError('Bend, Lean and specified inclusion observations disagree')

    mutant = evidence / 'mutant/DPGraph'
    shutil.copytree(original, mutant)
    fixture = mutant / 'inclusion/Fixture.bend'
    source = fixture.read_text()
    before = 'def candidate(move: Bool) -> Bool:\n  Bool.not(move)'
    if source.count(before) != 1:
        raise RuntimeError('Missing unique ambient-identity mutation site')
    fixture.write_text(source.replace(before, 'def candidate(move: Bool) -> Bool:\n  True{}'))
    for path in original.rglob('*.bend'):
        relative = path.relative_to(original)
        if relative.as_posix() != 'inclusion/Fixture.bend' and digest(mutant / relative) != digest(path):
            raise RuntimeError(f'Ambient-identity mutation changed {relative}')
    verdict(command, fixture, environment, evidence / 'mutant-code.log')
    if observations(command, environment, fixture.parent, evidence / 'mutant-observations.log') != [1, 1, 0, 1, 5, 1, 0]:
        raise RuntimeError('Mutation did not admit the moving injective permutation')
    failure = run([*command, str(fixture.parent / 'PROOF.bend'), '--verdict'], fixture.parent, environment,
                  evidence / 'mutation-proof.log', success=False)
    if not all(token in failure for token in
               ('SOME PROOFS FAIL', 'expected', 'observed', 'Location: Laws.checker_sound')):
        raise RuntimeError('Ambient-identity mutation failed outside the fixed inclusion soundness law')
    verdict(command, proof, environment, evidence / 'restored-proof.log')
    (evidence / 'result.json').write_text(json.dumps({
        'sources': {p.relative_to(original).as_posix(): digest(p) for p in original.rglob('*.bend')},
        'inclusion_laws_kernel_checked': True,
        'observations_agree': True,
        'ambient_identity_mutation_rejected': True,
        'mathematical_correspondence': 'DPGraph.BendInclusion',
        'cross_language_equivalence_proved': False,
    }, indent=2) + '\n')
    print('Bend inclusion laws, Lean comparison and ambient-identity mutation passed.', flush=True)
