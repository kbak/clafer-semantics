"""Check inverse/commutation, Lean agreement and composite identity mutation."""

import json
import re
import shutil

from runtime import ROOT, digest
from support import run, verdict
from semantic_equality import observations


LAWS = (
    'inverse_lift',
    'inverse_valid',
    'composition_lift',
    'inverse_symmetry',
    'inverse_forward',
    'inverse_backward',
    'commutation_forward',
    'commutation_backward',
    'triangle',
    'empty_triangle',
    'infinite_triangle',
    'relabeled',
    'one_direct_rejected',
    'reductions_forward',
    'reductions_backward',
    'inverse_witness',
    'inverse_not_categorical',
    'candidate_path_reflects',
    'candidate_lift_action',
    'candidate_endpoints',
    'triangle_image',
    'observations',
)


# [itest->req~span-representation~1]
# [itest->req~span-examples~1]
# [itest->req~predicate-inverse~1]
# [itest->req~predicate-commutation~1]
# [itest->req~predicate-examples~1]
# [itest->req~span-composition~1]
def check_span_predicates(command, environment, out):
    evidence = out / 'span-predicates'
    evidence.mkdir()
    original = out / 'original/DPGraph'
    directory = original / 'pathpredicates'
    proof = directory / 'PROOF.bend'
    declared = set(re.findall(r'^law ([A-Za-z_][A-Za-z_0-9]*):',
                              (directory / 'LAWS.bend').read_text(), re.MULTILINE))
    if declared != set(LAWS):
        raise RuntimeError('Span predicate law declarations differ from the checked inventory')
    verdict(command, proof, environment, evidence / 'proof.log')
    book = evidence / 'proof.bendtt'
    run([*command, str(proof), '-o', str(book)], directory, environment, evidence / 'elaboration.log')
    exported = book.read_text()
    for name in LAWS:
        if not re.search(r'^LAWS_3a_' + name.replace('_', '__') + r' :', exported, re.MULTILINE):
            raise RuntimeError(f'Span predicate law absent from kernel input: {name}')
    direct = run([environment['BENDTT'], str(book)], evidence, environment, evidence / 'direct.log')
    if direct.strip() != 'ALL PROOFS CHECK':
        raise RuntimeError('Missing direct span predicate kernel verdict')

    bend = observations(command, environment, directory, evidence / 'bend.log')
    lean = json.loads(run(['lake', 'env', 'lean', '--run', 'tests/bend_span_predicate_comparison.lean'],
                          ROOT, environment, evidence / 'lean.log'))
    if bend != lean or bend != [1, 0, 1, 0, 1, 5]:
        raise RuntimeError('Bend, Lean and specified span predicate observations disagree')

    mutant = evidence / 'mutant/DPGraph'
    shutil.copytree(original, mutant)
    fixture = mutant / 'pathpredicates/Fixture.bend'
    source = fixture.read_text()
    before = 'def candidate(x: Bool) -> Bool:\n  Bool.not(x)'
    if source.count(before) != 1:
        raise RuntimeError('Missing unique identity-collapse mutation site')
    fixture.write_text(source.replace(before, 'def candidate(x: Bool) -> Bool:\n  False{}'))
    for path in original.rglob('*.bend'):
        relative = path.relative_to(original)
        if relative.as_posix() != 'pathpredicates/Fixture.bend' and digest(mutant / relative) != digest(path):
            raise RuntimeError(f'Identity-collapse mutation changed {relative}')
    verdict(command, fixture, environment, evidence / 'mutant-code.log')
    if observations(command, environment, fixture.parent, evidence / 'mutant-observations.log') != [0, 0, 1, 0, 1, 5]:
        raise RuntimeError('Mutation did not collapse the two distinct composite link identities')
    failure = run([*command, str(fixture.parent / 'PROOF.bend'), '--verdict'], fixture.parent, environment,
                  evidence / 'mutation-proof.log', success=False)
    if not all(token in failure for token in
               ('SOME PROOFS FAIL', 'expected', 'observed', 'Location: Laws.candidate_path_reflects')):
        raise RuntimeError('Identity-collapse mutation failed outside the fixed identity-reflection law')
    verdict(command, proof, environment, evidence / 'restored-proof.log')
    (evidence / 'result.json').write_text(json.dumps({
        'sources': {p.relative_to(original).as_posix(): digest(p) for p in original.rglob('*.bend')},
        'span_predicate_laws_kernel_checked': True,
        'observations_agree': True,
        'identity_collapse_mutation_rejected': True,
        'mathematical_correspondence': 'DPGraph.BendSpanPredicates',
        'cross_language_equivalence_proved': False,
    }, indent=2) + '\n')
    print('Bend inverse/commutation laws, Lean comparison and identity-collapse mutation passed.', flush=True)
