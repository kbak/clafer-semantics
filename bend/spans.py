"""Check link-preserving spans, their Lean correspondence and a link-collapse mutant."""

import json
import re
import shutil

from runtime import ROOT, digest
from support import run, verdict
from semantic_equality import observations


LAWS = (
    'refl', 'symm', 'trans', 'certified_refl', 'red_forward', 'red_backward',
    'inverse_inverse', 'red_inverse', 'inverse_red', 'inverse_iso',
    'certified_inverse', 'inverse_map', 'function_span', 'parallel_span',
    'empty_span', 'parallel_red', 'parallel_not_singleton', 'empty_red',
    'swap', 'twice', 'candidate_roundtrip', 'candidate_endpoints',
    'infinite_head', 'observations',
)


# [itest->req~span-representation~1]
# [itest->req~span-inversion~1]
# [itest->req~span-examples~1]
def check_spans(command, environment, out):
    evidence = out / 'spans'
    evidence.mkdir()
    original = out / 'original/DPGraph'
    directory = original / 'span'
    proof = directory / 'PROOF.bend'
    verdict(command, proof, environment, evidence / 'proof.log')
    book = evidence / 'proof.bendtt'
    run([*command, str(proof), '-o', str(book)], directory, environment, evidence / 'elaboration.log')
    exported = book.read_text()
    for name in LAWS:
        if not re.search(r'^LAWS_3a_' + name.replace('_', '__') + r' :', exported, re.MULTILINE):
            raise RuntimeError(f'Span law absent from kernel input: {name}')
    direct = run([environment['BENDTT'], str(book)], evidence, environment, evidence / 'direct.log')
    if direct.strip() != 'ALL PROOFS CHECK':
        raise RuntimeError('Missing direct span kernel verdict')

    bend = observations(command, environment, directory, evidence / 'bend.log')
    lean = json.loads(run(['lake', 'env', 'lean', '--run', 'tests/bend_span_comparison.lean'],
                          ROOT, environment, evidence / 'lean.log'))
    if bend != lean or bend != [1, 0, 1, 1, 5]:
        raise RuntimeError('Bend, Lean and specified span observations disagree')

    mutant = evidence / 'mutant/DPGraph'
    shutil.copytree(original, mutant)
    fixture = mutant / 'span/Fixture.bend'
    source = fixture.read_text()
    before = 'def candidate(x: Bool) -> Bool:\n  Bool.not(x)'
    if source.count(before) != 1:
        raise RuntimeError('Missing unique link-collapse mutation site')
    fixture.write_text(source.replace(before, 'def candidate(x: Bool) -> Bool:\n  False{}'))
    for path in original.rglob('*.bend'):
        relative = path.relative_to(original)
        if relative.as_posix() != 'span/Fixture.bend' and digest(mutant / relative) != digest(path):
            raise RuntimeError(f'Link-collapse mutation changed {relative}')
    verdict(command, fixture, environment, evidence / 'mutant-code.log')
    if observations(command, environment, fixture.parent, evidence / 'mutant-observations.log') != [0, 0, 1, 1, 5]:
        raise RuntimeError('Mutation did not collapse the supplied parallel links')
    failure = run([*command, str(fixture.parent / 'PROOF.bend'), '--verdict'], fixture.parent, environment,
                  evidence / 'mutation-proof.log', success=False)
    if not all(token in failure for token in
               ('SOME PROOFS FAIL', 'expected', 'observed', 'Location: Laws.candidate_roundtrip')):
        raise RuntimeError('Link-collapse mutation failed outside the candidate inverse law')
    verdict(command, proof, environment, evidence / 'restored-proof.log')
    (evidence / 'result.json').write_text(json.dumps({
        'sources': {p.relative_to(original).as_posix(): digest(p) for p in original.rglob('*.bend')},
        'span_laws_kernel_checked': True,
        'observations_agree': True,
        'parallel_link_collapse_mutation_rejected': True,
        'mathematical_correspondence': 'DPGraph.BendSpan',
        'cross_language_equivalence_proved': False,
    }, indent=2) + '\n')
    print('Bend span laws, Lean comparison and parallel-link collapse mutation passed.', flush=True)
