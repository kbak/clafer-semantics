"""Replay generic graph laws and compare full binding observations."""

import itertools
import json
import re
import shutil

from runtime import HERE, ROOT, digest
from support import run, verdict


LAWS = (
    "identity_left", "identity_right", "translate_id",
    "identity_left_vertex", "identity_left_edge", "identity_right_vertex",
    "identity_right_edge", "compose_assoc", "translate_comp",
    "satisfies_translate_forward", "satisfies_translate_backward",
    "parallel_arrows", "isolated_vertex", "noninjective_vertices", "satisfies_witness",
)


def evaluate(command, directory, environment, cases, log):
    calls = [f"Examples.observations({'True{}' if c['collapse'] else 'False{}'}, "
             f"{c['vshift']}n, {c['eshift']}n)" for c in cases]
    source = directory / "evaluate.bend"
    source.write_text('import Base\nimport ./Examples.bend as Examples\n\n'
                      'def main() -> List<&2,List<&2,Nat>>:\n  [' +
                      ',\n   '.join(calls) + ']\n')
    output = run([*command, str(source)], directory, environment, log).strip()
    if not re.fullmatch(r"\[\[\d+n(?:, \d+n)*\](?:, \[\d+n(?:, \d+n)*\])*\]", output):
        raise RuntimeError("Unexpected graph observation representation")
    rows = json.loads(re.sub(r"(\d+)n", r"\1", output))
    if len(rows) != len(cases) or any(len(row) != 6 for row in rows):
        raise RuntimeError("Missing full binding observations")
    return rows


def expected(case, mutated=False):
    c, v, e = case['collapse'], case['vshift'], case['eshift']
    vertices = [0, 0, 0] if c else [2 * (i + v) for i in range(3)]
    edges = [e + 5, e + (5 if mutated else 6)]
    accepted = int(vertices[2] == 4 and edges[1] == 6)
    return vertices + edges + [accepted]


# [itest->req~dpgraph-core~1]
# [itest->req~formula-translation~1]
# [itest->req~dpgraph-interpretation~1]
def check_foundation(command, environment, out):
    evidence = out / 'foundation'
    evidence.mkdir()
    original = out / 'original' / 'DPGraph'
    verdict(command, original / 'PROOF.bend', environment, evidence / 'proof.log')
    run([*command, str(original / 'PROOF.bend'), '-o', str(evidence / 'proof.bendtt')],
        original, environment, evidence / 'elaboration.log')
    elaborated = (evidence / 'proof.bendtt').read_text()
    for law in LAWS:
        if not re.search(r'^LAWS_3a_' + law.replace('_', '__') + r' :', elaborated, re.MULTILINE):
            raise RuntimeError(f'Graph foundation law absent from kernel input: {law}')
    cases = [dict(collapse=c, vshift=v, eshift=e)
             for c, v, e in itertools.product((False, True), (0, 1, 3), (0, 1, 2))]
    fixtures = evidence / 'candidates.json'
    fixtures.write_text(json.dumps(cases) + '\n')
    bend = evaluate(command, original, environment, cases, evidence / 'bend.log')
    lean = json.loads(run(['lake', 'env', 'lean', '--run',
        'tests/bend_foundation_comparison.lean', str(fixtures)], ROOT, environment, evidence / 'lean.log'))
    if bend != lean or bend != [expected(case) for case in cases]:
        raise RuntimeError('Bend, Lean and independent full binding observations disagree')
    mutant = evidence / 'mutant'
    shutil.copytree(original, mutant)
    implementation = mutant / 'Fixture.bend'
    text = implementation.read_text()
    before = '  Nat.add(label,shift)'
    if text.count(before) != 1:
        raise RuntimeError('Missing unique parallel-arrow mutation site')
    implementation.write_text(text.replace(before, '  shift'))
    for source in (HERE / 'DPGraph').glob('*.bend'):
        if source.name != 'Fixture.bend' and digest(mutant / source.name) != digest(original / source.name):
            raise RuntimeError(f'Mutation changed {source.name}')
    verdict(command, mutant / 'Examples.bend', environment, evidence / 'mutant-code.log')
    bad = evaluate(command, mutant, environment, cases, evidence / 'mutant-observations.log')
    if bad != [expected(case, mutated=True) for case in cases]:
        raise RuntimeError('Mutation is not the intended loss of parallel-arrow identity')
    witness = cases.index(dict(collapse=False, vshift=0, eshift=0))
    if bend[witness] != [0, 2, 4, 5, 6, 1] or bad[witness] != [0, 2, 4, 5, 5, 0]:
        raise RuntimeError('Parallel-arrow mutation missed its concrete witness')
    failure = run([*command, str(mutant / 'PROOF.bend'), '--verdict'], mutant, environment,
                  evidence / 'mutation-proof.log', success=False)
    if not all(token in failure for token in
               ('SOME PROOFS FAIL', 'expected', 'observed', 'Location: Laws.parallel_arrows')):
        raise RuntimeError('Mutation failed outside the concrete parallel-arrow obligation')
    verdict(command, original / 'PROOF.bend', environment, evidence / 'restored-proof.log')
    (evidence / 'result.json').write_text(json.dumps({
        'toolchain': json.loads((HERE / 'toolchain.json').read_text()),
        'sources': {p.name: digest(p) for p in (HERE / 'DPGraph').glob('*.bend')},
        'cases': len(cases), 'observations_agree': True,
        'parallel_arrow_mutation_rejected': True,
        'mutation_obligation': 'concrete parallel-arrow observation, not generic transport',
        'whole_map_identity_proved': True, 'translation_identity_proved': True,
        'cross_language_equivalence_proved': False,
        'execution': 'cpu-normalization'}, indent=2) + '\n')
    print('Bend graph laws, Lean full bindings and parallel-arrow mutation passed.', flush=True)
