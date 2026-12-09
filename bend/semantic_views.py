"""Check full binding equality, Lean observations and a typed endpoint mutation."""

import json
import re
import shutil

from runtime import ROOT, digest
from support import run, verdict
from semantic_equality import observations


LAWS = (
    'span_refl',
    'span_sym',
    'span_trans',
    'span_live',
    'span_same_head',
    'realization_image',
    'realization_preimage',
    'realization_keys_forward',
    'realization_keys_backward',
    'realization_endpoint_action',
    'arrow_refl',
    'arrow_sym',
    'arrow_trans',
    'arrow_of_equal',
    'original_endpoint_action',
    'original_realization',
    'original_valid',
    'original_original_links',
    'observation_live',
    'binding_underlying',
    'binding_realizes',
    'binding_restrict_admission',
    'binding_restrict',
    'binding_same_refl',
    'binding_same_sym',
    'binding_same_trans',
    'binding_same_of_raw',
    'binding_same_restrict',
    'candidate_endpoints',
    'candidate_equal',
    'candidate_live',
    'candidate_admitted',
    'fixture_parallel_distinct',
    'fixture_endpoint_changed',
    'fixture_original_live',
    'fixture_renamed_live',
    'fixture_relabeling',
    'fixture_relabeled_original_ids',
    'fixture_singleton_realization',
    'fixture_singleton_admitted',
    'fixture_duplicate_equal',
    'fixture_duplicate_raw_different',
    'fixture_parallel_admitted',
    'fixture_collapse_rejected',
    'fixture_missed_key_rejected',
    'fixture_arbitrary_original',
    'fixture_empty_original',
    'fixture_infinite_original',
    'isolatedfixture_shape_valid',
    'isolatedfixture_vertex_valid',
    'isolatedfixture_points_differ',
    'isolatedfixture_admitted',
    'isolatedfixture_full',
    'isolatedfixture_isolated_rejected',
    'isolatedfixture_arrows_equal',
    'isolatedfixture_duplicate_admitted',
    'isolatedfixture_duplicate_equal',
    'isolatedfixture_duplicate_raw_different',
    'observations',
)


# [itest->req~span-representation~1]
# [itest->req~setmap-semantic-graph~1]
def check_semantic_views(command, environment, out):
    evidence = out / 'semantic_views'
    evidence.mkdir()
    original = out / 'original'
    directory = original / 'DPGraph/semantic_views'
    proof = directory / 'PROOF.bend'
    declared = set(re.findall(r'^law ([A-Za-z_][A-Za-z_0-9]*):',
                              (directory / 'LAWS.bend').read_text(), re.MULTILINE))
    if declared != set(LAWS):
        raise RuntimeError('SemanticViews law declarations differ from the checked inventory')
    verdict(command, proof, environment, evidence / 'proof.log')
    book = evidence / 'proof.bendtt'
    run([*command, str(proof), '-o', str(book)], directory, environment, evidence / 'elaboration.log')
    exported = book.read_text()
    for name in LAWS:
        if not re.search(r'^LAWS_3a_' + name.replace('_', '__') + r' :', exported, re.MULTILINE):
            raise RuntimeError(f'SemanticViews law absent from kernel input: {name}')
    direct = run([environment['BENDTT'], str(book)], evidence, environment, evidence / 'direct.log')
    if direct.strip() != 'ALL PROOFS CHECK':
        raise RuntimeError('Missing direct semantic_views kernel verdict')

    bend = observations(command, environment, directory, evidence / 'bend.log', 'Comparison.bend')
    lean = json.loads(run(['lake', 'env', 'lean', '--run', 'tests/bend_semantic_views_comparison.lean'],
                          ROOT, environment, evidence / 'lean.log'))
    if bend != lean or bend != [1, 0, 1, 0, 0, 0, 0, 1]:
        raise RuntimeError('Bend, Lean and specified semantic_views observations disagree')

    mutant = evidence / 'mutant'
    shutil.copytree(original, mutant)
    fixture = mutant / 'DPGraph/semantic_views/Candidate.bend'
    source = fixture.read_text()
    before = 'def target(x: Bool) -> Bool:\n  x\n'
    if source.count(before) != 1:
        raise RuntimeError('Missing unique endpoint mutation site')
    fixture.write_text(source.replace(before, 'def target(x: Bool) -> Bool:\n  Bool.not(x)\n'))
    for path in original.rglob('*.bend'):
        relative = path.relative_to(original)
        if relative.as_posix() != 'DPGraph/semantic_views/Candidate.bend' and digest(mutant / relative) != digest(path):
            raise RuntimeError(f'SemanticViews mutation changed {relative}')
    verdict(command, fixture, environment, evidence / 'mutant-context.log')
    verdict(command, fixture.parent / 'Fixture.bend', environment, evidence / 'mutant-admission.log')
    verdict(command, fixture.parent / 'Comparison.bend', environment, evidence / 'mutant-code.log')
    if observations(command, environment, fixture.parent, evidence / 'mutant-observations.log', 'Comparison.bend') != [1, 0, 1, 0, 0, 0, 1, 0]:
        raise RuntimeError('Mutation did not change the actual designated-link endpoints')
    failure = run([*command, str(fixture.parent / 'PROOF.bend'), '--verdict'], fixture.parent, environment,
                  evidence / 'mutation-proof.log', success=False)
    if not (all(token in failure for token in ('SOME PROOFS FAIL', 'expected', 'observed'))
            and any(name in failure for name in ('candidate_endpoints', 'candidate__endpoints'))):
        raise RuntimeError('SemanticViews mutation failed outside the fixed original-identity endpoint law')
    verdict(command, proof, environment, evidence / 'restored-proof.log')
    (evidence / 'result.json').write_text(json.dumps({
        'sources': {p.relative_to(original).as_posix(): digest(p) for p in original.rglob('*.bend')},
        'semantic_views_laws_kernel_checked': True,
        'observations_agree': True,
        'endpoint_mutation_rejected': True,
        'mutant_admission_retained': True,
        'mathematical_correspondence': 'DPGraph.BendSemanticViews',
        'cross_language_equivalence_proved': False,
    }, indent=2) + '\n')
    print('Bend fixed semantic views and full binding equality, Lean comparison and endpoint mutation passed.', flush=True)
