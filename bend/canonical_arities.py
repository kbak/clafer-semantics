"""Check canonical arity discipline and a typed occurrence-collapse mutation."""

import json
import re
import shutil

from runtime import ROOT, digest
from support import run, verdict
from semantic_equality import observations


LAWS = (
    'context_valid',
    'packet_vertex_exact',
    'packet_edge_exact',
    'packet_full_map_same',
    'occurrence_coherent',
    'occurrence_injective',
    'occurrence_backward_index',
    'occurrence_roundtrip',
    'occurrence_target_action',
    'fiber_span_exact',
    'fiber_unpack_pack',
    'fiber_pack_unpack',
    'fiber_unpack_pack_box',
    'fiber_pack_unpack_box',
    'fiber_occurrence',
    'fiber_coherent',
    'fiber_injective',
    'fiber_backward_index',
    'fiber_roundtrip',
    'fiber_target_action',
    'structural_classes',
    'structural_maps',
    'structural_symbols',
    'structural_sources',
    'structural_targets',
    'structural_admitted',
    'descriptor_selected',
    'descriptor_backward',
    'descriptor_injective',
    'descriptor_coherent',
    'formulaproof_forward',
    'formulaproof_predicate',
    'formulaproof_valid',
    'formulaproof_observed',
    'construct_discipline',
    'construct_selected_meaning',
    'construct_full_meaning',
    'fiberdescription_represented',
    'fiberdescription_missing_rejected',
    'fibercontext_unique',
    'fibercontext_transport',
    'fibermeaning_introduce',
    'fibermeaning_transport',
    'fibermeaning_selected_witness',
    'fixture_discipline',
    'fixture_formula',
    'fixture_recovered_exact',
    'fixture_repeated_targets',
    'fixture_isolated_discipline',
    'fixture_isolated_exact',
    'fixture_isolated_empty',
    'fixture_zero_complete',
    'fixture_original_keys_distinct',
    'fixture_collapsed_not_injective',
    'fixture_wrong_target_rejected',
    'fixture_missing_candidate_rejected',
    'fixture_missing_index_rejected',
    'indexlaw_candidate_injective',
    'indexlaw_candidate_coherent',
    'indexlaw_candidate_action',
    'observations',
)


# [itest->req~formalcd-metamodel-realization~1]
# [itest->req~formalcd-realization-boundaries~1]
# [itest->req~formalcd-formula-identity~1]
# [itest->req~formalcd-metamodel-disciplines~1]
def check_canonical_arities(command, environment, out):
    evidence = out / 'canonical_arities'
    evidence.mkdir()
    original = out / 'original'
    directory = original / 'FormalCD/canonical_arities'
    proof = directory / 'PROOF.bend'
    declared = set(re.findall(r'^law ([A-Za-z_][A-Za-z_0-9]*):',
                              (directory / 'LAWS.bend').read_text(), re.MULTILINE))
    if declared != set(LAWS):
        raise RuntimeError('CanonicalArities law declarations differ from the checked inventory')
    verdict(command, proof, environment, evidence / 'proof.log')
    book = evidence / 'proof.bendtt'
    run([*command, str(proof), '-o', str(book)], directory, environment, evidence / 'elaboration.log')
    exported = book.read_text()
    for name in LAWS:
        if not re.search(r'^LAWS_3a_' + name.replace('_', '__') + r' :', exported, re.MULTILINE):
            raise RuntimeError(f'CanonicalArities law absent from kernel input: {name}')
    direct = run([environment['BENDTT'], str(book)], evidence, environment, evidence / 'direct.log')
    if direct.strip() != 'ALL PROOFS CHECK':
        raise RuntimeError('Missing direct canonical_arities kernel verdict')

    bend = observations(command, environment, directory, evidence / 'bend.log', 'Comparison.bend')
    lean = json.loads(run(['lake', 'env', 'lean', '--run', 'tests/bend_canonical_arities_comparison.lean'],
                          ROOT, environment, evidence / 'lean.log'))
    if bend != lean or bend != [0, 1, 0, 0, 0, 1, 0, 0, 0, 1]:
        raise RuntimeError('Bend, Lean and specified canonical_arities observations disagree')

    mutant = evidence / 'mutant'
    shutil.copytree(original, mutant)
    fixture = mutant / 'FormalCD/canonical_arities/Candidate.bend'
    source = fixture.read_text()
    before = 'def occurrence(i: Vertex.Box<Bool>) -> Vertex.Box<Bool>:\n  i\n'
    if source.count(before) != 1:
        raise RuntimeError('Missing unique occurrence-index mutation site')
    fixture.write_text(source.replace(before, before.replace('\n  i\n', '\n  Vertex.Box{False{}}\n')))
    for path in original.rglob('*.bend'):
        relative = path.relative_to(original)
        if relative.as_posix() != 'FormalCD/canonical_arities/Candidate.bend' and digest(mutant / relative) != digest(path):
            raise RuntimeError(f'CanonicalArities mutation changed {relative}')
    verdict(command, fixture, environment, evidence / 'mutant-context.log')
    verdict(command, fixture.parent / 'Comparison.bend', environment, evidence / 'mutant-code.log')
    if observations(command, environment, fixture.parent, evidence / 'mutant-observations.log', 'Comparison.bend') != [0, 0, 0, 0, 0, 1, 0, 0, 0, 1]:
        raise RuntimeError('Mutation did not change the actual occurrence indices')
    failure = run([*command, str(fixture.parent / 'PROOF.bend'), '--verdict'], fixture.parent, environment,
                  evidence / 'mutation-proof.log', success=False)
    if not all(token in failure for token in
               ('SOME PROOFS FAIL', 'expected', 'observed', 'candidate_injective')):
        raise RuntimeError('CanonicalArities mutation failed outside the fixed occurrence-injectivity law')
    verdict(command, proof, environment, evidence / 'restored-proof.log')
    (evidence / 'result.json').write_text(json.dumps({
        'sources': {p.relative_to(original).as_posix(): digest(p) for p in original.rglob('*.bend')},
        'canonical_arities_laws_kernel_checked': True,
        'observations_agree': True,
        'occurrence_index_mutation_rejected': True,
        'mathematical_correspondence': 'FormalCD.BendCanonicalArities',
        'cross_language_equivalence_proved': False,
    }, indent=2) + '\n')
    print('Bend canonical arity discipline, Lean comparison and occurrence-index mutation passed.', flush=True)
