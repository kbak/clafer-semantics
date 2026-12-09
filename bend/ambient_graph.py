"""Check full ambient graphs, Lean agreement and ambient-identity preservation."""

import json
import re
import shutil

from runtime import ROOT, digest
from support import run, verdict
from semantic_equality import observations


LAWS = (
    'vertex_valid',
    'vertex_whole_valid',
    'vertex_equal_refl',
    'vertex_equal_sym',
    'vertex_equal_trans',
    'vertex_refl',
    'vertex_symm',
    'vertex_subset_trans',
    'vertex_trans',
    'vertex_lift_unique',
    'vertex_roundtrip',
    'vertex_contains_forward',
    'vertex_transport_valid',
    'arrow_wrap_valid',
    'arrow_admit',
    'arrow_same_forward',
    'arrow_same_backward',
    'binding_shape_valid',
    'binding_underlying',
    'binding_vertex_realization',
    'binding_arrow_realization',
    'binding_realizes',
    'binding_restrict_admission',
    'binding_restrict',
    'singleton_valid',
    'alternate_valid',
    'same_singleton',
    'overlap_small',
    'overlap_whole',
    'singleton_subset',
    'distinct_extents',
    'permuted_valid',
    'permutation_extent',
    'moved_rejected',
    'empty_valid',
    'infinite_extent',
    'parallel_valid',
    'parallel_distinct',
    'map_valid',
    'admitted',
    'binding',
    'bad_rejected',
    'isolated_required',
    'candidate_preserves',
    'candidate_live',
    'isolated_observation',
    'isolated_value',
    'parallel_key',
    'infinite_image',
    'observations',
)


# [itest->req~span-representation~1]
# [itest->req~setmap-semantic-graph~1]
# [itest->req~dpgraph-core~1]
# [itest->req~predicate-examples~1]
def check_ambient_graph(command, environment, out):
    evidence = out / 'ambient-graph'
    evidence.mkdir()
    original = out / 'original/DPGraph'
    directory = original / 'ambient'
    proof = directory / 'PROOF.bend'
    declared = set(re.findall(r'^law ([A-Za-z_][A-Za-z_0-9]*):',
                              (directory / 'LAWS.bend').read_text(), re.MULTILINE))
    if declared != set(LAWS):
        raise RuntimeError('Ambient graph law declarations differ from the checked inventory')
    verdict(command, proof, environment, evidence / 'proof.log')
    book = evidence / 'proof.bendtt'
    run([*command, str(proof), '-o', str(book)], directory, environment, evidence / 'elaboration.log')
    exported = book.read_text()
    for name in LAWS:
        if not re.search(r'^LAWS_3a_' + name.replace('_', '__') + r' :', exported, re.MULTILINE):
            raise RuntimeError(f'Ambient graph law absent from kernel input: {name}')
    direct = run([environment['BENDTT'], str(book)], evidence, environment, evidence / 'direct.log')
    if direct.strip() != 'ALL PROOFS CHECK':
        raise RuntimeError('Missing direct ambient graph kernel verdict')

    bend = observations(command, environment, directory, evidence / 'bend.log')
    lean = json.loads(run(['lake', 'env', 'lean', '--run', 'tests/bend_ambient_graph_comparison.lean'],
                          ROOT, environment, evidence / 'lean.log'))
    if bend != lean or bend != [1, 0, 0, 1, 0, 1, 5]:
        raise RuntimeError('Bend, Lean and specified ambient graph observations disagree')

    mutant = evidence / 'mutant/DPGraph'
    shutil.copytree(original, mutant)
    fixture = mutant / 'ambient/Fixture.bend'
    source = fixture.read_text()
    before = 'def candidate_bool(b: Bool) -> Bool:\n  Bool.not(b)'
    if source.count(before) != 1:
        raise RuntimeError('Missing unique ambient-identity mutation site')
    fixture.write_text(source.replace(before, 'def candidate_bool(b: Bool) -> Bool:\n  b'))
    for path in original.rglob('*.bend'):
        relative = path.relative_to(original)
        if relative.as_posix() != 'ambient/Fixture.bend' and digest(mutant / relative) != digest(path):
            raise RuntimeError(f'Ambient-identity mutation changed {relative}')
    verdict(command, fixture, environment, evidence / 'mutant-code.log')
    if observations(command, environment, fixture.parent, evidence / 'mutant-observations.log') != [0, 1, 0, 1, 0, 1, 5]:
        raise RuntimeError('Mutation did not move the actual ambient value')
    failure = run([*command, str(fixture.parent / 'PROOF.bend'), '--verdict'], fixture.parent, environment,
                  evidence / 'mutation-proof.log', success=False)
    if not all(token in failure for token in
               ('SOME PROOFS FAIL', 'expected', 'observed', 'Location: Laws.candidate_preserves')):
        raise RuntimeError('Ambient-identity mutation failed outside the fixed ambient-identity preservation law')
    verdict(command, proof, environment, evidence / 'restored-proof.log')
    (evidence / 'result.json').write_text(json.dumps({
        'sources': {p.relative_to(original).as_posix(): digest(p) for p in original.rglob('*.bend')},
        'ambient_graph_laws_kernel_checked': True,
        'observations_agree': True,
        'ambient_identity_mutation_rejected': True,
        'mathematical_correspondence': 'DPGraph.BendAmbientGraph',
        'cross_language_equivalence_proved': False,
    }, indent=2) + '\n')
    print('Bend ambient-graph laws, Lean comparison and ambient-identity mutation passed.', flush=True)
