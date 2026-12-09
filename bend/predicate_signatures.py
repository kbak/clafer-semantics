"""Check predicate arities, full bindings and common-target orientation."""

import json
import re
import shutil

from runtime import ROOT, digest
from support import run, verdict
from semantic_equality import observations


LAWS = (
    'fan_in_source',
    'fan_in_target',
    'fan_out_source',
    'fan_out_target',
    'unary_source',
    'unary_target',
    'opposite_false_source',
    'opposite_false_target',
    'opposite_true_source',
    'opposite_true_target',
    'triangle_first_source',
    'triangle_first_target',
    'triangle_second_source',
    'triangle_second_target',
    'triangle_direct_source',
    'triangle_direct_target',
    'set_valued_arity',
    'total_arity',
    'single_valued_arity',
    'inclusion_arity',
    'target_multiplicity_arity',
    'source_multiplicity_arity',
    'inverse_arity',
    'commutation_arity',
    'key_family_arity',
    'cover_arity',
    'disjoint_arity',
    'index_value_zero',
    'index_value_next',
    'arity_shape_valid',
    'arity_signature',
    'arity_zero_vertex',
    'binding_vertex',
    'binding_edge',
    'binding_same_vertices',
    'binding_same_edges',
    'binding_same_from_actions',
    'binding_compose',
    'binding_compose_actions',
    'binding_endpoints',
    'binding_declared',
    'binding_preserves',
    'binding_formula_binding',
    'binding_translate_symbol',
    'fixture_bound_graph_valid',
    'fixture_bound_binding',
    'fixture_cover_binding',
    'fixture_disjoint_binding',
    'fixture_repeated_graph_valid',
    'fixture_repeated_binding',
    'fixture_zero_graph_valid',
    'fixture_zero_in_binding',
    'fixture_zero_out_binding',
    'fixture_isolated_distinct',
    'bound_first_source',
    'bound_first_target',
    'bound_second_source',
    'bound_second_target',
    'repeated_edge',
    'zero_center',
    'observations',
)


# [itest->req~predicate-arities~1]
# [itest->req~dpgraph-core~1]
# [itest->req~predicate-examples~1]
def check_predicate_signatures(command, environment, out):
    evidence = out / 'predicate-signatures'
    evidence.mkdir()
    original = out / 'original/DPGraph'
    directory = original / 'signature'
    proof = directory / 'PROOF.bend'
    declared = set(re.findall(r'^law ([A-Za-z_][A-Za-z_0-9]*):',
                              (directory / 'LAWS.bend').read_text(), re.MULTILINE))
    if declared != set(LAWS):
        raise RuntimeError('Predicate signature law declarations differ from the checked inventory')
    verdict(command, proof, environment, evidence / 'proof.log')
    book = evidence / 'proof.bendtt'
    run([*command, str(proof), '-o', str(book)], directory, environment, evidence / 'elaboration.log')
    exported = book.read_text()
    for name in LAWS:
        if not re.search(r'^LAWS_3a_' + name.replace('_', '__') + r' :', exported, re.MULTILINE):
            raise RuntimeError(f'Predicate signature law absent from kernel input: {name}')
    direct = run([environment['BENDTT'], str(book)], evidence, environment, evidence / 'direct.log')
    if direct.strip() != 'ALL PROOFS CHECK':
        raise RuntimeError('Missing direct predicate signature kernel verdict')

    bend = observations(command, environment, directory, evidence / 'bend.log')
    lean = json.loads(run(['lake', 'env', 'lean', '--run', 'tests/bend_predicate_signature_comparison.lean'],
                          ROOT, environment, evidence / 'lean.log'))
    if bend != lean or bend != [0, 2, 1, 2, 0, 0, 0, 1, 0, 1, 2, 0, 2, 2, 3, 2, 4, 2, 5, 6, 7, 8, 9, 0, 0, 0, 9, 0, 1, 10, 0, 0, 0, 10, 0, 1, 9, 3, 0, 1]:
        raise RuntimeError('Bend, Lean and specified predicate signature observations disagree')

    mutant = evidence / 'mutant/DPGraph'
    shutil.copytree(original, mutant)
    arity = mutant / 'signature/Arity.bend'
    source = arity.read_text()
    before = 'def fan_in_direction() -> Direction:\n  Inward{}'
    if source.count(before) != 1:
        raise RuntimeError('Missing unique common-target orientation mutation site')
    arity.write_text(source.replace(before, 'def fan_in_direction() -> Direction:\n  Outward{}'))
    for path in original.rglob('*.bend'):
        relative = path.relative_to(original)
        if relative.as_posix() != 'signature/Arity.bend' and digest(mutant / relative) != digest(path):
            raise RuntimeError(f'Orientation mutation changed {relative}')
    fixture = mutant / 'signature/Fixture.bend'
    verdict(command, fixture, environment, evidence / 'mutant-code.log')
    expected_mutant = [2, 0, 2, 1, 0, 0, 0, 1, 0, 1, 2, 0, 2, 2, 3, 2, 4, 2, 5, 6, 7, 8, 9, 0, 0, 0, 9, 0, 1, 10, 0, 0, 0, 10, 0, 1, 9, 3, 0, 1]
    if observations(command, environment, fixture.parent, evidence / 'mutant-observations.log') != expected_mutant:
        raise RuntimeError('Mutation did not reverse the actual bound endpoints')
    failure = run([*command, str(fixture.parent / 'PROOF.bend'), '--verdict'], fixture.parent, environment,
                  evidence / 'mutation-proof.log', success=False)
    if not all(token in failure for token in
               ('SOME PROOFS FAIL', 'expected', 'observed', 'Location: Laws.fan_in_source')):
        raise RuntimeError('Orientation mutation failed outside the fixed common-target endpoint law')
    verdict(command, proof, environment, evidence / 'restored-proof.log')
    (evidence / 'result.json').write_text(json.dumps({
        'sources': {p.relative_to(original).as_posix(): digest(p) for p in original.rglob('*.bend')},
        'predicate_signature_laws_kernel_checked': True,
        'observations_agree': True,
        'orientation_mutation_rejected': True,
        'mathematical_correspondence': 'DPGraph.BendPredicateSignature',
        'cross_language_equivalence_proved': False,
    }, indent=2) + '\n')
    print('Bend predicate arity laws, full bindings, Lean comparison and orientation mutation passed.', flush=True)
