"""Check the Figure 21c construction with an effective-declaration mutation."""

import json
import re
import shutil

from runtime import ROOT, digest
from support import run, verdict
from semantic_equality import observations


LAWS = (
    'candidate_args_total',
    'actual_args_total',
    'no_args_set',
    'shape_valid',
    'shape_name_valid',
    'shape_name_source_law',
    'shape_name_target_law',
    'shape_name_binding_valid',
    'shape_arity_valid',
    'shape_arity_source_law',
    'shape_arity_target_law',
    'shape_arity_binding_valid',
    'shape_star_has_sing_class',
    'vocabulary_signature',
    'vocabulary_valid',
    'vocabulary_nd_valid',
    'vocabulary_ad_valid',
    'metadata_naming',
    'metadata_live',
    'bindings_classifiers_valid',
    'bindings_predefined_valid',
    'bindings_key_valid',
    'declarations_valid',
    'declarations_indexed',
    'declarations_respects',
    'basic_inclusion',
    'basic_ordinary',
    'basic_defaults',
    'basic_well_formed',
    'basic_diagram',
    'observation_respects',
    'fixture_nodes_complete',
    'fixture_edges_complete',
    'fixture_inventory_complete',
    'fixture_actual_member',
    'fixture_reflected',
    'fixture_metadata_live',
    'fixture_nd_vertex_action',
    'fixture_nd_edge_action',
    'fixture_ad_vertex_action',
    'fixture_ad_edge_action',
    'fixture_name_distinct',
    'fixture_same_name',
    'fixture_args_bag',
    'fixture_sing_annotation',
    'observations',
)


# [itest->req~formalcd-metamodel-shape~1]
def check_metamodel_shape(command, environment, out):
    evidence = out / 'metamodel_shape'
    evidence.mkdir()
    original = out / 'original'
    directory = original / 'FormalCD/metamodel'
    proof = directory / 'PROOF.bend'
    declared = set(re.findall(r'^law ([A-Za-z_][A-Za-z_0-9]*):',
                              (directory / 'LAWS.bend').read_text(), re.MULTILINE))
    if declared != set(LAWS):
        raise RuntimeError('MetamodelShape law declarations differ from the checked inventory')
    verdict(command, proof, environment, evidence / 'proof.log')
    book = evidence / 'proof.bendtt'
    run([*command, str(proof), '-o', str(book)], directory, environment, evidence / 'elaboration.log')
    exported = book.read_text()
    for name in LAWS:
        if not re.search(r'^LAWS_3a_' + name.replace('_', '__') + r' :', exported, re.MULTILINE):
            raise RuntimeError(f'MetamodelShape law absent from kernel input: {name}')
    direct = run([environment['BENDTT'], str(book)], evidence, environment, evidence / 'direct.log')
    if direct.strip() != 'ALL PROOFS CHECK':
        raise RuntimeError('Missing direct metamodel_shape kernel verdict')

    bend = observations(command, environment, directory, evidence / 'bend.log')
    lean = json.loads(run(['lake', 'env', 'lean', '--run', 'tests/bend_metamodel_shape_comparison.lean'],
                          ROOT, environment, evidence / 'lean.log'))
    if bend != lean or bend != [11, 13, 30, 1, 12, 1, 9, 10, 11, 8, 9]:
        raise RuntimeError('Bend, Lean and specified metamodel_shape observations disagree')

    mutant = evidence / 'mutant'
    shutil.copytree(original, mutant)
    fixture = mutant / 'FormalCD/metamodel/Candidate.bend'
    source = fixture.read_text()
    before = 'def total() -> Bool:\n  True{}\n'
    if source.count(before) != 1:
        raise RuntimeError('Missing unique effective-declaration mutation site')
    fixture.write_text(source.replace(before, 'def total() -> Bool:\n  False{}\n'))
    for path in original.rglob('*.bend'):
        relative = path.relative_to(original)
        if relative.as_posix() != 'FormalCD/metamodel/Candidate.bend' and digest(mutant / relative) != digest(path):
            raise RuntimeError(f'MetamodelShape mutation changed {relative}')
    verdict(command, fixture.parent / 'Fixture.bend', environment, evidence / 'mutant-code.log')
    if observations(command, environment, fixture.parent, evidence / 'mutant-observations.log') != [11, 13, 30, 0, 12, 1, 9, 10, 11, 8, 9]:
        raise RuntimeError('Mutation did not change the actual args declaration')
    failure = run([*command, str(fixture.parent / 'PROOF.bend'), '--verdict'], fixture.parent, environment,
                  evidence / 'mutation-proof.log', success=False)
    if not all(token in failure for token in
               ('SOME PROOFS FAIL', 'expected', 'observed', 'Location: Laws.candidate_args_total')):
        raise RuntimeError('MetamodelShape mutation failed outside the fixed total-args formula law')
    verdict(command, proof, environment, evidence / 'restored-proof.log')
    (evidence / 'result.json').write_text(json.dumps({
        'sources': {p.relative_to(original).as_posix(): digest(p) for p in original.rglob('*.bend')},
        'metamodel_shape_laws_kernel_checked': True,
        'observations_agree': True,
        'effective_declaration_mutation_rejected': True,
        'mathematical_correspondence': 'FormalCD.BendMetamodelShape',
        'cross_language_equivalence_proved': False,
    }, indent=2) + '\n')
    print('Bend FormalCD metamodel laws, Lean comparison and effective-declaration mutation passed.', flush=True)
