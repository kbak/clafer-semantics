"""Check the complete Figure21b construction, whole models and optional-server boundary."""

import json
import re
import shutil

from runtime import ROOT, digest
from support import run, verdict
from semantic_equality import observations

SYNTAX_LAWS = (
    'candidate_server_bound',
    'metadata_naming',
    'metadata_live',
    'bindings_inclusions_valid',
    'bindings_opposite_valid',
    'declarations_valid',
    'declarations_indexed',
    'declarations_respects',
    'basic_well_formed',
    'basic_diagram',
    'observation_respects',
    'observation_declaration_exact',
    'observation_declaration_injective',
    'fixture_nodes_complete',
    'fixture_edges_complete',
    'fixture_inventory_complete',
    'fixture_indexed_member',
    'fixture_actual_member',
    'fixture_reflected',
    'fixture_metadata_live',
    'fixture_vc_vertex_action',
    'fixture_vc_edge_action',
    'fixture_inclusions_distinct',
    'fixture_same_name',
    'fixture_int_annotation',
    'observations',
)

MODELS_LAWS = (
    'modelspackets_admitted',
    'modelspackets_bound',
    'modelsunary_server_bound',
    'modelsunary_display_bound',
    'modelsunary_version_bound',
    'modelsunary_server_set',
    'modelsunary_display_set',
    'modelsunary_version_set',
    'modelsunary_i1',
    'modelsunary_i2',
    'modelscoverage_admitted',
    'modelscoverage_cover',
    'modelscoverage_disjoint',
    'modelscoverage_bound',
    'modelsinverse_inverse',
    'modelsinverse_admitted',
    'modelsinverse_bound',
    'modelsbuiltins_cover',
    'modelsbuiltins_disjoint',
    'modelsbuiltins_inverse',
    'modelsbuiltins_i1',
    'modelsbuiltins_i2',
    'modelsbuiltins_server_bound',
    'modelsbuiltins_display_bound',
    'modelsbuiltins_version_bound',
    'modelsbuiltins_server_set',
    'modelsbuiltins_display_set',
    'modelsbuiltins_version_set',
    'modelswhole_declaration',
    'modelswhole_checker_sound',
    'modelswhole_model',
    'modelswhole_vc',
    'modelsprotocol_construct',
    'modelsprotocol_complete',
    'modelsprotocol_whole',
    'modelsprotocol_actual',
    'modelsprotocol_greater',
    'modelsprotocol_equal',
    'modelsprotocol_negative',
    'modelsprotocol_crossing',
    'modelsprotocol_unserved',
    'modelsprotocol_lower_rejected',
    'modelsfixture_sound',
    'modelsfixture_complete',
    'modelsfixture_no_link',
    'modelsfixture_sole_link',
    'modelsfixture_unserved_not_total',
    'modelsfixture_inhabited',
    'observations',
)

def check_bundle(command, environment, directory, evidence, prefix, names):
    proof = directory / f'{prefix}PROOF.bend'
    declared = set(re.findall(r'^law ([A-Za-z_][A-Za-z_0-9]*):',
                              (directory / f'{prefix}LAWS.bend').read_text(), re.MULTILINE))
    if declared != set(names):
        raise RuntimeError(f'Telematics {prefix} laws differ from the checked inventory')
    verdict(command, proof, environment, evidence / 'proof.log')
    book = evidence / 'proof.bendtt'
    run([*command, str(proof), '-o', str(book)], directory, environment, evidence / 'elaboration.log')
    exported = book.read_text()
    for name in names:
        if not re.search(r'^' + prefix + 'LAWS_3a_' + name.replace('_', '__') + r' :', exported, re.MULTILINE):
            raise RuntimeError(f'Telematics law absent from kernel input: {name}')
    direct = run([environment['BENDTT'], str(book)], evidence, environment, evidence / 'direct.log')
    if direct.strip() != 'ALL PROOFS CHECK':
        raise RuntimeError('Missing direct telematics kernel verdict')


# [itest->req~formalcd-figure21-example~1]
# [itest->req~formalcd-vc-witnesses~1]
def check_telematics(command, environment, out):
    evidence = out / 'telematics'
    evidence.mkdir()
    original = out / 'original'
    directory = original / 'FormalCD/telematics'
    for prefix, names, fixture, comparison, expected in (
        ('Syntax', SYNTAX_LAWS, 'Fixture.bend', 'tests/bend_telematics_shape_comparison.lean', [4, 5, 12, 0, 4, 3, 0, 1]),
        ('Models', MODELS_LAWS, 'ModelsFixture.bend', 'tests/bend_telematics_models_comparison.lean', [1, 1, 0, 1, 0, 1, 0, 1, 0, 1]),
    ):
        checks = evidence / prefix.lower()
        checks.mkdir()
        check_bundle(command, environment, directory, checks, prefix, names)
        bend = observations(command, environment, directory, checks / 'bend.log', fixture)
        lean = json.loads(run(['lake', 'env', 'lean', '--run', comparison], ROOT, environment, checks / 'lean.log'))
        if bend != lean or bend != expected:
            raise RuntimeError(f'Bend, Lean and specified telematics {prefix} observations disagree')

    mutant = evidence / 'mutant'
    shutil.copytree(original, mutant)
    candidate = mutant / 'FormalCD/telematics/Candidate.bend'
    source = candidate.read_text()
    before = 'def server_lower() -> Nat:\n  0n\n'
    if source.count(before) != 1:
        raise RuntimeError('Missing unique server lower-bound mutation site')
    candidate.write_text(source.replace(before, 'def server_lower() -> Nat:\n  1n\n'))
    for path in original.rglob('*.bend'):
        relative = path.relative_to(original)
        if relative.as_posix() != 'FormalCD/telematics/Candidate.bend' and digest(mutant / relative) != digest(path):
            raise RuntimeError(f'Telematics mutation changed {relative}')
    verdict(command, candidate.parent / 'Fixture.bend', environment, evidence / 'mutant-code.log')
    if observations(command, environment, candidate.parent, evidence / 'mutant-observations.log') != [4, 5, 12, 1, 4, 3, 0, 1]:
        raise RuntimeError('Mutation did not change the actual server multiplicity')
    failure = run([*command, str(candidate.parent / 'SyntaxPROOF.bend'), '--verdict'], candidate.parent, environment,
                  evidence / 'mutation-proof.log', success=False)
    if not all(token in failure for token in
               ('SOME PROOFS FAIL', 'expected', 'observed', 'Location: Laws.candidate_server_bound')):
        raise RuntimeError('Telematics mutation failed outside the fixed server-bound law')
    verdict(command, directory / 'SyntaxPROOF.bend', environment, evidence / 'restored-proof.log')
    (evidence / 'result.json').write_text(json.dumps({
        'sources': {p.relative_to(original).as_posix(): digest(p) for p in original.rglob('*.bend')},
        'construction_and_whole_model_laws_kernel_checked': True,
        'observations_agree': True,
        'optional_server_mutation_rejected': True,
        'mathematical_correspondence': ['FormalCD.BendTelematicsShape', 'FormalCD.BendTelematicsModels'],
        'cross_language_equivalence_proved': False,
    }, indent=2) + '\n')
    print('Bend telematics construction, whole models, Lean comparisons and optional-server mutation passed.', flush=True)
