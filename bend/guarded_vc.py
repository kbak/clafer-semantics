"""Check signed order and guarded VC on full bindings, including reversed comparison."""

import json
import re
import shutil

from runtime import ROOT, digest
from support import run, verdict
from semantic_equality import observations

ORDER_LAWS = (
    'ordernat_sound',
    'ordernat_complete',
    'ordernat_trans',
    'ordernat_antisymm',
    'ordernat_total',
    'order_sound',
    'order_complete',
    'order_refl',
    'order_antisymm',
    'order_trans',
    'order_total',
    'order_reject',
    'orderfixture_greater',
    'orderfixture_equal',
    'orderfixture_negative',
    'orderfixture_crossing',
    'orderfixture_lower_rejected',
    'orderfixture_negative_lower_rejected',
    'orderfixture_crossing_rejected',
    'observations',
)

VC_LAWS = (
    'checker_sound',
    'checker_complete',
    'shape_valid',
    'graph_valid',
    'graph_binding_valid',
    'vocabulary_signature',
    'vocabulary_valid',
    'vocabulary_formula_valid',
    'packet_valid',
    'packet_admitted',
    'inherited_decoded',
    'inherited_decoded_at',
    'inherited_cast_source',
    'value_values',
    'guarded_forward',
    'guarded_backward',
    'meaning_introduce',
    'meaning_transport',
    'meaning_retain',
    'interpretation_interpretation',
    'interpretation_builtin_forward',
    'interpretation_builtin_backward',
    'interpretation_restricted_forward',
    'interpretation_restricted_backward',
    'interpretation_satisfies_forward',
    'interpretation_satisfies_backward',
    'fixturebase_admitted',
    'fixturebase_wide_admitted',
    'fixturenavigation_witness',
    'fixturenavigation_unique',
    'fixturenavigation_value',
    'fixturedeclarations_inclusion',
    'fixturedeclarations_version',
    'fixturedeclarations_inputs',
    'fixturedeclarations_normalized',
    'fixturedeclarations_observed_value',
    'fixturemodel_valid',
    'fixturemodel_admitted',
    'fixturemodel_bound',
    'fixture_comparison',
    'fixture_served_meaning',
    'fixture_served_value',
    'fixture_unserved',
    'fixture_wrong_domain',
    'fixture_accepted_sound',
    'fixture_accepted_complete',
    'fixturesatisfaction_satisfies',
    'fixturesatisfaction_interpretation',
    'fixturesatisfaction_greater',
    'fixturesatisfaction_equal',
    'fixturesatisfaction_negative',
    'fixturesatisfaction_crossing',
    'fixturesatisfaction_unserved',
    'fixturesatisfaction_lower_raw',
    'fixturesatisfaction_negative_lower_raw',
    'observation_equal',
    'observation_packets',
    'observationmeaning_forward',
    'observationmeaning_backward',
    'observationmeaning_transport',
    'ambientwitness_forward',
    'ambientwitness_backward',
    'ambientwitness_reflect_source',
    'equivalence_forward',
    'equivalence_backward',
    'extraction_fixed',
    'extraction_meaning',
    'extraction_raw',
    'extraction_guarded',
    'extraction_of_guarded',
    'extraction_satisfies',
    'fixtureextraction_reflection',
    'fixtureextraction_certificate',
    'fixtureextraction_recovered',
    'fixtureextraction_guarded',
    'fixtureextraction_served',
    'fixtureextraction_unserved',
    'fixtureextraction_lower_rejected',
    'observations',
)

def check_bundle(command, environment, original, evidence, folder, prefix, names):
    directory = original / folder
    proof = directory / f'{prefix}PROOF.bend'
    declared = set(re.findall(r'^law ([A-Za-z_][A-Za-z_0-9]*):',
                              (directory / f'{prefix}LAWS.bend').read_text(), re.MULTILINE))
    if declared != set(names):
        raise RuntimeError(f'{prefix or "VC"} law declarations differ from the checked inventory')
    verdict(command, proof, environment, evidence / 'proof.log')
    book = evidence / 'proof.bendtt'
    run([*command, str(proof), '-o', str(book)], directory, environment, evidence / 'elaboration.log')
    exported = book.read_text()
    for name in names:
        if not re.search(r'^' + prefix + 'LAWS_3a_' + name.replace('_', '__') + r' :', exported, re.MULTILINE):
            raise RuntimeError(f'Law absent from kernel input: {name}')
    direct = run([environment['BENDTT'], str(book)], evidence, environment, evidence / 'direct.log')
    if direct.strip() != 'ALL PROOFS CHECK':
        raise RuntimeError('Missing direct guarded VC kernel verdict')


# [itest->req~formalcd-vc-semantics~1]
# [itest->req~formalcd-vc-witnesses~1]
def check_guarded_vc(command, environment, out):
    evidence = out / 'guarded_vc'
    evidence.mkdir()
    original = out / 'original'
    order = evidence / 'integer_order'
    order.mkdir()
    check_bundle(command, environment, original, order, 'FormalCD/integer', 'Order', ORDER_LAWS)
    order_bend = observations(command, environment, original / 'FormalCD/integer', order / 'bend.log', 'OrderFixture.bend')
    order_lean = json.loads(run(['lake', 'env', 'lean', '--run', 'tests/bend_integer_order_comparison.lean'],
                               ROOT, environment, order / 'lean.log'))
    if order_bend != order_lean or order_bend != [1, 1, 0, 1, 0, 1, 0]:
        raise RuntimeError('Bend, Lean and specified signed order observations disagree')

    directory = original / 'FormalCD/vc'
    proof = directory / 'PROOF.bend'
    check_bundle(command, environment, original, evidence, 'FormalCD/vc', '', VC_LAWS)
    bend = observations(command, environment, directory, evidence / 'bend.log', 'Candidate.bend')
    lean = json.loads(run(['lake', 'env', 'lean', '--run', 'tests/bend_vc_comparison.lean'],
                          ROOT, environment, evidence / 'lean.log'))
    if bend != lean or bend != [1, 1, 0, 1, 0, 1, 0, 1]:
        raise RuntimeError('Bend, Lean and specified guarded VC observations disagree')

    mutant = evidence / 'mutant'
    shutil.copytree(original, mutant)
    candidate = mutant / 'FormalCD/vc/Candidate.bend'
    source = candidate.read_text()
    before = 'def compare(ecu: Z.Integer, display: Z.Integer) -> Bool:\n  Order.compare(ecu,display)\n'
    if source.count(before) != 1:
        raise RuntimeError('Missing unique guarded VC comparison mutation site')
    candidate.write_text(source.replace(before, 'def compare(ecu: Z.Integer, display: Z.Integer) -> Bool:\n  Order.compare(display,ecu)\n'))
    for path in original.rglob('*.bend'):
        relative = path.relative_to(original)
        if relative.as_posix() != 'FormalCD/vc/Candidate.bend' and digest(mutant / relative) != digest(path):
            raise RuntimeError(f'VC mutation changed {relative}')
    verdict(command, candidate, environment, evidence / 'mutant-code.log')
    if observations(command, environment, candidate.parent, evidence / 'mutant-observations.log', 'Candidate.bend') != [0, 1, 1, 0, 1, 0, 1, 1]:
        raise RuntimeError('Mutation did not reverse the actual inherited-version comparison')
    failure = run([*command, str(candidate.parent / 'PROOF.bend'), '--verdict'], candidate.parent, environment,
                  evidence / 'mutation-proof.log', success=False)
    if not all(token in failure for token in
               ('SOME PROOFS FAIL', 'expected', 'observed', 'Location: Laws.checker_sound')):
        raise RuntimeError('VC mutation failed outside the fixed satisfaction law')
    verdict(command, proof, environment, evidence / 'restored-proof.log')
    (evidence / 'result.json').write_text(json.dumps({
        'sources': {p.relative_to(original).as_posix(): digest(p) for p in original.rglob('*.bend')},
        'signed_order_and_guarded_vc_laws_kernel_checked': True,
        'observations_agree': True,
        'reversed_comparison_mutation_rejected': True,
        'mathematical_correspondence': 'FormalCD.BendVC',
        'cross_language_equivalence_proved': False,
    }, indent=2) + '\n')
    print('Bend signed order, guarded VC, Lean comparison and comparison mutation passed.', flush=True)
