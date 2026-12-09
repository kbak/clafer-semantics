"""Check bag-sensitive keys, Lean agreement and semantic-copy collapse."""

import json
import re
import shutil

from runtime import ROOT, digest
from support import run, verdict
from semantic_equality import observations


LAWS = (
    'fiber_same_forward',
    'fiber_same_backward',
    'fiber_valid',
    'lift_unrel',
    'lift_forward_at',
    'lift_backward_at',
    'lift_out',
    'lift_into',
    'lift_lift',
    'lift_target_action',
    'bag_refl',
    'bag_symm',
    'bag_trans',
    'bag_forward',
    'bag_backward',
    'meaning_zero_to_subsingleton',
    'meaning_of_subsingleton',
    'meaning_zero_of_subsingleton',
    'transport_bags_forward',
    'transport_bags_backward',
    'transport_key_forward',
    'transport_key_backward',
    'transport_refl',
    'source_value',
    'valid',
    'members_valid',
    'bags_differ',
    'key_for',
    'bag_key',
    'false_red',
    'true_red',
    'not_set',
    'collapsed_bags',
    'collapsed_not_key',
    'constant_bags',
    'constant_valid',
    'equal_tuple',
    'equal_tuple_rejected',
    'zero_unit',
    'zero_empty',
    'zero_bool_rejected',
    'natural_valid',
    'natural_key',
    'transported_natural_key',
    'empty_key',
    'empty_bags',
    'empty_missing',
    'candidate_key',
    'candidate_valid',
    'lifted_copy',
    'candidate_first_image',
    'candidate_second_image',
    'first_image',
    'constant_image',
    'natural_image',
    'observations',
)


# [itest->req~span-representation~1]
# [itest->req~span-family-correspondence~1]
# [itest->req~predicate-key~1]
# [itest->req~predicate-examples~1]
def check_bag_keys(command, environment, out):
    evidence = out / 'bag-keys'
    evidence.mkdir()
    original = out / 'original/DPGraph'
    directory = original / 'bagkeys'
    proof = directory / 'PROOF.bend'
    declared = set(re.findall(r'^law ([A-Za-z_][A-Za-z_0-9]*):',
                              (directory / 'LAWS.bend').read_text(), re.MULTILINE))
    if declared != set(LAWS):
        raise RuntimeError('Bag key law declarations differ from the checked inventory')
    verdict(command, proof, environment, evidence / 'proof.log')
    book = evidence / 'proof.bendtt'
    run([*command, str(proof), '-o', str(book)], directory, environment, evidence / 'elaboration.log')
    exported = book.read_text()
    for name in LAWS:
        if not re.search(r'^LAWS_3a_' + name.replace('_', '__') + r' :', exported, re.MULTILINE):
            raise RuntimeError(f'Bag key law absent from kernel input: {name}')
    direct = run([environment['BENDTT'], str(book)], evidence, environment, evidence / 'direct.log')
    if direct.strip() != 'ALL PROOFS CHECK':
        raise RuntimeError('Missing direct bag key kernel verdict')

    bend = observations(command, environment, directory, evidence / 'bend.log')
    lean = json.loads(run(['lake', 'env', 'lean', '--run', 'tests/bend_bag_key_comparison.lean'],
                          ROOT, environment, evidence / 'lean.log'))
    if bend != lean or bend != [1, 2, 0, 1, 5]:
        raise RuntimeError('Bend, Lean and specified bag key observations disagree')

    mutant = evidence / 'mutant/DPGraph'
    shutil.copytree(original, mutant)
    fixture = mutant / 'bagkeys/Fixture.bend'
    source = fixture.read_text()
    before = 'def candidate_copy(b: Bool) -> Bool:\n  b'
    if source.count(before) != 1:
        raise RuntimeError('Missing unique copy-collapse mutation site')
    fixture.write_text(source.replace(before, 'def candidate_copy(b: Bool) -> Bool:\n  False{}'))
    for path in original.rglob('*.bend'):
        relative = path.relative_to(original)
        if relative.as_posix() != 'bagkeys/Fixture.bend' and digest(mutant / relative) != digest(path):
            raise RuntimeError(f'Copy-collapse mutation changed {relative}')
    verdict(command, fixture, environment, evidence / 'mutant-code.log')
    if observations(command, environment, fixture.parent, evidence / 'mutant-observations.log') != [1, 1, 0, 1, 5]:
        raise RuntimeError('Mutation did not collapse the two distinct true-source link identities')
    failure = run([*command, str(fixture.parent / 'PROOF.bend'), '--verdict'], fixture.parent, environment,
                  evidence / 'mutation-proof.log', success=False)
    if not all(token in failure for token in
               ('SOME PROOFS FAIL', 'expected', 'observed', 'Location: Laws.candidate_key')):
        raise RuntimeError('Copy-collapse mutation failed outside the fixed bag-sensitive key law')
    verdict(command, proof, environment, evidence / 'restored-proof.log')
    (evidence / 'result.json').write_text(json.dumps({
        'sources': {p.relative_to(original).as_posix(): digest(p) for p in original.rglob('*.bend')},
        'bag_key_laws_kernel_checked': True,
        'observations_agree': True,
        'copy_collapse_mutation_rejected': True,
        'mathematical_correspondence': 'DPGraph.BendBagKey',
        'cross_language_equivalence_proved': False,
    }, indent=2) + '\n')
    print('Bend bag-key laws, Lean comparison and semantic-copy collapse mutation passed.', flush=True)
