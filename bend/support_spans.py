"""Check support identities, pullback criteria and an identity-collapsing mutation."""

import json
import re
import shutil

from runtime import ROOT, digest
from support import run, verdict
from semantic_equality import observations


LAWS = (
    'same_refl', 'same_sym', 'same_trans', 'pullback_valid',
    'certificate_independent', 'injective_of_unique', 'unique_of_injective',
    'paths_to_unique', 'unique_to_paths', 'relation_injective',
    'relation_respects', 'relation_key_live', 'relation_injective_of_unique',
    'relation_unique_of_injective', 'relation_of_first_single',
    'relation_of_converse_second_single', 'same_link', 'duplicate_valid',
    'inconsistent_key_rejected',
    'parallel_not_injective', 'two_paths_not_unique', 'second_single',
    'one_intermediate', 'parallel_composite_not_injective',
    'two_paths_composite_not_injective', 'nested_same', 'nested_valid',
    'first_sufficient', 'converse_sufficient', 'recovered_unique',
    'no_true_source', 'empty_composite', 'infinite_indices',
    'candidate_indices', 'observations', 'keys_forward', 'keys_backward',
)


# [itest->req~span-representation~1]
# [itest->req~span-composition~1]
# [itest->req~span-set-valuedness~1]
# [itest->req~span-relation-composition~1]
# [itest->req~span-examples~1]
def check_support_spans(command, environment, out):
    evidence = out / 'support-spans'
    evidence.mkdir()
    original = out / 'original/DPGraph'
    directory = original / 'support'
    proof = directory / 'PROOF.bend'
    declared = set(re.findall(r'^law ([A-Za-z_][A-Za-z_0-9]*):',
                              (directory / 'LAWS.bend').read_text(), re.MULTILINE))
    if declared != set(LAWS):
        raise RuntimeError('Support law declarations differ from the checked inventory')
    verdict(command, proof, environment, evidence / 'proof.log')
    book = evidence / 'proof.bendtt'
    run([*command, str(proof), '-o', str(book)], directory, environment, evidence / 'elaboration.log')
    exported = book.read_text()
    for name in LAWS:
        if not re.search(r'^LAWS_3a_' + name.replace('_', '__') + r' :', exported, re.MULTILINE):
            raise RuntimeError(f'Support law absent from kernel input: {name}')
    direct = run([environment['BENDTT'], str(book)], evidence, environment, evidence / 'direct.log')
    if direct.strip() != 'ALL PROOFS CHECK':
        raise RuntimeError('Missing direct support kernel verdict')

    bend = observations(command, environment, directory, evidence / 'bend.log')
    lean = json.loads(run(['lake', 'env', 'lean', '--run', 'tests/bend_support_comparison.lean'],
                          ROOT, environment, evidence / 'lean.log'))
    if bend != lean or bend != [0, 1, 5]:
        raise RuntimeError('Bend, Lean and specified support observations disagree')

    mutant = evidence / 'mutant/DPGraph'
    shutil.copytree(original, mutant)
    fixture = mutant / 'support/Fixture.bend'
    source = fixture.read_text()
    before = '  make_candidate(Fn.identity(Bool),Fn.realize_identity(Bool))'
    if source.count(before) != 1:
        raise RuntimeError('Missing unique identity-collapsing mutation site')
    fixture.write_text(source.replace(before,
        '  make_candidate(Fn.Code{x => False{}},x => (False{},{==}))'))
    for path in original.rglob('*.bend'):
        relative = path.relative_to(original)
        if relative.as_posix() != 'support/Fixture.bend' and digest(mutant / relative) != digest(path):
            raise RuntimeError(f'Identity-collapsing mutation changed {relative}')
    verdict(command, fixture, environment, evidence / 'mutant-code.log')
    if observations(command, environment, fixture.parent, evidence / 'mutant-observations.log') != [0, 0, 5]:
        raise RuntimeError('Mutation did not collapse the True link identity')
    failure = run([*command, str(fixture.parent / 'PROOF.bend'), '--verdict'], fixture.parent, environment,
                  evidence / 'mutation-proof.log', success=False)
    if not all(token in failure for token in
               ('SOME PROOFS FAIL', 'expected', 'observed', 'Location: Laws.candidate_indices')):
        raise RuntimeError('Identity-collapsing mutation failed outside the candidate identity law')
    verdict(command, proof, environment, evidence / 'restored-proof.log')
    (evidence / 'result.json').write_text(json.dumps({
        'sources': {p.relative_to(original).as_posix(): digest(p) for p in original.rglob('*.bend')},
        'support_laws_kernel_checked': True,
        'observations_agree': True,
        'identity_collapsing_mutation_rejected': True,
        'mathematical_correspondence': 'DPGraph.BendSupport',
        'cross_language_equivalence_proved': False,
    }, indent=2) + '\n')
    print('Bend support laws, Lean comparison and identity-collapsing mutation passed.', flush=True)
