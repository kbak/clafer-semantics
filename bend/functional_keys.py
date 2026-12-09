"""Check functional keys, Lean agreement and loss of the distinguishing date."""

import json
import re
import shutil

from runtime import ROOT, digest
from support import run, verdict
from semantic_equality import observations


LAWS = (
    'function_total',
    'function_single',
    'function_valid',
    'function_bag_to_value',
    'function_bag_of_value',
    'tuple_key_to_injective',
    'tuple_key_of_injective',
    'tuple_of_subsingleton',
    'tuple_zero_to_subsingleton',
    'selection_choose',
    'selection_realize',
    'selection_unique',
    'selection_selection_same',
    'normalize_iso',
    'normalize_total',
    'normalize_red_forward',
    'normalize_red_backward',
    'normalize_realize',
    'family_key_to_tuple',
    'family_key_of_tuple',
    'family_normalizations',
    'faithful_key',
    'spouses_rejected',
    'collapsed_rejected',
    'duplicate_total',
    'duplicate_single',
    'duplicate_valid',
    'duplicate_certificate',
    'duplicate_iso',
    'empty_injective',
    'unit_injective',
    'zero_unit',
    'zero_bool_rejected',
    'natural_injective',
    'natural_key',
    'candidate_key',
    'triple_valid',
    'selected',
    'selected_value',
    'normalized_value',
    'duplicate_image',
    'natural_value',
    'observations',
)


# [itest->req~span-representation~1]
# [itest->req~span-family-correspondence~1]
# [itest->req~predicate-key~1]
# [itest->req~predicate-key-functional~1]
# [itest->req~predicate-examples~1]
def check_functional_keys(command, environment, out):
    evidence = out / 'functional-keys'
    evidence.mkdir()
    original = out / 'original/DPGraph'
    directory = original / 'functionalkeys'
    proof = directory / 'PROOF.bend'
    declared = set(re.findall(r'^law ([A-Za-z_][A-Za-z_0-9]*):',
                              (directory / 'LAWS.bend').read_text(), re.MULTILINE))
    if declared != set(LAWS):
        raise RuntimeError('Functional key law declarations differ from the checked inventory')
    verdict(command, proof, environment, evidence / 'proof.log')
    book = evidence / 'proof.bendtt'
    run([*command, str(proof), '-o', str(book)], directory, environment, evidence / 'elaboration.log')
    exported = book.read_text()
    for name in LAWS:
        if not re.search(r'^LAWS_3a_' + name.replace('_', '__') + r' :', exported, re.MULTILINE):
            raise RuntimeError(f'Functional key law absent from kernel input: {name}')
    direct = run([environment['BENDTT'], str(book)], evidence, environment, evidence / 'direct.log')
    if direct.strip() != 'ALL PROOFS CHECK':
        raise RuntimeError('Missing direct functional key kernel verdict')

    bend = observations(command, environment, directory, evidence / 'bend.log')
    lean = json.loads(run(['lake', 'env', 'lean', '--run', 'tests/bend_functional_key_comparison.lean'],
                          ROOT, environment, evidence / 'lean.log'))
    if bend != lean or bend != [0, 0, 1, 1, 0, 1, 1, 5]:
        raise RuntimeError('Bend, Lean and specified functional key observations disagree')

    mutant = evidence / 'mutant/DPGraph'
    shutil.copytree(original, mutant)
    fixture = mutant / 'functionalkeys/Fixture.bend'
    source = fixture.read_text()
    before = 'def candidate_date(b: Bool) -> DateValue:\n  date(b)'
    if source.count(before) != 1:
        raise RuntimeError('Missing unique date-collapse mutation site')
    fixture.write_text(source.replace(before, 'def candidate_date(b: Bool) -> DateValue:\n  Earlier{}'))
    for path in original.rglob('*.bend'):
        relative = path.relative_to(original)
        if relative.as_posix() != 'functionalkeys/Fixture.bend' and digest(mutant / relative) != digest(path):
            raise RuntimeError(f'Date-collapse mutation changed {relative}')
    verdict(command, fixture, environment, evidence / 'mutant-code.log')
    if observations(command, environment, fixture.parent, evidence / 'mutant-observations.log') != [0, 0, 1, 1, 0, 0, 1, 5]:
        raise RuntimeError('Mutation did not erase the distinguishing date from the actual selected value')
    failure = run([*command, str(fixture.parent / 'PROOF.bend'), '--verdict'], fixture.parent, environment,
                  evidence / 'mutation-proof.log', success=False)
    if not all(token in failure for token in
               ('SOME PROOFS FAIL', 'expected', 'observed', 'Location: Laws.candidate_key')):
        raise RuntimeError('Date-collapse mutation failed outside the fixed functional key law')
    verdict(command, proof, environment, evidence / 'restored-proof.log')
    (evidence / 'result.json').write_text(json.dumps({
        'sources': {p.relative_to(original).as_posix(): digest(p) for p in original.rglob('*.bend')},
        'functional_key_laws_kernel_checked': True,
        'observations_agree': True,
        'date_collapse_mutation_rejected': True,
        'mathematical_correspondence': 'DPGraph.BendFunctionalKey',
        'cross_language_equivalence_proved': False,
    }, indent=2) + '\n')
    print('Bend functional-key laws, Lean comparison and date-collapse mutation passed.', flush=True)
