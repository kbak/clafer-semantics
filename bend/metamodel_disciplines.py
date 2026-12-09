"""Check name/arity disciplines, fixed interpretation and semantic mutations."""

import json
import re
import shutil

from runtime import ROOT, digest
from support import run, verdict
from semantic_equality import observations


NAME_LAWS = (
    'candidate_names',
    'user_context',
    'predefined_context',
    'user_discipline',
    'predefined_discipline',
    'user_meaning',
    'predefined_meaning',
    'candidate_admitted',
    'repeated_names',
    'reserved_user',
    'wrong_predefined',
    'duplicate_identifier',
    'square_admitted',
    'square_multiplicity',
    'square_reduction_forward',
    'square_reduction_backward',
    'observations',
    'namecontext_respects',
    'namecontext_injective',
    'namepacket_source_law',
    'namepacket_target_law',
    'namepacket_valid',
    'namesquare_refl',
    'name_names',
    'name_predefined_names',
    'name_user_names',
    'name_unique_identifier',
    'name_realized',
    'name_reserved',
    'name_singleton_kind',
    'name_primitive_kind',
    'name_inclusion_names',
    'name_restriction',
    'namemeaning_introduce',
    'namemeaning_transport',
)


ARITY_LAWS = (
    'candidate_indexed',
    'aritypacket_binding_valid',
    'aritypacket_admitted_binding',
    'aritycontext_extent_valid',
    'descriptorindex_coherent',
    'descriptor_represented',
    'descriptor_index_coherent',
    'descriptor_missing_rejected',
    'descriptor_zero_arrow_not_total',
    'arity_admitted',
    'arity_formula',
    'arityfixture_candidate_valid',
    'arityfixture_context_valid',
    'arityfixture_admitted',
    'arityfixture_forward',
    'arityfixture_backward',
    'arityfixture_injective',
    'arityfixture_at',
    'arityfixture_meaning',
    'arityfixture_total',
    'arityfixture_zero_not_total',
    'arityfixture_unit_meaning',
    'aritynegative_missing_candidate_rejected',
    'aritynegative_missing_index_rejected',
    'aritynegative_duplicate_index_rejected',
    'aritynegative_wrong_argument_context_valid',
    'aritynegative_wrong_argument_rejected',
    'aritynegative_wrong_pred_context_valid',
    'aritynegative_wrong_pred_rejected',
    'arityendpoint_context_valid',
    'arityendpoint_candidate_rejected',
    'arityendpoint_rejected',
    'natural_image',
    'observations',
)


INTERPRETATION_LAWS = (
    'context_describe',
    'context_unique',
    'context_transport',
    'aritymeaning_introduce',
    'aritymeaning_transport',
    'aritymeaning_selected_witness',
    'interpretation_interpretation',
    'interpretation_builtin_forward',
    'interpretation_builtin_backward',
    'interpretation_restricted_forward',
    'interpretation_restricted_backward',
    'interpretation_satisfies_nd_forward',
    'interpretation_satisfies_nd_backward',
    'interpretation_satisfies_ad_forward',
    'interpretation_satisfies_ad_backward',
    'interpretation_satisfies_literal_key_forward',
    'interpretation_satisfies_literal_key_backward',
    'formulasatisfaction_transport',
    'fragment_context_valid',
    'fragment_admitted',
    'fragment_meaning',
    'fragment_chosen',
    'fragment_satisfied',
    'fragment_model',
    'fragment_declaration_valid',
    'fragment_declared',
    'fragment_declarations_respects',
    'fragment_object',
    'fragmentbuiltins_key_binding_valid',
    'fragmentbuiltins_total_binding_valid',
    'fragmentbuiltins_key',
    'fragmentbuiltins_total',
)


def check_bundle(command, environment, directory, evidence, prefix, inventory):
    evidence.mkdir()
    proof = directory / (prefix + 'PROOF.bend')
    declared = re.findall(r'^law ([A-Za-z_][A-Za-z_0-9]*):',
                          (directory / (prefix + 'LAWS.bend')).read_text(), re.MULTILINE)
    if set(declared) != set(inventory) or len(declared) != len(inventory):
        raise RuntimeError('Discipline laws differ from the checked inventory')
    verdict(command, proof, environment, evidence / 'proof.log')
    book = evidence / 'proof.bendtt'
    run([*command, str(proof), '-o', str(book)], directory, environment, evidence / 'elaboration.log')
    exported = book.read_text()
    for name in inventory:
        if not re.search(r'^' + prefix + r'LAWS_3a_' + name.replace('_', '__') + r' :', exported, re.MULTILINE):
            raise RuntimeError(f'Discipline law absent from kernel input: {name}')
    direct = run([environment['BENDTT'], str(book)], evidence, environment, evidence / 'direct.log')
    if direct.strip() != 'ALL PROOFS CHECK':
        raise RuntimeError('Missing direct discipline kernel verdict')


def check_mutation(command, environment, original, evidence, prefix, candidate_name,
                   checked_name, observed_name, before, after, expected, changed, law, lean_file):
    directory = original / 'FormalCD/disciplines'
    bend = observations(command, environment, directory, evidence / 'bend.log', observed_name)
    lean = json.loads(run(['lake', 'env', 'lean', '--run', lean_file],
                          ROOT, environment, evidence / 'lean.log'))
    if bend != lean or bend != expected:
        raise RuntimeError('Bend, Lean and specified discipline observations disagree')
    mutant = evidence / 'mutant'
    shutil.copytree(original, mutant)
    candidate = mutant / 'FormalCD/disciplines' / candidate_name
    source = candidate.read_text()
    if source.count(before) != 1:
        raise RuntimeError('Missing unique discipline mutation site')
    candidate.write_text(source.replace(before, after))
    for path in original.rglob('*.bend'):
        relative = path.relative_to(original)
        if relative != candidate.relative_to(mutant) and digest(mutant / relative) != digest(path):
            raise RuntimeError(f'Discipline mutation changed {relative}')
    verdict(command, candidate.parent / checked_name, environment, evidence / 'mutant-code.log')
    actual = observations(command, environment, candidate.parent, evidence / 'mutant-observations.log', observed_name)
    if actual != changed:
        raise RuntimeError('Mutation did not change the actual discipline observation')
    failure = run([*command, str(candidate.parent / (prefix + 'PROOF.bend')), '--verdict'],
                  candidate.parent, environment, evidence / 'mutation-proof.log', success=False)
    if not all(token in failure for token in ('SOME PROOFS FAIL', 'expected', 'observed', 'Location: Laws.' + law)):
        raise RuntimeError('Discipline mutation failed outside the fixed law')
    verdict(command, directory / (prefix + 'PROOF.bend'), environment, evidence / 'restored-proof.log')


# [itest->req~formalcd-metamodel-disciplines~1]
# [itest->req~formalcd-formula-identity~1]
# [itest->req~formalcd-metamodel-examples~1]
# [itest->req~formalcd-signature-extension~1]
# [itest->req~predicate-interpretation~1]
def check_metamodel_disciplines(command, environment, out):
    evidence = out / 'metamodel_disciplines'
    evidence.mkdir()
    original = out / 'original'
    directory = original / 'FormalCD/disciplines'
    for prefix, inventory, label in [('Name', NAME_LAWS, 'name'),
                                     ('Arity', ARITY_LAWS, 'arity'),
                                     ('', INTERPRETATION_LAWS, 'interpretation')]:
        check_bundle(command, environment, directory, evidence / label, prefix, inventory)
    check_mutation(command, environment, original, evidence / 'name', 'Name',
                   'NameCandidate.bend', 'NameFixture.bend', 'NameFixture.bend',
                   'def correct() -> Bool:\n  True{}\n', 'def correct() -> Bool:\n  False{}\n',
                   [4, 5, 6, 0, 1], [5, 5, 6, 0, 1], 'candidate_names',
                   'tests/bend_name_discipline_comparison.lean')
    check_mutation(command, environment, original, evidence / 'arity', 'Arity',
                   'ArityCandidate.bend', 'ArityCandidate.bend', 'ArityCandidate.bend',
                   'def index(b: Bool) -> Bool:\n  b\n', 'def index(b: Bool) -> Bool:\n  False{}\n',
                   [0, 1, 5], [0, 0, 5], 'candidate_indexed',
                   'tests/bend_arity_discipline_comparison.lean')
    (evidence / 'result.json').write_text(json.dumps({
        'sources': {p.relative_to(original).as_posix(): digest(p) for p in original.rglob('*.bend')},
        'discipline_laws_kernel_checked': True,
        'fixed_context_and_fragment_kernel_checked': True,
        'observations_agree': True,
        'name_and_index_mutations_rejected': True,
        'mathematical_correspondence': ['FormalCD.BendNameDiscipline', 'FormalCD.BendArityDiscipline',
                                        'FormalCD.BendDisciplineInterpretation'],
        'cross_language_equivalence_proved': False,
    }, indent=2) + '\n')
    print('Bend name/arity disciplines, fixed interpretation, Lean comparisons and mutations passed.', flush=True)
