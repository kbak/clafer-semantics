"""Check closed canonical interpretation and a typed descriptor mutation."""

import json
import re
import shutil

from runtime import ROOT, digest
from support import run, verdict
from semantic_equality import observations


LAWS = (
    'projection_valid',
    'projection_forget_admission',
    'projection_forget_valid',
    'projection_same',
    'projection_restrict_exact',
    'lifted_introduce',
    'lifted_transport',
    'lifted_respects',
    'lifted_raw',
    'builtin_introduce',
    'builtin_raw',
    'builtin_respects',
    'name_introduce',
    'name_transport',
    'meaning_canonical',
    'meaning_missing',
    'meaning_transport',
    'missing_no_formula',
    'missing_replace',
    'interpretation_respects',
    'reference_restrict_valid',
    'reference_observed_refl',
    'default_source_exact',
    'default_target_exact',
    'default_incidence',
    'default_projected',
    'default_exact',
    'default_valid',
    'construct_context_valid',
    'construct_full_meaning',
    'declarations_declaration',
    'whole_entry',
    'whole_declared',
    'whole_of_conditions',
    'whole_model',
    'whole_supported',
    'whole_separated',
    'whole_conditions',
    'whole_model_code',
    'closeddefault_reference',
    'closeddefault_of_conditions',
    'closeddefault_model',
    'closeddefault_supported',
    'closeddefault_separated',
    'closeddefault_conditions',
    'candidate_model',
    'fixture_empty_admitted',
    'fixture_empty_holds',
    'fixture_empty_model',
    'fixture_repeated_admitted',
    'fixture_repeated_holds',
    'fixture_repeated_model',
    'fixture_zero_admitted',
    'fixture_zero_rejected',
    'fixture_collision_admitted',
    'fixture_collision_rejected',
    'candidate_names_valid',
    'candidate_arities_valid',
    'candidate_admitted',
    'candidate_context_valid',
    'candidate_view_admitted',
    'candidate_full_admitted',
    'referencefixture_projected',
    'referencefixture_valid',
    'minimalfixture_duplicate_valid',
    'minimalfixture_admitted',
    'minimalfixture_missing',
    'minimalviewfixture_context_valid',
    'minimalviewfixture_admitted',
    'minimalviewfixture_projected',
    'minimalviewfixture_meaning',
    'minimalviewfixture_noncanonical',
    'supportfixture_duplicate_valid',
    'supportfixture_admitted',
    'supportfixture_key_image_covered',
    'supportfixture_key_image_preserved',
    'supportfixture_target_by_original_key',
    'supportfixture_distinct_supports',
    'supportfixture_same_original_key',
    'supportfixture_missing_rejected',
    'supportfixture_discipline',
    'supportfixture_single',
    'supportviewfixture_context_valid',
    'supportviewfixture_realized',
    'supportviewfixture_duplicate_valid',
    'supportviewfixture_admitted',
    'supportviewfixture_projected',
    'supportviewfixture_same',
    'supportviewfixture_meaning',
    'observations',
)


# [itest->req~formalcd-metamodel-disciplines~1]
# [itest->req~formalcd-metamodel-realization~1]
# [itest->req~formalcd-realization-boundaries~1]
def check_closed_arity(command, environment, out):
    evidence = out / 'closed_arity'
    evidence.mkdir()
    original = out / 'original'
    directory = original / 'FormalCD/closed_arity'
    proof = directory / 'PROOF.bend'
    declared = set(re.findall(r'^law ([A-Za-z_][A-Za-z_0-9]*):',
                              (directory / 'LAWS.bend').read_text(), re.MULTILINE))
    if declared != set(LAWS):
        raise RuntimeError('Closed interpretation law declarations differ from the checked inventory')
    verdict(command, proof, environment, evidence / 'proof.log')
    book = evidence / 'proof.bendtt'
    run([*command, str(proof), '-o', str(book)], directory, environment, evidence / 'elaboration.log')
    exported = book.read_text()
    for name in LAWS:
        if not re.search(r'^LAWS_3a_' + name.replace('_', '__') + r' :', exported, re.MULTILINE):
            raise RuntimeError(f'Closed interpretation law absent from kernel input: {name}')
    direct = run([environment['BENDTT'], str(book)], evidence, environment, evidence / 'direct.log')
    if direct.strip() != 'ALL PROOFS CHECK':
        raise RuntimeError('Missing direct closed interpretation kernel verdict')

    bend = observations(command, environment, directory, evidence / 'bend.log', 'Comparison.bend')
    lean = json.loads(run(['lake', 'env', 'lean', '--run', 'tests/bend_closed_arity_comparison.lean'],
                          ROOT, environment, evidence / 'lean.log'))
    if bend != lean or bend != [1, 1, 0, 0, 2, 1, 1, 1, 1, 1]:
        raise RuntimeError('Bend, Lean and specified closed interpretation observations disagree')

    mutant = evidence / 'mutant'
    shutil.copytree(original, mutant)
    fixture = mutant / 'FormalCD/closed_arity/Candidate.bend'
    source = fixture.read_text()
    before = 'def canonical() -> Bool:\n  True{}'
    if source.count(before) != 1:
        raise RuntimeError('Missing unique canonical-descriptor mutation site')
    fixture.write_text(source.replace(before, 'def canonical() -> Bool:\n  False{}'))
    for path in original.rglob('*.bend'):
        relative = path.relative_to(original)
        if relative.as_posix() != 'FormalCD/closed_arity/Candidate.bend' and digest(mutant / relative) != digest(path):
            raise RuntimeError(f'Closed interpretation mutation changed {relative}')
    verdict(command, fixture, environment, evidence / 'mutant-context.log')
    verdict(command, fixture.parent / 'Fixture.bend', environment, evidence / 'mutant-admission.log')
    verdict(command, fixture.parent / 'Comparison.bend', environment, evidence / 'mutant-code.log')
    if observations(command, environment, fixture.parent, evidence / 'mutant-observations.log', 'Comparison.bend') != [1, 1, 0, 0, 2, 1, 1, 1, 0, 1]:
        raise RuntimeError('Mutation did not change the actual selected descriptor')
    failure = run([*command, str(fixture.parent / 'PROOF.bend'), '--verdict'], fixture.parent, environment,
                  evidence / 'mutation-proof.log', success=False)
    if not (all(token in failure for token in ('SOME PROOFS FAIL', 'expected', 'observed'))
            and any(name in failure for name in ('candidate_model', 'candidate__model'))):
        raise RuntimeError('Closed interpretation mutation failed outside the fixed whole-model law')
    verdict(command, proof, environment, evidence / 'restored-proof.log')
    (evidence / 'result.json').write_text(json.dumps({
        'sources': {p.relative_to(original).as_posix(): digest(p) for p in original.rglob('*.bend')},
        'closed_arity_laws_kernel_checked': True,
        'observations_agree': True,
        'descriptor_mutation_rejected': True,
        'mutant_admission_retained': True,
        'mathematical_correspondence': 'FormalCD.BendClosedArity',
        'cross_language_equivalence_proved': False,
    }, indent=2) + '\n')
    print('Bend closed canonical interpretation, Lean comparison and descriptor mutation passed.', flush=True)
