"""Check canonical whole-model characterization and a typed zero-arity mutation."""

import json
import re
import shutil

from runtime import ROOT, digest
from support import run, verdict
from semantic_equality import observations


LAWS = (
    'interpretation_extra_respects',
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
    'interpretation_respects',
    'cases_declaration',
    'whole_entry',
    'whole_of_conditions',
    'whole_model',
    'whole_supported',
    'whole_separated',
    'whole_conditions',
    'whole_model_code',
    'candidate_model',
    'fixturesource_naming',
    'fixturesource_image_valid',
    'fixturesource_name_inputs',
    'fixtureresources_empty_inputs',
    'fixtureresources_repeated_inputs',
    'fixtureresources_zero_inputs',
    'fixtureresources_collision_inputs',
    'fixtureresources_candidate_inputs',
    'fixtureresources_candidate_full_admission',
    'candidate_valid',
    'candidate_arguments',
    'candidate_complete',
    'fixture_empty_conditions',
    'fixture_repeated_conditions',
    'fixture_empty_model',
    'fixture_repeated_model',
    'fixture_zero_rejected',
    'fixture_collision_rejected',
    'fixture_candidate_separated',
    'fixture_repeated_count',
    'fixture_repeated_targets_equal',
    'fixture_candidate_link_original',
    'fixture_candidate_roundtrip',
    'observations',
)


# [itest->req~formalcd-metamodel-realization~1]
# [itest->req~formalcd-realization-boundaries~1]
def check_canonical_model(command, environment, out):
    evidence = out / 'canonical_model'
    evidence.mkdir()
    original = out / 'original'
    directory = original / 'FormalCD/canonical_model'
    proof = directory / 'PROOF.bend'
    declared = set(re.findall(r'^law ([A-Za-z_][A-Za-z_0-9]*):',
                              (directory / 'LAWS.bend').read_text(), re.MULTILINE))
    if declared != set(LAWS):
        raise RuntimeError('CanonicalModel law declarations differ from the checked inventory')
    verdict(command, proof, environment, evidence / 'proof.log')
    book = evidence / 'proof.bendtt'
    run([*command, str(proof), '-o', str(book)], directory, environment, evidence / 'elaboration.log')
    exported = book.read_text()
    for name in LAWS:
        if not re.search(r'^LAWS_3a_' + name.replace('_', '__') + r' :', exported, re.MULTILINE):
            raise RuntimeError(f'CanonicalModel law absent from kernel input: {name}')
    direct = run([environment['BENDTT'], str(book)], evidence, environment, evidence / 'direct.log')
    if direct.strip() != 'ALL PROOFS CHECK':
        raise RuntimeError('Missing direct canonical_model kernel verdict')

    bend = observations(command, environment, directory, evidence / 'bend.log', 'Comparison.bend')
    lean = json.loads(run(['lake', 'env', 'lean', '--run', 'tests/bend_canonical_model_comparison.lean'],
                          ROOT, environment, evidence / 'lean.log'))
    if bend != lean or bend != [1, 1, 0, 0, 2, 1, 2]:
        raise RuntimeError('Bend, Lean and specified canonical_model observations disagree')

    mutant = evidence / 'mutant'
    shutil.copytree(original, mutant)
    fixture = mutant / 'FormalCD/canonical_model/Candidate.bend'
    source = fixture.read_text()
    before = 'def repeated() -> Bool:\n  True{}\n'
    if source.count(before) != 1:
        raise RuntimeError('Missing unique zero-arity mutation site')
    fixture.write_text(source.replace(before, 'def repeated() -> Bool:\n  False{}\n'))
    for path in original.rglob('*.bend'):
        relative = path.relative_to(original)
        if relative.as_posix() != 'FormalCD/canonical_model/Candidate.bend' and digest(mutant / relative) != digest(path):
            raise RuntimeError(f'CanonicalModel mutation changed {relative}')
    verdict(command, fixture, environment, evidence / 'mutant-context.log')
    verdict(command, fixture.parent / 'FixtureResources.bend', environment, evidence / 'mutant-admission.log')
    verdict(command, fixture.parent / 'Comparison.bend', environment, evidence / 'mutant-code.log')
    if observations(command, environment, fixture.parent, evidence / 'mutant-observations.log', 'Comparison.bend') != [1, 1, 0, 0, 2, 1, 0]:
        raise RuntimeError('Mutation did not change the actual argument occurrence count')
    failure = run([*command, str(fixture.parent / 'PROOF.bend'), '--verdict'], fixture.parent, environment,
                  evidence / 'mutation-proof.log', success=False)
    if not (all(token in failure for token in ('SOME PROOFS FAIL', 'expected', 'observed'))
            and any(name in failure for name in ('candidate_model', 'candidate__model'))):
        raise RuntimeError('CanonicalModel mutation failed outside the fixed whole-model law')
    verdict(command, proof, environment, evidence / 'restored-proof.log')
    (evidence / 'result.json').write_text(json.dumps({
        'sources': {p.relative_to(original).as_posix(): digest(p) for p in original.rglob('*.bend')},
        'canonical_model_laws_kernel_checked': True,
        'observations_agree': True,
        'zero_arity_mutation_rejected': True,
        'mutant_admission_retained': True,
        'mathematical_correspondence': 'FormalCD.BendCanonicalModel',
        'cross_language_equivalence_proved': False,
    }, indent=2) + '\n')
    print('Bend canonical whole-model characterization, Lean comparison and zero-arity mutation passed.', flush=True)
