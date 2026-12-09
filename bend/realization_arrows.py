"""Check canonical realization spans, full binding and wrong-target mutation."""

import json
import re
import shutil

from runtime import ROOT, digest
from support import run, verdict
from semantic_equality import observations


LAWS = (
    'spans_original_valid',
    'spans_original_identity',
    'spans_function_valid',
    'actions_class_identity',
    'actions_map_identity',
    'actions_subset_identity',
    'actions_refine_value',
    'actions_refine_live',
    'functions_boxed_live',
    'functions_names_live',
    'functions_predicate_live',
    'predefined_names_live',
    'predefined_canonical_at',
    'arguments_valid',
    'arguments_exact_valid',
    'arguments_binding_target',
    'construct_source_exact',
    'construct_target_exact',
    'construct_incidence',
    'admission_arrow_valid',
    'admission_admission',
    'admission_binding',
    'inclusions_class_identity',
    'inclusions_map_identity',
    'inclusions_inclusion_identity',
    'inclusions_predefined_identity',
    'inclusions_singleton_identity',
    'inclusions_domain_identity',
    'inclusions_reserved_identity',
    'fixture_argument_target',
    'fixture_arguments',
    'fixture_canonical_binding',
    'fixture_formula_valid',
    'fixture_bank',
    'fixture_repeated_distinct',
    'fixture_repeated_targets',
    'fixture_name_arrows_distinct',
    'isolated_naming',
    'isolated_bank',
    'isolated_binding',
    'isolated_canonical_name',
    'isolated_name_target',
    'isolated_singleton_target',
    'isolated_empty_arguments',
    'candidate_binding',
    'observations',
)


# [itest->req~formalcd-metamodel-realization~1]
# [itest->req~formalcd-realization-boundaries~1]
# [itest->req~formalcd-naming~1]
def check_realization_arrows(command, environment, out):
    evidence = out / 'realization_arrows'
    evidence.mkdir()
    original = out / 'original'
    directory = original / 'FormalCD/encoding'
    proof = directory / 'PROOF.bend'
    declared = set(re.findall(r'^law ([A-Za-z_][A-Za-z_0-9]*):',
                              (directory / 'LAWS.bend').read_text(), re.MULTILINE))
    if declared != set(LAWS):
        raise RuntimeError('RealizationArrows law declarations differ from the checked inventory')
    verdict(command, proof, environment, evidence / 'proof.log')
    book = evidence / 'proof.bendtt'
    run([*command, str(proof), '-o', str(book)], directory, environment, evidence / 'elaboration.log')
    exported = book.read_text()
    for name in LAWS:
        if not re.search(r'^LAWS_3a_' + name.replace('_', '__') + r' :', exported, re.MULTILINE):
            raise RuntimeError(f'RealizationArrows law absent from kernel input: {name}')
    direct = run([environment['BENDTT'], str(book)], evidence, environment, evidence / 'direct.log')
    if direct.strip() != 'ALL PROOFS CHECK':
        raise RuntimeError('Missing direct realization_arrows kernel verdict')

    bend = observations(command, environment, directory, evidence / 'bend.log', 'Comparison.bend')
    lean = json.loads(run(['lake', 'env', 'lean', '--run', 'tests/bend_realization_arrows_comparison.lean'],
                          ROOT, environment, evidence / 'lean.log'))
    if bend != lean or bend != [0, 1, 0, 0, 1, 1, 1, 1, 1, 1]:
        raise RuntimeError('Bend, Lean and specified realization_arrows observations disagree')

    mutant = evidence / 'mutant'
    shutil.copytree(original, mutant)
    fixture = mutant / 'FormalCD/encoding/Candidate.bend'
    source = fixture.read_text()
    before = 'def evaluate(f: Unit, i: Bool) -> Bool:\n  False{}\n'
    if source.count(before) != 1:
        raise RuntimeError('Missing unique argument-target mutation site')
    fixture.write_text(source.replace(before, before.replace('False', 'True')))
    for path in original.rglob('*.bend'):
        relative = path.relative_to(original)
        if relative.as_posix() != 'FormalCD/encoding/Candidate.bend' and digest(mutant / relative) != digest(path):
            raise RuntimeError(f'RealizationArrows mutation changed {relative}')
    verdict(command, fixture.parent / 'Comparison.bend', environment, evidence / 'mutant-code.log')
    if observations(command, environment, fixture.parent, evidence / 'mutant-observations.log', 'Comparison.bend') != [0, 1, 1, 1, 1, 1, 1, 1, 1, 1]:
        raise RuntimeError('Mutation did not change the actual argument targets')
    failure = run([*command, str(fixture.parent / 'PROOF.bend'), '--verdict'], fixture.parent, environment,
                  evidence / 'mutation-proof.log', success=False)
    if not all(token in failure for token in
               ('SOME PROOFS FAIL', 'expected', 'observed', 'argument_target')):
        raise RuntimeError('RealizationArrows mutation failed outside the fixed full-binding target law')
    verdict(command, proof, environment, evidence / 'restored-proof.log')
    (evidence / 'result.json').write_text(json.dumps({
        'sources': {p.relative_to(original).as_posix(): digest(p) for p in original.rglob('*.bend')},
        'realization_arrows_laws_kernel_checked': True,
        'observations_agree': True,
        'argument_target_mutation_rejected': True,
        'mathematical_correspondence': 'FormalCD.BendRealizationArrows',
        'cross_language_equivalence_proved': False,
    }, indent=2) + '\n')
    print('Bend canonical spans and full binding, Lean comparison and argument-target mutation passed.', flush=True)
