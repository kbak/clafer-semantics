"""Check full MCS formula banks, occurrence bags and a typed literal-key mutation."""

import json
import re
import shutil
import stat

from parallel import run_tasks
from runtime import ROOT, digest
from support import check_only, run, verdict, verdict_bundle
from semantic_equality import observations


LAWS = (
    'code_contains',
    'code_respects',
    'code_diagram',
    'bag_same_targets',
    'bag_refl',
    'bag_symm',
    'arguments_refl',
    'arguments_of_formula_same',
    'arguments_realizes',
    'bank_bindings',
    'bank_live',
    'bank_admit',
    'bank_declared_at',
    'wellformed_no_zero_arrow',
    'wellformed_formula_injective',
    'wellformed_well_formed_injective',
    'bundle_family_valid',
    'bundle_cojoining',
    'bundle_naming',
    'bundle_formulas_valid',
    'bundle_diagram',
    'bundle_model_diagram',
    'bundle_model_valid',
    'localbinding_row_at',
    'localbinding_local_valid',
    'localbinding_valid',
    'local_contains',
    'local_respects',
    'local_diagram',
    'local_translate_valid',
    'local_local_declared',
    'local_indexed',
    'candidate_wellformed',
    'familyvalidfixture_valid',
    'integrationfixture_valid',
    'integrationfixture_model',
    'integrationfixture_retained_code',
    'integrationfixture_local_declared',
    'integrationfixture_local_edge',
    'integrationfixture_local_source',
    'integrationfixture_local_target',
    'sourcefixture_signature',
    'sourcefixture_endpoints',
    'sourcefixture_binding_valid',
    'sourcefixture_formula_valid',
    'sourcefixture_arrows_distinct',
    'bankfixture_live',
    'bankfixture_bindings',
    'bankfixture_admission',
    'bagfixture_box',
    'movedfixture_live',
    'movedfixture_bindings',
    'movedfixture_admission',
    'movedfixture_same_bag',
    'movedfixture_rejected',
    'candidate_bindings_at',
    'candidate_owners_retained',
    'candidate_admission_at',
    'permutationfixture_valid',
    'permutationfixture_swapped_valid',
    'permutationfixture_bag',
    'permutationfixture_same_bag',
    'permutationfixture_not_indexed',
    'permutationfixture_admission',
    'permutationfixture_rejected',
    'positivefixture_different_forward',
    'positivefixture_different_backward',
    'positivefixture_key',
    'positivefixture_total',
    'positivefixture_valid',
    'zerofixture_valid',
    'zerofixture_admission',
    'zerofixture_no_argument',
    'zerofixture_literal_key',
    'zerofixture_rejected',
    'zerofixture_total_rejected',
    'evaluationfixture_occurrences_complete',
    'isolatedfixture_respects',
    'isolatedfixture_different',
    'fixture_repeated_images',
    'fixture_occurrences_distinct',
    'fixture_permutation_image',
    'fixture_declared',
    'fixture_wrong_isolated_not_declared',
    'observations',
)

EXPECTED = [1, 2, 1, 1, 1, 0, 0, 1, 0, 1, 1]
MUTATED = [1, 2, 1, 1, 1, 0, 0, 1, 0, 1, 0]
MUTATION_FILE = 'Clafer/mcs_formulas/Candidate.bend'



def source_snapshot(directory):
    """Pin every copied source file and mode, including immutable proof files."""
    return {path.relative_to(directory).as_posix():
            (digest(path), stat.S_IMODE(path.stat().st_mode))
            for path in directory.rglob('*') if path.is_file()}


def assert_single_mutation(before, after):
    if set(before) != set(after):
        raise RuntimeError('MCS literal key mutation changed the source file inventory')
    changed = {name for name in before if before[name] != after[name]}
    if changed != {MUTATION_FILE} or before[MUTATION_FILE][1] != after[MUTATION_FILE][1]:
        raise RuntimeError(f'MCS literal key mutation changed files outside its exact site: {sorted(changed)}')


# [itest->req~clafer-mcs-formulas~1]
def check_mcs_formulas(command, environment, out):
    evidence = out / 'mcs-formulas'
    evidence.mkdir()
    original = out / 'original'
    directory = original / 'Clafer/mcs_formulas'
    proof = directory / 'PROOF.bend'
    declared = re.findall(r'^law ([A-Za-z_][A-Za-z_0-9]*):',
                          (directory / 'LAWS.bend').read_text(), re.MULTILINE)
    if len(declared) != len(LAWS) or set(declared) != set(LAWS):
        raise RuntimeError('MCS formulas laws differ from the checked inventory')
    baseline = source_snapshot(original)
    mutant = evidence / 'mutant'
    shutil.copytree(original, mutant)
    candidate = mutant / MUTATION_FILE
    source = candidate.read_text()
    before = 'def separated_arguments() -> Bool:\n  True{}'
    after = 'def separated_arguments() -> Bool:\n  False{}'
    if source.count(before) != 1:
        raise RuntimeError('Missing unique argument-bank mutation site')
    candidate.write_text(source.replace(before, after))
    assert_single_mutation(baseline, source_snapshot(mutant))

    def check_direct():
        book = evidence / 'proof.bendtt'
        run([*command, str(proof), '-o', str(book)], directory, environment, evidence / 'elaboration.log')
        exported = book.read_text()
        for name in LAWS:
            if not re.search(r'^LAWS_3a_' + name.replace('_', '__') + r' :', exported, re.MULTILINE):
                raise RuntimeError(f'MCS formulas law absent from kernel input: {name}')
        if not re.search(r'^Comparison_3a_main :', exported, re.MULTILINE):
            raise RuntimeError('Comparison main absent from kernel input')
        direct = run([environment['BENDTT'], str(book)], evidence, environment, evidence / 'direct.log')
        if direct.strip() != 'ALL PROOFS CHECK':
            raise RuntimeError('Missing direct MCS formulas kernel verdict')

    mutant_files = ('Candidate.bend', 'SourceFixture.bend', 'BankFixture.bend', 'BagFixture.bend', 'MovedFixture.bend', 'PermutationFixture.bend', 'PositiveFixture.bend', 'ZeroFixture.bend', 'EvaluationFixture.bend', 'IsolatedFixture.bend', 'FamilyValidFixture.bend', 'IntegrationFixture.bend', 'Fixture.bend', 'Comparison.bend')
    results = run_tasks([
        lambda: verdict(command, proof, environment, evidence / 'proof.log'),
        lambda: check_only(command, directory / 'Comparison.bend', environment, evidence / 'comparison-proof.log'),
        check_direct,
        lambda: observations(command, environment, directory, evidence / 'bend.log', 'Comparison.bend'),
        lambda: json.loads(run(['lake', 'env', 'lean', '--run', 'tests/bend_mcs_formulas_comparison.lean'],
                               ROOT, environment, evidence / 'lean.log')),
        lambda: observations(command, environment, candidate.parent,
                             evidence / 'mutant-observations.log', 'Comparison.bend'),
        lambda: run([*command, str(candidate.parent / 'PROOF.bend'), '--verdict'],
                    candidate.parent, environment, evidence / 'mutation-proof.log', success=False),
        lambda: verdict_bundle(
            command, [candidate.parent / name for name in mutant_files],
            environment, evidence, evidence / 'mutant-bundle.log'),
    ])
    bend, lean, observed, failure = results[3], results[4], results[5], results[6]
    if bend != lean or bend != EXPECTED:
        raise RuntimeError('Bend, Lean and specified MCS formulas observations disagree')
    if observed != MUTATED or observed[:-1] != bend[:-1]:
        raise RuntimeError('Mutation did not change the actual argument image while preserving occurrence counts and isolated vertex assignments')
    if (not all(token in failure for token in ('SOME PROOFS FAIL', 'expected', 'observed'))
            or not re.search(r'Location: Laws\.candidate_wellformed\b', failure)):
        raise RuntimeError('MCS literal key mutation failed outside the fixed complete formula-bank validity law')
    assert_single_mutation(baseline, source_snapshot(mutant))
    if source_snapshot(original) != baseline:
        raise RuntimeError('MCS literal key mutation altered the original source tree')
    verdict(command, proof, environment, evidence / 'restored-proof.log')
    (evidence / 'result.json').write_text(json.dumps({
        'sources': {p.relative_to(original).as_posix(): digest(p)
                    for p in original.rglob('*.bend')},
        'mcs_formulas_laws_kernel_checked': True,
        'observations_agree': True,
        'original_observations': bend,
        'mutant_observations': observed,
        'literal_key_mutation_rejected': True,
        'mutant_graph_and_argument_counts_and_isolated_vertices_retained': True,
        'whole_source_mutation_guard': True,
        'mathematical_correspondence': 'Clafer.BendMCSFormulas',
        'cross_language_equivalence_proved': False,
    }, indent=2) + '\n')
    print('Bend MCS formulas, Lean comparison and literal key mutation passed.', flush=True)
