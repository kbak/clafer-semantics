"""Check MCS metadata/default descent and a typed missing-default mutation."""

import json
import re
import shutil
import stat

from parallel import run_tasks
from runtime import ROOT, digest
from support import check_only, run, verdict, verdict_bundle
from semantic_equality import observations


LAWS = (
    'metadata_incidence',
    'metadata_compatible',
    'metadata_labeling',
    'metadata_kind_label',
    'naming_descend',
    'defaultimage_image_member',
    'defaultimage_transfer',
    'defaultimage_inclusion_at',
    'defaultimage_ordinary_at',
    'defaultimage_descend',
    'defaults_descend',
    'raw_raw',
    'raw_well_formed',
    'raw_complete',
    'raw_build',
    'raw_raw_metadata',
    'candidate_defaults',
    'richbankfixture_admission',
    'richbankfixture_valid',
    'richbankfixture_source_defaults',
    'richbankfixture_inclusion_present',
    'richbankfixture_bag_symbol',
    'richbankfixture_bag_set_rejected',
    'unarybankfixture_valid',
    'unarybankfixture_key',
    'metadatafixture_ordinary',
    'metadatafixture_compatible',
    'metadatafixture_source_naming',
    'metadatafixture_preserved',
    'bankfixture_admission',
    'bankfixture_key',
    'bankfixture_valid',
    'bankfixture_translated_admission',
    'bankfixture_translated_member',
    'bankfixture_hom',
    'positivefixture_ordinary_declared',
    'positivefixture_source_defaults',
    'positivefixture_target_defaults',
    'positivefixture_model',
    'positivefixture_diagram',
    'positivefixture_raw_valid',
    'setobserverfixture_respects',
    'setobserverfixture_refute',
    'negativefixture_missing_member',
    'negativefixture_defaults_rejected',
    'negativefixture_raw_rejected',
    'negativefixture_source_rejected',
    'conflictfixture_class_name_rejected',
    'conflictfixture_map_name_rejected',
    'conflictfixture_optional_annotation_rejected',
    'conflictfixture_registry_kinds_distinct',
    'conflictfixture_predefined_identity_rejected',
    'conflictfixture_mode_incidence',
    'conflictfixture_mode_rejected',
    'fixture_original_covered',
    'fixture_used_covered',
    'fixture_original_count',
    'fixture_used_count',
    'fixture_metadata_exact',
    'fixture_root_annotation',
    'fixture_user_annotation',
    'fixture_root_kind',
    'fixture_metadata_unchanged',
    'observations',
)

EXPECTED = [1, 1, 4, 3, 0, 0, 0, 0, 0, 0, 1, 1, 2, 1]
MUTATED = [1, 1, 4, 3, 0, 0, 0, 0, 0, 0, 1, 1, 2, 0]
MUTATION_FILE = 'Clafer/mcs_descent/Candidate.bend'



def source_snapshot(directory):
    """Pin every copied source file and mode, including immutable proof files."""
    return {path.relative_to(directory).as_posix():
            (digest(path), stat.S_IMODE(path.stat().st_mode))
            for path in directory.rglob('*') if path.is_file()}


def assert_single_mutation(before, after):
    if set(before) != set(after):
        raise RuntimeError('MCS effective-default mutation changed the source file inventory')
    changed = {name for name in before if before[name] != after[name]}
    if changed != {MUTATION_FILE} or before[MUTATION_FILE][1] != after[MUTATION_FILE][1]:
        raise RuntimeError(f'MCS effective-default mutation changed files outside its exact site: {sorted(changed)}')


# [itest->req~clafer-gluing-examples~1]
def check_mcs_descent(command, environment, out):
    evidence = out / 'mcs-descent'
    evidence.mkdir()
    original = out / 'original'
    directory = original / 'Clafer/mcs_descent'
    proof = directory / 'PROOF.bend'
    declared = re.findall(r'^law ([A-Za-z_][A-Za-z_0-9]*):',
                          (directory / 'LAWS.bend').read_text(), re.MULTILINE)
    if len(declared) != len(LAWS) or set(declared) != set(LAWS):
        raise RuntimeError('MCS metadata/default descent laws differ from the checked inventory')
    baseline = source_snapshot(original)
    mutant = evidence / 'mutant'
    shutil.copytree(original, mutant)
    candidate = mutant / MUTATION_FILE
    source = candidate.read_text()
    before = 'def complete() -> Bool:\n  True{}'
    after = 'def complete() -> Bool:\n  False{}'
    if source.count(before) != 1:
        raise RuntimeError('Missing unique effective-default mutation site')
    candidate.write_text(source.replace(before, after))
    assert_single_mutation(baseline, source_snapshot(mutant))

    def check_direct():
        book = evidence / 'proof.bendtt'
        run([*command, str(proof), '-o', str(book)], directory, environment, evidence / 'elaboration.log')
        exported = book.read_text()
        for name in LAWS:
            if not re.search(r'^LAWS_3a_' + name.replace('_', '__') + r' :', exported, re.MULTILINE):
                raise RuntimeError(f'MCS metadata/default descent law absent from kernel input: {name}')
        if not re.search(r'^Comparison_3a_main :', exported, re.MULTILINE):
            raise RuntimeError('Comparison main absent from kernel input')
        direct = run([environment['BENDTT'], str(book)], evidence, environment, evidence / 'direct.log')
        if direct.strip() != 'ALL PROOFS CHECK':
            raise RuntimeError('Missing direct MCS metadata/default descent kernel verdict')

    mutant_files = ('Candidate.bend', 'UnaryBankFixture.bend', 'SetObserverFixture.bend', 'MetadataFixture.bend', 'BankFixture.bend', 'PositiveFixture.bend', 'NegativeFixture.bend', 'ConflictFixture.bend', 'RichBankFixture.bend', 'Fixture.bend', 'Comparison.bend')
    results = run_tasks([
        lambda: verdict(command, proof, environment, evidence / 'proof.log'),
        lambda: check_only(command, directory / 'Comparison.bend', environment, evidence / 'comparison-proof.log'),
        check_direct,
        lambda: observations(command, environment, directory, evidence / 'bend.log', 'Comparison.bend'),
        lambda: json.loads(run(['lake', 'env', 'lean', '--run', 'tests/bend_mcs_descent_comparison.lean'],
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
        raise RuntimeError('Bend, Lean and specified MCS metadata/default descent observations disagree')
    if observed != MUTATED or observed[:-1] != bend[:-1]:
        raise RuntimeError('Mutation did not replace the actual right-parent SetValued formula with Total while preserving graph, metadata and declaration counts')
    if (not all(token in failure for token in ('SOME PROOFS FAIL', 'expected', 'observed'))
            or not re.search(r'Location: Laws\.candidate_defaults\b', failure)):
        raise RuntimeError('MCS effective-default mutation failed outside the fixed actual raw FormalCD validity law')
    assert_single_mutation(baseline, source_snapshot(mutant))
    if source_snapshot(original) != baseline:
        raise RuntimeError('MCS effective-default mutation altered the original source tree')
    verdict(command, proof, environment, evidence / 'restored-proof.log')
    (evidence / 'result.json').write_text(json.dumps({
        'sources': {p.relative_to(original).as_posix(): digest(p)
                    for p in original.rglob('*.bend')},
        'mcs_descent_laws_kernel_checked': True,
        'observations_agree': True,
        'original_observations': bend,
        'mutant_observations': observed,
        'missing_default_mutation_rejected': True,
        'mutant_source_structural_model_and_translated_bindings_admitted': True,
        'whole_source_mutation_guard': True,
        'exact_translated_declaration_image_retained': True,
        'mathematical_correspondence': 'Clafer.BendMCSDescent',
        'cross_language_equivalence_proved': False,
    }, indent=2) + '\n')
    print('Bend MCS metadata/default descent, Lean comparison and effective-default mutation passed.', flush=True)
