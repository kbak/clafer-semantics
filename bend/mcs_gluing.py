"""Check used-referent MCS gluing and an admitted labeling mutation."""

import json
import re
import shutil
import stat

from parallel import run_tasks
from runtime import ROOT, digest
from support import check_only, run, verdict, verdict_bundle
from semantic_equality import observations


LAWS = (
    'code_label_valid',
    'code_graph_valid',
    'identity_class_forward',
    'identity_class_backward',
    'identity_class_surjective',
    'identity_map_forward',
    'identity_map_backward',
    'identity_map_surjective',
    'endpoints_label',
    'endpoints_labeled_forward',
    'endpoints_labeled_backward',
    'translate_same',
    'translate_contains',
    'translate_observed',
    'translate_formula_valid',
    'translate_preserves',
    'translate_hom',
    'translate_admission',
    'translate_of_preimage',
    'translate_to_preimage',
    'translate_vertices',
    'translate_arrows',
    'translate_owners',
    'declarations_diagram',
    'declarations_admission',
    'declarations_label_hom',
    'declarations_declared_image',
    'declarations_image_declared',
    'candidate_identity',
    'familynamingfixture_family_valid',
    'familynamingfixture_naming_valid',
    'sourcefixture_endpoints',
    'sourcefixture_normalize',
    'labelfixture_source_factor',
    'labelfixture_target_factor',
    'labelfixture_incidence',
    'labelfixture_parents_distinct',
    'labelfixture_parent_names',
    'imagefixture_classes_valid',
    'imagefixture_maps_valid',
    'imagefixture_inputs',
    'imagefixture_label_valid',
    'imagefixture_graph_valid',
    'imagefixture_source_at',
    'imagefixture_target_at',
    'bankfixture_signature',
    'bankfixture_binding_valid',
    'bankfixture_formula_valid',
    'bankfixture_admission',
    'bankfixture_key',
    'bankfixture_total',
    'bankfixture_valid',
    'bankfixture_complete',
    'candidate_valid_at',
    'candidate_valid',
    'candidate_original_exact',
    'candidate_moved_rejected',
    'candidate_original_reflection',
    'candidate_moved_identifies',
    'candidate_moved_identity_rejected',
    'translationfixture_admission',
    'translationfixture_hom',
    'translationfixture_declared',
    'translationfixture_preimage',
    'translationfixture_head_collision',
    'translationfixture_head_bags',
    'translationfixture_heads_distinct',
    'translationfixture_translated_key_rejected',
    'translationfixture_candidate_admission',
    'translationfixture_image_member',
    'fixture_model',
    'fixture_class_merge',
    'fixture_classes_distinct',
    'fixture_head_merge',
    'fixture_parallel_sources',
    'fixture_parallel_targets',
    'fixture_parallel_distinct',
    'fixture_source_conflict',
    'fixture_target_conflict',
    'fixture_repeated_occurrences',
    'fixture_repeated_images',
    'fixture_isolated_retained',
    'observations',
)

EXPECTED = [1, 1, 1, 0, 0, 1, 2, 2, 1, 1, 0, 0, 1, 2]
MUTATED = [1, 1, 1, 0, 0, 1, 2, 2, 1, 1, 0, 0, 1, 1]
MUTATION_FILE = 'Clafer/mcs_gluing/Candidate.bend'



def source_snapshot(directory):
    """Pin every copied source file and mode, including immutable proof files."""
    return {path.relative_to(directory).as_posix():
            (digest(path), stat.S_IMODE(path.stat().st_mode))
            for path in directory.rglob('*') if path.is_file()}


def assert_single_mutation(before, after):
    if set(before) != set(after):
        raise RuntimeError('MCS label identity mutation changed the source file inventory')
    changed = {name for name in before if before[name] != after[name]}
    if changed != {MUTATION_FILE} or before[MUTATION_FILE][1] != after[MUTATION_FILE][1]:
        raise RuntimeError(f'MCS label identity mutation changed files outside its exact site: {sorted(changed)}')


# [itest->req~clafer-gluing-examples~1]
def check_mcs_gluing(command, environment, out):
    evidence = out / 'mcs-gluing'
    evidence.mkdir()
    original = out / 'original'
    directory = original / 'Clafer/mcs_gluing'
    proof = directory / 'PROOF.bend'
    declared = re.findall(r'^law ([A-Za-z_][A-Za-z_0-9]*):',
                          (directory / 'LAWS.bend').read_text(), re.MULTILINE)
    if len(declared) != len(LAWS) or set(declared) != set(LAWS):
        raise RuntimeError('MCS gluing laws differ from the checked inventory')
    baseline = source_snapshot(original)
    mutant = evidence / 'mutant'
    shutil.copytree(original, mutant)
    candidate = mutant / MUTATION_FILE
    source = candidate.read_text()
    before = 'def preserve_parents() -> Bool:\n  True{}'
    after = 'def preserve_parents() -> Bool:\n  False{}'
    if source.count(before) != 1:
        raise RuntimeError('Missing unique labeling mutation site')
    candidate.write_text(source.replace(before, after))
    assert_single_mutation(baseline, source_snapshot(mutant))

    def check_direct():
        book = evidence / 'proof.bendtt'
        run([*command, str(proof), '-o', str(book)], directory, environment, evidence / 'elaboration.log')
        exported = book.read_text()
        for name in LAWS:
            if not re.search(r'^LAWS_3a_' + name.replace('_', '__') + r' :', exported, re.MULTILINE):
                raise RuntimeError(f'MCS gluing law absent from kernel input: {name}')
        if not re.search(r'^Comparison_3a_main :', exported, re.MULTILINE):
            raise RuntimeError('Comparison main absent from kernel input')
        direct = run([environment['BENDTT'], str(book)], evidence, environment, evidence / 'direct.log')
        if direct.strip() != 'ALL PROOFS CHECK':
            raise RuntimeError('Missing direct MCS gluing kernel verdict')

    mutant_files = ('Candidate.bend', 'SourceFixture.bend', 'LabelFixture.bend', 'ImageFixture.bend', 'BankFixture.bend', 'TranslationFixture.bend', 'FamilyNamingFixture.bend', 'Fixture.bend', 'Comparison.bend')
    results = run_tasks([
        lambda: verdict(command, proof, environment, evidence / 'proof.log'),
        lambda: check_only(command, directory / 'Comparison.bend', environment, evidence / 'comparison-proof.log'),
        check_direct,
        lambda: observations(command, environment, directory, evidence / 'bend.log', 'Comparison.bend'),
        lambda: json.loads(run(['lake', 'env', 'lean', '--run', 'tests/bend_mcs_gluing_comparison.lean'],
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
        raise RuntimeError('Bend, Lean and specified MCS gluing observations disagree')
    if observed != MUTATED or observed[:-1] != bend[:-1]:
        raise RuntimeError('Mutation did not change the actual translated parent arrow while preserving the original image graph and other observations')
    if (not all(token in failure for token in ('SOME PROOFS FAIL', 'expected', 'observed'))
            or not re.search(r'Location: Laws\.candidate_identity\b', failure)):
        raise RuntimeError('MCS label identity mutation failed outside the fixed complete labeling identity law')
    assert_single_mutation(baseline, source_snapshot(mutant))
    if source_snapshot(original) != baseline:
        raise RuntimeError('MCS label identity mutation altered the original source tree')
    verdict(command, proof, environment, evidence / 'restored-proof.log')
    (evidence / 'result.json').write_text(json.dumps({
        'sources': {p.relative_to(original).as_posix(): digest(p)
                    for p in original.rglob('*.bend')},
        'mcs_gluing_laws_kernel_checked': True,
        'observations_agree': True,
        'original_observations': bend,
        'mutant_observations': observed,
        'label_identity_mutation_rejected': True,
        'mutant_fixed_target_graph_and_full_bindings_admitted': True,
        'whole_source_mutation_guard': True,
        'mutant_is_exact_image_presentation_claimed': False,
        'mathematical_correspondence': 'Clafer.BendMCSGluing',
        'cross_language_equivalence_proved': False,
    }, indent=2) + '\n')
    print('Bend MCS gluing, Lean comparison and label identity mutation passed.', flush=True)
