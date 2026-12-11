"""Check local Shape diagrams, exact full declarations and a typed key-binding permutation."""

import json
import re
import shutil
import stat

from parallel import run_tasks
from runtime import ROOT, digest
from support import check_only, run, verdict, verdict_bundle
from semantic_equality import observations


LAWS = (
    'names_valid_append',
    'names_append_text',
    'names_target_text',
    'names_append_same',
    'bindings_inverse_valid',
    'bindings_triangle_valid',
    'bindings_key_valid',
    'declarations_valid',
    'declarations_indexed',
    'declarations_respects',
    'metadata_no_inclusion',
    'metadata_naming',
    'metadata_live',
    'metadata_target_name',
    'basic_ordinary',
    'basic_well_formed',
    'basic_diagram',
    'basic_realization',
    'basic_supported_realization',
    'membership_key_binding',
    'membership_inverse_binding',
    'membership_key_conditions',
    'membership_inverse_conditions',
    'membership_inverse_declared',
    'membership_key_declared',
    'facts_inverse_left',
    'facts_inverse_right',
    'facts_inverse_head',
    'facts_inverse_parent',
    'facts_triangle_first',
    'facts_triangle_middle',
    'facts_triangle_last',
    'facts_triangle_head',
    'facts_triangle_deref',
    'facts_triangle_target',
    'facts_key_center',
    'facts_key_source',
    'facts_key_target',
    'facts_key_parent',
    'facts_key_deref',
    'facts_head_name',
    'facts_source_name',
    'facts_target_name',
    'facts_head_map_name',
    'facts_parent_map_name',
    'facts_deref_map_name',
    'candidate_declared',
    'bindingfixture_swapped_valid',
    'bindingfixture_key_valid',
    'bindingfixture_image_exact',
    'bindingfixture_swapped_not_same',
    'bindingfixture_root_key_valid',
    'negativefixture_swapped_rejected',
    'negativefixture_bag_target_not_set',
    'negativefixture_bag_no_key',
    'negativefixture_root_set_no_key',
    'negativefixture_empty_root_bank',
    'observationfixture_set_target_respects',
    'observationfixture_key_deref_respects',
    'fixture_declared',
    'fixture_diagram',
    'fixture_identity',
    'fixture_key_declared',
    'fixture_invalid_interval_diagram',
    'fixture_empty_name_diagram',
    'fixture_unicode_name_exact',
    'fixture_empty_name_exact',
    'fixture_inverse_image_exact',
    'fixture_triangle_image_exact',
    'observations',
)
EXPECTED = [1, 1, 1, 1, 1, 1, 0, 0, 0, 2, 2, 1, 1, 1, 1, 0, 3, 1]
MUTATED = [1, 1, 1, 1, 1, 1, 0, 0, 0, 2, 2, 1, 1, 1, 1, 0, 3, 2]
MUTATION_FILE = 'Clafer/shape_diagram/Candidate.bend'



def source_snapshot(directory):
    """Pin every copied source file and mode, including immutable proof files."""
    return {path.relative_to(directory).as_posix():
            (digest(path), stat.S_IMODE(path.stat().st_mode))
            for path in directory.rglob('*') if path.is_file()}


def assert_single_mutation(before, after):
    if set(before) != set(after):
        raise RuntimeError('Shape declaration permutation changed the source file inventory')
    changed = {name for name in before if before[name] != after[name]}
    if changed != {MUTATION_FILE} or before[MUTATION_FILE][1] != after[MUTATION_FILE][1]:
        raise RuntimeError(f'Shape declaration permutation changed files outside its exact site: {sorted(changed)}')


# [itest->req~clafer-individual-shapes~1]
def check_shape_diagrams(command, environment, out):
    evidence = out / 'shape-diagrams'
    evidence.mkdir()
    original = out / 'original'
    directory = original / 'Clafer/shape_diagram'
    proof = directory / 'PROOF.bend'
    declared = re.findall(r'^law ([A-Za-z_][A-Za-z_0-9]*):',
                          (directory / 'LAWS.bend').read_text(), re.MULTILINE)
    if len(declared) != len(LAWS) or set(declared) != set(LAWS):
        raise RuntimeError('Shape declaration laws differ from the checked inventory')
    baseline = source_snapshot(original)
    mutant = evidence / 'mutant'
    shutil.copytree(original, mutant)
    candidate = mutant / MUTATION_FILE
    source = candidate.read_text()
    before = 'def canonical() -> Bool:\n  True{}'
    after = 'def canonical() -> Bool:\n  False{}'
    if source.count(before) != 1:
        raise RuntimeError('Missing unique key-binding mutation site')
    candidate.write_text(source.replace(before, after))
    assert_single_mutation(baseline, source_snapshot(mutant))

    def check_direct():
        book = evidence / 'proof.bendtt'
        run([*command, str(proof), '-o', str(book)], directory, environment, evidence / 'elaboration.log')
        exported = book.read_text()
        for name in LAWS:
            if not re.search(r'^LAWS_3a_' + name.replace('_', '__') + r' :', exported, re.MULTILINE):
                raise RuntimeError(f'Shape declaration law absent from kernel input: {name}')
        if not re.search(r'^Comparison_3a_main :', exported, re.MULTILINE):
            raise RuntimeError('Comparison main absent from kernel input')
        direct = run([environment['BENDTT'], str(book)], evidence, environment, evidence / 'direct.log')
        if direct.strip() != 'ALL PROOFS CHECK':
            raise RuntimeError('Missing direct shape diagram kernel verdict')

    mutant_files = ('Candidate.bend', 'BindingFixture.bend', 'ObservationFixture.bend', 'NegativeFixture.bend', 'Fixture.bend', 'Comparison.bend')
    results = run_tasks([
        lambda: verdict(command, proof, environment, evidence / 'proof.log'),
        lambda: check_only(command, directory / 'Comparison.bend', environment, evidence / 'comparison-proof.log'),
        check_direct,
        lambda: observations(command, environment, directory, evidence / 'bend.log', 'Comparison.bend'),
        lambda: json.loads(run(['lake', 'env', 'lean', '--run', 'tests/bend_shape_diagrams_comparison.lean'],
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
        raise RuntimeError('Bend, Lean and specified shape diagram observations disagree')
    if observed != MUTATED or observed[:-1] != bend[:-1]:
        raise RuntimeError('Mutation did not change the actual key projection while preserving the local graphs, metadata and other declarations')
    if (not all(token in failure for token in ('SOME PROOFS FAIL', 'expected', 'observed'))
            or not re.search(r'Location: Laws\.candidate_declared\b', failure)):
        raise RuntimeError('Shape declaration permutation failed outside the fixed full declaration law')
    assert_single_mutation(baseline, source_snapshot(mutant))
    if source_snapshot(original) != baseline:
        raise RuntimeError('Shape declaration permutation altered the original source tree')
    verdict(command, proof, environment, evidence / 'restored-proof.log')
    (evidence / 'result.json').write_text(json.dumps({
        'sources': {p.relative_to(original).as_posix(): digest(p)
                    for p in original.rglob('*.bend')},
        'shape_diagrams_laws_kernel_checked': True,
        'observations_agree': True,
        'original_observations': bend,
        'mutant_observations': observed,
        'key_binding_permutation_rejected': True,
        'mutant_full_binding_valid_graph_and_metadata_retained': True,
        'whole_source_mutation_guard': True,
        'mathematical_correspondence': 'Clafer.BendShapeDiagrams',
        'cross_language_equivalence_proved': False,
    }, indent=2) + '\n')
    print('Bend local shape diagrams, Lean comparison and key-binding permutation passed.', flush=True)
