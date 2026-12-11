"""Check structural Compile input contract, resolved family, canonical labels, and a direct-child head-vs-target mutation."""

import json
import re
import shutil
import stat

from parallel import run_tasks
from runtime import ROOT, digest
from support import check_only, run, verdict, verdict_bundle
from semantic_equality import observations


LAWS = (
    'lookup_resolve_id',
    'lookup_source_id_injective',
    'lookup_reference_kind',
    'family_group_preserved',
    'family_group_bounds_valid',
    'family_shape_preserved',
    'direct_child_head_injective',
    'compile_family_well_formed',
    'compile_naming',
    'compile_fresh_heads',
    'compile_names_preserved',
    'compile_referents_preserved',
    'input_reserved_user_rejected',
    'input_zero_map_rejected',
    'fixture_nested_repeated_names',
    'fixture_shared_target_distinct_dereferences',
    'fixture_empty_xor_no_direct_children',
    'fixture_nested_child_head_incidence',
    'fixture_reference_child_head_not_target',
    'fixture_zero_generic_accepted',
    'fixture_zero_attachment_rejected',
    'candidate_original_exact',
    'candidate_source_preserved',
    'candidate_mutated_rejected',
    'observations',
)

EXPECTED = [10, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 6]
MUTATED = [10, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 2]
MUTATION_FILE = 'Clafer/compile_structure/Candidate.bend'


def source_snapshot(directory):
    """Pin every copied source file and mode, including immutable proof files."""
    return {path.relative_to(directory).as_posix():
            (digest(path), stat.S_IMODE(path.stat().st_mode))
            for path in directory.rglob('*') if path.is_file()}


def assert_single_mutation(before, after):
    if set(before) != set(after):
        raise RuntimeError('Compile structure mutation changed the source file inventory')
    changed = {name for name in before if before[name] != after[name]}
    if changed != {MUTATION_FILE} or before[MUTATION_FILE][1] != after[MUTATION_FILE][1]:
        raise RuntimeError(f'Compile structure mutation changed files outside its exact site: {sorted(changed)}')


# [itest->req~clafer-mcs-disciplines~1]
# [itest->req~clafer-finite-traversal~1]
def check_compile_structure(command, environment, out):
    evidence = out / 'compile-structure'
    evidence.mkdir()
    original = out / 'original'
    directory = original / 'Clafer/compile_structure'
    proof = directory / 'PROOF.bend'
    declared = re.findall(r'^law ([A-Za-z_][A-Za-z_0-9]*):',
                          (directory / 'LAWS.bend').read_text(), re.MULTILINE)
    if len(declared) != len(LAWS) or set(declared) != set(LAWS):
        raise RuntimeError('Compile structure laws differ from the checked inventory')
    baseline = source_snapshot(original)
    mutant = evidence / 'mutant'
    shutil.copytree(original, mutant)
    candidate = mutant / MUTATION_FILE
    source = candidate.read_text()
    before = 'def preserve_child_head_target() -> Bool:\n  True{}'
    after = 'def preserve_child_head_target() -> Bool:\n  False{}'
    if source.count(before) != 1:
        raise RuntimeError('Missing unique compile structure mutation site')
    candidate.write_text(source.replace(before, after))
    assert_single_mutation(baseline, source_snapshot(mutant))

    def check_direct():
        book = evidence / 'proof.bendtt'
        run([*command, str(proof), '-o', str(book)], directory, environment, evidence / 'elaboration.log')
        exported = book.read_text()
        for name in LAWS:
            if not re.search(r'^LAWS_3a_' + name.replace('_', '__') + r' :', exported, re.MULTILINE):
                raise RuntimeError(f'Compile structure law absent from kernel input: {name}')
        if not re.search(r'^Comparison_3a_main :', exported, re.MULTILINE):
            raise RuntimeError('Comparison main absent from kernel input')
        direct = run([environment['BENDTT'], str(book)], evidence, environment, evidence / 'direct.log')
        if direct.strip() != 'ALL PROOFS CHECK':
            raise RuntimeError('Missing direct compile structure kernel verdict')

    mutant_files = ('Source.bend', 'Candidate.bend', 'Fixture.bend', 'Comparison.bend')
    results = run_tasks([
        lambda: verdict(command, proof, environment, evidence / 'proof.log'),
        lambda: check_only(command, directory / 'Comparison.bend', environment, evidence / 'comparison-proof.log'),
        check_direct,
        lambda: observations(command, environment, directory, evidence / 'bend.log', 'Comparison.bend'),
        lambda: json.loads(run(['lake', 'env', 'lean', '--run', 'tests/bend_compile_structure_comparison.lean'],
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
        raise RuntimeError('Bend, Lean and specified compile structure observations disagree')
    if observed != MUTATED or observed[:-1] != bend[:-1]:
        raise RuntimeError('Mutation did not alter the reference-child map target while preserving the remaining observations')
    if (not all(token in failure for token in ('SOME PROOFS FAIL', 'expected', 'observed'))
            or not re.search(r'Location: Laws\.candidate_original_exact\b', failure)):
        raise RuntimeError('Compile structure mutation failed outside the canonical direct-child map identity law')
    assert_single_mutation(baseline, source_snapshot(mutant))
    if source_snapshot(original) != baseline:
        raise RuntimeError('Compile structure mutation altered the original source tree')
    verdict(command, proof, environment, evidence / 'restored-proof.log')
    (evidence / 'result.json').write_text(json.dumps({
        'sources': {p.relative_to(original).as_posix(): digest(p)
                    for p in original.rglob('*.bend')},
        'compile_structure_laws_kernel_checked': True,
        'observations_agree': True,
        'original_observations': bend,
        'mutant_observations': observed,
        'reference_child_target_map_mutation_rejected': True,
        'mutant_owner_and_source_preserved': True,
        'whole_source_mutation_guard': True,
        'mathematical_correspondence': 'Clafer.BendCompileStructure',
        'cross_language_equivalence_proved': False,
    }, indent=2) + '\n')
    print('Bend compile structure, Lean comparison and reference-child head-map mutation passed.', flush=True)
