"""Check group compilation, augmented gluing, relational group semantics, zero-arrow empty groups, and an overlap shared-identity mutation."""

import json
import re
import shutil
import stat

from parallel import run_tasks
from runtime import ROOT, digest
from support import check_only, run, verdict, verdict_bundle
from semantic_equality import observations


MODULES = (
    'Support.bend',
    'Groups.bend',
    'Semantics.bend',
    'Source.bend',
    'Candidate.bend',
    'Fixture.bend',
    'Comparison.bend',
    'LAWS.bend',
    'PROOF.bend',
)

LAWS = (
    'child_to',
    'child_of',
    'formula_valid',
    'complete_admitted',
    'complete_declarations_to',
    'complete_declarations_of',
    'group_declared',
    'group_owner_eq',
    'group_context_eq',
    'promote_embed',
    'group_label_unlabel',
    'complete_defaults',
    'glued_groups_well_formed',
    'glued_declarations_to',
    'glued_declarations_of',
    'glued_group_declared',
    'original_satisfaction_to',
    'original_satisfaction_of',
    'glued_model_to',
    'glued_model_of',
    'head_relation_to',
    'head_relation_of',
    'objects_interpret_to',
    'objects_interpret_of',
    'raw_satisfies_to',
    'raw_satisfies_of',
    'satisfies_of',
    'cert_satisfies_to',
    'cert_satisfies_of',
    'finite_bounds_to',
    'finite_bounds_of',
    'direct_child_to',
    'direct_child_of',
    'empty_children',
    'empty_holds_to',
    'empty_holds_of',
    'descend_groups_reduct',
    'generated_group_cert_to',
    'generated_group_of',
    'glued_group_of',
    'glued_group_cert_to',
    'descended_group_of',
    'descended_group_cert_to',
    'descended_model_to',
    'descended_model_of',
    'empty_no_support_arrows',
    'empty_no_role_maps',
    'candidate_selected_optional_fibers',
    'candidate_selected_exact',
    'observations',
)

EXPECTED = [
    1, 1, 1, 0, 1, 1, 1, 0, 0, 1, 1, 1, 1, 1, 1, 0, 0, 1, 0, 1,
    1, 0, 1, 1, 0, 1, 1, 0, 1, 0, 1, 1, 1, 1, 1,
]
MUTATED = [
    1, 1, 1, 0, 1, 1, 1, 0, 0, 1, 1, 1, 1, 1, 1, 0, 0, 1, 0, 1,
    1, 0, 1, 1, 0, 1, 1, 0, 1, 0, 1, 1, 1, 1, 0,
]
MUTATION_FILE = 'Clafer/compile_groups/Candidate.bend'


def source_snapshot(directory):
    """Pin every copied source file and mode, including immutable proof files."""
    return {path.relative_to(directory).as_posix():
            (digest(path), stat.S_IMODE(path.stat().st_mode))
            for path in directory.rglob('*') if path.is_file()}


def assert_single_mutation(before, after):
    if set(before) != set(after):
        raise RuntimeError('Compile groups mutation changed the source file inventory')
    changed = {name for name in before if before[name] != after[name]}
    if changed != {MUTATION_FILE} or before[MUTATION_FILE][1] != after[MUTATION_FILE][1]:
        raise RuntimeError(f'Compile groups mutation changed files outside its exact site: {sorted(changed)}')


# [itest->req~clafer-compile-groups~1]
def check_compile_groups(command, environment, out):
    evidence = out / 'compile-groups'
    evidence.mkdir()
    original = out / 'original'
    directory = original / 'Clafer/compile_groups'
    proof = directory / 'PROOF.bend'
    present = {path.name for path in directory.glob('*.bend')}
    if present != set(MODULES):
        raise RuntimeError(f'Compile groups module inventory differs: {sorted(present)}')
    declared = re.findall(r'^law ([A-Za-z_][A-Za-z_0-9]*):',
                          (directory / 'LAWS.bend').read_text(), re.MULTILINE)
    if len(declared) != len(LAWS) or set(declared) != set(LAWS):
        raise RuntimeError('Compile groups laws differ from the checked inventory')
    baseline = source_snapshot(original)
    mutant = evidence / 'mutant'
    shutil.copytree(original, mutant)
    candidate = mutant / MUTATION_FILE
    source = candidate.read_text()
    before = 'def preserve_shared_identity() -> Bool:\n  True{}'
    after = 'def preserve_shared_identity() -> Bool:\n  False{}'
    if source.count(before) != 1:
        raise RuntimeError('Missing unique compile groups mutation site')
    candidate.write_text(source.replace(before, after))
    assert_single_mutation(baseline, source_snapshot(mutant))

    def check_direct():
        book = evidence / 'proof.bendtt'
        run([*command, str(proof), '-o', str(book)], directory, environment, evidence / 'elaboration.log')
        exported = book.read_text()
        for name in LAWS:
            if not re.search(r'^LAWS_3a_' + name.replace('_', '__') + r' :', exported, re.MULTILINE):
                raise RuntimeError(f'Compile groups law absent from kernel input: {name}')
        if not re.search(r'^Comparison_3a_main :', exported, re.MULTILINE):
            raise RuntimeError('Comparison main absent from kernel input')
        direct = run([environment['BENDTT'], str(book)], evidence, environment, evidence / 'direct.log')
        if direct.strip() != 'ALL PROOFS CHECK':
            raise RuntimeError('Missing direct compile groups kernel verdict')

    mutant_files = ('Source.bend', 'Candidate.bend', 'Fixture.bend', 'Comparison.bend')
    results = run_tasks([
        lambda: verdict(command, proof, environment, evidence / 'proof.log'),
        lambda: check_only(command, directory / 'Comparison.bend', environment, evidence / 'comparison-proof.log'),
        check_direct,
        lambda: observations(command, environment, directory, evidence / 'bend.log', 'Comparison.bend'),
        lambda: json.loads(run(['lake', 'env', 'lean', '--run', 'tests/bend_compile_groups_comparison.lean'],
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
        raise RuntimeError('Bend, Lean and specified compile groups observations disagree')
    if observed != MUTATED or observed[:-1] != bend[:-1] or observed[-2] != 1 or observed[-1] != 0:
        raise RuntimeError('Mutation did not break shared-identity overlap while preserving optional fibers and remaining observations')
    if (not all(token in failure for token in ('SOME PROOFS FAIL', 'expected', 'observed'))
            or not re.search(r'Location: Laws\.candidate_selected_exact\b', failure)):
        raise RuntimeError('Compile groups mutation failed outside the selected shared-identity overlap law')
    assert_single_mutation(baseline, source_snapshot(mutant))
    if source_snapshot(original) != baseline:
        raise RuntimeError('Compile groups mutation altered the original source tree')
    verdict(command, proof, environment, evidence / 'restored-proof.log')
    (evidence / 'result.json').write_text(json.dumps({
        'sources': {p.relative_to(original).as_posix(): digest(p)
                    for p in original.rglob('*.bend')},
        'compile_groups_laws_kernel_checked': True,
        'observations_agree': True,
        'original_observations': bend,
        'mutant_observations': observed,
        'distinct_overlap_mutation_rejected': True,
        'mutant_optional_fibers_preserved': True,
        'whole_source_mutation_guard': True,
        'mathematical_correspondence': 'Clafer.BendCompileGroups',
        'cross_language_equivalence_proved': False,
    }, indent=2) + '\n')
    print('Bend compile groups, Lean comparison and overlap shared-identity mutation passed.', flush=True)
