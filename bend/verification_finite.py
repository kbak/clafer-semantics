"""Check finite structural checker, soundness/completeness, finite-model representability, and a duplicate-collapse mutation."""

import json
import re
import shutil
import stat

from parallel import run_tasks
from runtime import ROOT, digest
from support import check_only, run, verdict, verdict_bundle
from semantic_equality import observations


MODULES = (
    'Candidate.bend',
    'Count.bend',
    'Checker.bend',
    'Correctness.bend',
    'Representation.bend',
    'Fixture.bend',
    'Comparison.bend',
    'LAWS.bend',
    'PROOF.bend',
)

LAWS = (
    'realize_admitted',
    'count_in_range_sound',
    'count_in_range_complete',
    'contains_fiber_in_range_to',
    'contains_fiber_in_range_of',
    'child_fiber_in_range_to',
    'child_fiber_in_range_of',
    'checks_sound',
    'checks_complete',
    'check_sound',
    'check_complete',
    'malformed_rejected',
    'failed_predicates_nil_to',
    'failed_predicates_nil_of',
    'supported_checker_compatibility_to',
    'supported_checker_compatibility_of',
    'realize_encode_equiv',
    'representable_to',
    'representable_of',
    'finite_model_representable',
    'fixture_bag_satisfies',
    'fixture_set_not_satisfies',
    'fixture_nested_satisfies',
    'fixture_nested_reachable',
    'fixture_unused_chain_satisfies',
    'fixture_overlapping_failed_predicates',
    'fixture_collapse_mutant_killed',
    'fixture_upper_bound_mutant_killed',
    'fixture_supported_checker_compat',
    'fixture_finite_model_representable',
    'observations',
)

EXPECTED = [0, 1, 1, 0, 0, 0, 0, 0, 1, 1, 1, 0, 1, 1, 0, 0, 0, 1, 0, 1, 0, 1, 1, 1, 0, 0, 1, 1, 0]
MUTATED = [0, 1, 1, 0, 0, 0, 0, 0, 1, 1, 1, 0, 1, 1, 0, 0, 0, 1, 0, 1, 0, 1, 1, 1, 0, 0, 1, 0, 1]
MUTATION_FILE = 'Clafer/verification_finite/Checker.bend'


def source_snapshot(directory):
    """Pin every copied source file and mode, including immutable proof files."""
    return {path.relative_to(directory).as_posix():
            (digest(path), stat.S_IMODE(path.stat().st_mode))
            for path in directory.rglob('*') if path.is_file()}


def assert_single_mutation(before, after):
    if set(before) != set(after):
        raise RuntimeError('Verification finite mutation changed the source file inventory')
    changed = {name for name in before if before[name] != after[name]}
    if changed != {MUTATION_FILE} or before[MUTATION_FILE][1] != after[MUTATION_FILE][1]:
        raise RuntimeError(f'Verification finite mutation changed files outside its exact site: {sorted(changed)}')


# [itest->req~clafer-finite-checker~1]
# [itest->req~clafer-checker-witnesses~1]
def check_verification_finite(command, environment, out):
    evidence = out / 'verification-finite'
    evidence.mkdir()
    original = out / 'original'
    directory = original / 'Clafer/verification_finite'
    proof = directory / 'PROOF.bend'
    present = {path.name for path in directory.glob('*.bend')}
    if present != set(MODULES):
        raise RuntimeError(f'Verification finite module inventory differs: {sorted(present)}')
    declared = re.findall(r'^law ([A-Za-z_][A-Za-z_0-9]*):',
                          (directory / 'LAWS.bend').read_text(), re.MULTILINE)
    if len(declared) != len(LAWS) or set(declared) != set(LAWS):
        raise RuntimeError('Verification finite laws differ from the checked inventory')
    baseline = source_snapshot(original)
    mutant = evidence / 'mutant'
    shutil.copytree(original, mutant)
    candidate = mutant / MUTATION_FILE
    source = candidate.read_text()
    before = 'def check(+n: Nat, +size: Nat, +m: Core.Core<n>, +c: Candidate.Candidate<n,size>) -> Bool:\n  check_occ(n,size,m,c)'
    after = 'def check(+n: Nat, +size: Nat, +m: Core.Core<n>, +c: Candidate.Candidate<n,size>) -> Bool:\n  check_collapsed(n,size,m,c)'
    if source.count(before) != 1:
        raise RuntimeError('Missing unique verification finite mutation site')
    candidate.write_text(source.replace(before, after))
    assert_single_mutation(baseline, source_snapshot(mutant))

    def check_direct():
        book = evidence / 'proof.bendtt'
        run([*command, str(proof), '-o', str(book)], directory, environment, evidence / 'elaboration.log')
        exported = book.read_text()
        for name in LAWS:
            if not re.search(r'^LAWS_3a_' + name.replace('_', '__') + r' :', exported, re.MULTILINE):
                raise RuntimeError(f'Verification finite law absent from kernel input: {name}')
        if not re.search(r'^Comparison_3a_main :', exported, re.MULTILINE):
            raise RuntimeError('Comparison main absent from kernel input')
        direct = run([environment['BENDTT'], str(book)], evidence, environment, evidence / 'direct.log')
        if direct.strip() != 'ALL PROOFS CHECK':
            raise RuntimeError('Missing direct verification finite kernel verdict')

    mutant_files = (
        'Candidate.bend',
        'Count.bend',
        'Checker.bend',
        'Correctness.bend',
        'Representation.bend',
        'Fixture.bend',
        'Comparison.bend',
    )
    results = run_tasks([
        lambda: verdict(command, proof, environment, evidence / 'proof.log'),
        lambda: check_only(command, directory / 'Comparison.bend', environment, evidence / 'comparison-proof.log'),
        check_direct,
        lambda: observations(command, environment, directory, evidence / 'bend.log', 'Comparison.bend'),
        lambda: json.loads(run(['lake', 'env', 'lean', '--run', 'tests/bend_verification_finite_comparison.lean'],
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
        raise RuntimeError('Bend, Lean and specified verification finite observations disagree')
    if observed != MUTATED or observed[:-2] != bend[:-2] or observed[-2] != 0 or observed[-1] != 1:
        raise RuntimeError(
            'Duplicate-collapse mutation did not break both completeness and soundness on bag '
            'while preserving the remaining observations')
    if (not all(token in failure for token in ('SOME PROOFS FAIL', 'expected', 'observed'))
            or not re.search(r'Location: Laws\.check_sound\b', failure)):
        raise RuntimeError('Verification finite mutation failed outside the checker soundness law')
    assert_single_mutation(baseline, source_snapshot(mutant))
    if source_snapshot(original) != baseline:
        raise RuntimeError('Verification finite mutation altered the original source tree')
    verdict(command, proof, environment, evidence / 'restored-proof.log')
    (evidence / 'result.json').write_text(json.dumps({
        'sources': {p.relative_to(original).as_posix(): digest(p)
                    for p in original.rglob('*.bend')},
        'verification_finite_laws_kernel_checked': True,
        'observations_agree': True,
        'original_observations': bend,
        'mutant_observations': observed,
        'duplicate_collapse_mutation_rejected': True,
        'mutant_other_observations_preserved': True,
        'whole_source_mutation_guard': True,
        'mathematical_correspondence': 'Clafer.BendVerificationFinite',
        'cross_language_equivalence_proved': False,
    }, indent=2) + '\n')
    print('Bend finite verification checker, Lean comparison and duplicate-collapse mutation passed.', flush=True)
