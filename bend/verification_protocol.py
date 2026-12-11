"""Check raw-table verification protocol, checked core admission, and a duplicate-link acceptance mutation."""

import json
import re
import shutil
import stat

from parallel import run_tasks
from runtime import ROOT, digest
from support import check_only, run, verdict, verdict_bundle
from semantic_equality import observations


MODULES = (
    'Protocol.bend',
    'Admission.bend',
    'Candidate.bend',
    'Fixture.bend',
    'Comparison.bend',
    'LAWS.bend',
    'PROOF.bend',
)

LAWS = (
    'decode_root',
    'decode_members_to',
    'decode_members_of',
    'decode_containment_to',
    'decode_containment_of',
    'decode_references_to',
    'decode_references_of',
    'object_labels_left',
    'object_labels_right',
    'member_row_preserved',
    'link_row_indices',
    'tuple_identity',
    'duplicate_objects_rejected',
    'missing_root_rejected',
    'ill_typed_rejected',
    'verify_valid',
    'verify_sound',
    'verify_complete',
    'verify_violation_sound',
    'verify_violation_complete',
    'success_tables_valid',
    'malformed_tables_rejected',
    'unused_propagates',
    'admitted_supported',
    'admitted_well_formed',
    'certificate_exists',
    'unsupported_rejected',
    'run_sound',
    'run_complete',
    'fixture_refs_admitted',
    'fixture_unused_chain_admitted',
    'fixture_protocol_accepts',
    'fixture_protocol_set_violates',
    'fixture_overlap_protocol_violates',
    'fixture_separate_trees_overlap_violates',
    'fixture_separate_trees_distinct_satisfy',
    'fixture_malformed_and_core_rejections',
    'candidate_selected_exact',
    'observations',
)

EXPECTED = [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1]
MUTATED = [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0]
MUTATION_FILE = 'Clafer/verification_protocol/Candidate.bend'


def source_snapshot(directory):
    """Pin every copied source file and mode, including immutable proof files."""
    return {path.relative_to(directory).as_posix():
            (digest(path), stat.S_IMODE(path.stat().st_mode))
            for path in directory.rglob('*') if path.is_file()}


def assert_single_mutation(before, after):
    if set(before) != set(after):
        raise RuntimeError('Verification protocol mutation changed the source file inventory')
    changed = {name for name in before if before[name] != after[name]}
    if changed != {MUTATION_FILE} or before[MUTATION_FILE][1] != after[MUTATION_FILE][1]:
        raise RuntimeError(f'Verification protocol mutation changed files outside its exact site: {sorted(changed)}')


# [itest->req~clafer-finite-checker~1]
# [itest->req~clafer-effective-core~1]
# [itest->req~clafer-checker-witnesses~1]
def check_verification_protocol(command, environment, out):
    evidence = out / 'verification-protocol'
    evidence.mkdir()
    original = out / 'original'
    directory = original / 'Clafer/verification_protocol'
    proof = directory / 'PROOF.bend'
    present = {path.name for path in directory.glob('*.bend')}
    if present != set(MODULES):
        raise RuntimeError(f'Verification protocol module inventory differs: {sorted(present)}')
    declared = re.findall(r'^law ([A-Za-z_][A-Za-z_0-9]*):',
                          (directory / 'LAWS.bend').read_text(), re.MULTILINE)
    if len(declared) != len(LAWS) or set(declared) != set(LAWS):
        raise RuntimeError('Verification protocol laws differ from the checked inventory')
    baseline = source_snapshot(original)
    mutant = evidence / 'mutant'
    shutil.copytree(original, mutant)
    candidate = mutant / MUTATION_FILE
    source = candidate.read_text()
    before = 'def reject_duplicate_links() -> Bool:\n  True{}'
    after = 'def reject_duplicate_links() -> Bool:\n  False{}'
    if source.count(before) != 1:
        raise RuntimeError('Missing unique verification protocol mutation site')
    candidate.write_text(source.replace(before, after))
    assert_single_mutation(baseline, source_snapshot(mutant))

    def check_direct():
        book = evidence / 'proof.bendtt'
        run([*command, str(proof), '-o', str(book)], directory, environment, evidence / 'elaboration.log')
        exported = book.read_text()
        for name in LAWS:
            if not re.search(r'^LAWS_3a_' + name.replace('_', '__') + r' :', exported, re.MULTILINE):
                raise RuntimeError(f'Verification protocol law absent from kernel input: {name}')
        if not re.search(r'^Comparison_3a_main :', exported, re.MULTILINE):
            raise RuntimeError('Comparison main absent from kernel input')
        direct = run([environment['BENDTT'], str(book)], evidence, environment, evidence / 'direct.log')
        if direct.strip() != 'ALL PROOFS CHECK':
            raise RuntimeError('Missing direct verification protocol kernel verdict')

    mutant_files = (
        'Protocol.bend',
        'Admission.bend',
        'Candidate.bend',
        'Fixture.bend',
        'Comparison.bend',
    )
    results = run_tasks([
        lambda: verdict(command, proof, environment, evidence / 'proof.log'),
        lambda: check_only(command, directory / 'Comparison.bend', environment, evidence / 'comparison-proof.log'),
        check_direct,
        lambda: observations(command, environment, directory, evidence / 'bend.log', 'Comparison.bend'),
        lambda: json.loads(run(['lake', 'env', 'lean', '--run', 'tests/bend_verification_protocol_comparison.lean'],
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
        raise RuntimeError('Bend, Lean and specified verification protocol observations disagree')
    if observed != MUTATED or observed[:-1] != bend[:-1] or observed[-1] != 0:
        raise RuntimeError(
            'Duplicate-link mutation did not break duplicate-link rejection '
            'while preserving the remaining observations')
    if (not all(token in failure for token in ('SOME PROOFS FAIL', 'expected', 'observed'))
            or not re.search(r'Location: Laws\.candidate_selected_exact\b', failure)):
        raise RuntimeError('Verification protocol mutation failed outside the candidate exactness law')
    assert_single_mutation(baseline, source_snapshot(mutant))
    if source_snapshot(original) != baseline:
        raise RuntimeError('Verification protocol mutation altered the original source tree')
    verdict(command, proof, environment, evidence / 'restored-proof.log')
    (evidence / 'result.json').write_text(json.dumps({
        'sources': {p.relative_to(original).as_posix(): digest(p)
                    for p in original.rglob('*.bend')},
        'verification_protocol_laws_kernel_checked': True,
        'observations_agree': True,
        'original_observations': bend,
        'mutant_observations': observed,
        'duplicate_link_mutation_rejected': True,
        'mutant_other_observations_preserved': True,
        'whole_source_mutation_guard': True,
        'mathematical_correspondence': 'Clafer.BendVerificationProtocol',
        'cross_language_equivalence_proved': False,
    }, indent=2) + '\n')
    print('Bend verification protocol, Lean comparison and duplicate-link mutation passed.', flush=True)
