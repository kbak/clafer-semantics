"""Check constraint invariance, renaming, support, repeated maps, predicate meanings, and an external-domain mutation."""

import json
import re
import shutil
import stat

from parallel import run_tasks
from runtime import ROOT, digest
from support import check_only, run, verdict, verdict_bundle
from semantic_equality import observations


MODULES = (
    'Invariance.bend',
    'Renaming.bend',
    'Support.bend',
    'Predicate.bend',
    'Repeated.bend',
    'Candidate.bend',
    'Fixture.bend',
    'Comparison.bend',
    'LAWS.bend',
    'PROOF.bend',
)

LAWS = (
    'link_equiv_reduction_to',
    'link_equiv_reduction_of',
    'repeated_map_denotation_to',
    'repeated_map_denotation_of',
    'denote_congr_to',
    'denote_congr_of',
    'environment_congr_to',
    'environment_congr_of',
    'widening_path_irrelevant',
    'env_rename_lookup',
    'env_rename_push',
    'denote_rename_to',
    'denote_rename_of',
    'denote_support_congr_to',
    'denote_support_congr_of',
    'predicate_respects',
    'predicate_meaning_to',
    'predicate_meaning_of',
    'closed_constraint_to',
    'closed_constraint_of',
    'repeated_distinct_and_same_id',
    'repeated_same_links_and_meaning',
    'repeated_union_idempotent',
    'candidate_domains_well_typed',
    'candidate_predicate_holds',
    'observations',
)

EXPECTED = [1, 1, 1, 1, 1, 1, 1, 0, 1, 0, 1, 1, 1, 1]
MUTATED = [1, 1, 1, 1, 1, 1, 1, 0, 1, 0, 1, 1, 1, 0]
MUTATION_FILE = 'Clafer/constraint_predicates/Candidate.bend'


def source_snapshot(directory):
    """Pin every copied source file and mode, including immutable proof files."""
    return {path.relative_to(directory).as_posix():
            (digest(path), stat.S_IMODE(path.stat().st_mode))
            for path in directory.rglob('*') if path.is_file()}


def assert_single_mutation(before, after):
    if set(before) != set(after):
        raise RuntimeError('Constraint predicates mutation changed the source file inventory')
    changed = {name for name in before if before[name] != after[name]}
    if changed != {MUTATION_FILE} or before[MUTATION_FILE][1] != after[MUTATION_FILE][1]:
        raise RuntimeError(f'Constraint predicates mutation changed files outside its exact site: {sorted(changed)}')


# [itest->req~clafer-integer-extraction~1]
def check_constraint_predicates(command, environment, out):
    evidence = out / 'constraint-predicates'
    evidence.mkdir()
    original = out / 'original'
    directory = original / 'Clafer/constraint_predicates'
    proof = directory / 'PROOF.bend'
    present = {path.name for path in directory.glob('*.bend')}
    if present != set(MODULES):
        raise RuntimeError(f'Constraint predicates module inventory differs: {sorted(present)}')
    declared = re.findall(r'^law ([A-Za-z_][A-Za-z_0-9]*):',
                          (directory / 'LAWS.bend').read_text(), re.MULTILINE)
    if len(declared) != len(LAWS) or set(declared) != set(LAWS):
        raise RuntimeError('Constraint predicates laws differ from the checked inventory')
    baseline = source_snapshot(original)
    mutant = evidence / 'mutant'
    shutil.copytree(original, mutant)
    candidate = mutant / MUTATION_FILE
    source = candidate.read_text()
    before = 'def use_empty_external_domain() -> Bool:\n  True{}'
    after = 'def use_empty_external_domain() -> Bool:\n  False{}'
    if source.count(before) != 1:
        raise RuntimeError('Missing unique constraint predicates mutation site')
    candidate.write_text(source.replace(before, after))
    assert_single_mutation(baseline, source_snapshot(mutant))

    def check_direct():
        book = evidence / 'proof.bendtt'
        run([*command, str(proof), '-o', str(book)], directory, environment, evidence / 'elaboration.log')
        exported = book.read_text()
        for name in LAWS:
            if not re.search(r'^LAWS_3a_' + name.replace('_', '__') + r' :', exported, re.MULTILINE):
                raise RuntimeError(f'Constraint predicates law absent from kernel input: {name}')
        if not re.search(r'^Comparison_3a_main :', exported, re.MULTILINE):
            raise RuntimeError('Comparison main absent from kernel input')
        direct = run([environment['BENDTT'], str(book)], evidence, environment, evidence / 'direct.log')
        if direct.strip() != 'ALL PROOFS CHECK':
            raise RuntimeError('Missing direct constraint predicates kernel verdict')

    mutant_files = ('Candidate.bend', 'Fixture.bend', 'Comparison.bend')
    results = run_tasks([
        lambda: verdict(command, proof, environment, evidence / 'proof.log'),
        lambda: check_only(command, directory / 'Comparison.bend', environment, evidence / 'comparison-proof.log'),
        check_direct,
        lambda: observations(command, environment, directory, evidence / 'bend.log', 'Comparison.bend'),
        lambda: json.loads(run(['lake', 'env', 'lean', '--run', 'tests/bend_constraint_predicates_comparison.lean'],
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
        raise RuntimeError('Bend, Lean and specified constraint predicates observations disagree')
    if observed != MUTATED or observed[:-1] != bend[:-1] or observed[-2] != 1 or observed[-1] != 0:
        raise RuntimeError('Mutation did not break predicate holding while preserving domain typedness and remaining observations')
    if (not all(token in failure for token in ('SOME PROOFS FAIL', 'expected', 'observed'))
            or not re.search(r'Location: Laws\.candidate_predicate_holds\b', failure)):
        raise RuntimeError('Constraint predicates mutation failed outside the candidate predicate law')
    assert_single_mutation(baseline, source_snapshot(mutant))
    if source_snapshot(original) != baseline:
        raise RuntimeError('Constraint predicates mutation altered the original source tree')
    verdict(command, proof, environment, evidence / 'restored-proof.log')
    (evidence / 'result.json').write_text(json.dumps({
        'sources': {p.relative_to(original).as_posix(): digest(p)
                    for p in original.rglob('*.bend')},
        'constraint_predicates_laws_kernel_checked': True,
        'observations_agree': True,
        'original_observations': bend,
        'mutant_observations': observed,
        'external_domain_mutation_rejected': True,
        'mutant_domains_well_typed_preserved': True,
        'whole_source_mutation_guard': True,
        'mathematical_correspondence': 'Clafer.BendConstraintPredicates',
        'cross_language_equivalence_proved': False,
    }, indent=2) + '\n')
    print('Bend constraint predicates, Lean comparison and external-domain mutation passed.', flush=True)
