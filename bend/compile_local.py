"""Check generated local declaration bank, permutation-invariant keys, and a parallel-role mutation."""

import json
import re
import shutil
import stat

from runtime import ROOT, digest
from support import run, verdict
from semantic_equality import observations


LAWS = (
    'id_same_set_valued',
    'id_same_inverse',
    'id_same_commutation',
    'id_same_key',
    'id_empty_owner_no_local',
    'bank_admission',
    'key_arg',
    'key_argument_owner',
    'key_same_bag_owner',
    'key_unique',
    'key_well_formed',
    'inventory_inclusion_complete',
    'inventory_local_complete',
    'inventory_classify',
    'candidate_bank_exact',
    'candidate_key_valid',
    'fixture_admitted',
    'fixture_well_formed',
    'fixture_all_six_classified',
    'fixture_bag_target_not_ordinary',
    'fixture_bag_no_key',
    'fixture_root_no_local',
    'fixture_parallel_same_endpoints',
    'fixture_parallel_maps_distinct',
    'fixture_permuted_ordered_rejected',
    'fixture_permuted_same_bag',
    'fixture_changed_bag_rejected',
    'fixture_changed_formula_rejected',
    'observations',
)

EXPECTED = [1, 1, 1, 2, 3, 1, 1, 0, 0, 0, 0, 0, 1, 0, 3]
MUTATED = [1, 1, 1, 2, 3, 1, 1, 0, 0, 0, 0, 0, 1, 0, 1]
MUTATION_FILE = 'Clafer/compile_local/Candidate.bend'


def source_snapshot(directory):
    """Pin every copied source file and mode, including immutable proof files."""
    return {path.relative_to(directory).as_posix():
            (digest(path), stat.S_IMODE(path.stat().st_mode))
            for path in directory.rglob('*') if path.is_file()}


def assert_single_mutation(before, after):
    if set(before) != set(after):
        raise RuntimeError('Compile local bank mutation changed the source file inventory')
    changed = {name for name in before if before[name] != after[name]}
    if changed != {MUTATION_FILE} or before[MUTATION_FILE][1] != after[MUTATION_FILE][1]:
        raise RuntimeError(f'Compile local bank mutation changed files outside its exact site: {sorted(changed)}')


# [itest->req~clafer-mcs-formulas~1]
# [itest->req~clafer-individual-shapes~1]
def check_compile_local(command, environment, out):
    evidence = out / 'compile-local'
    evidence.mkdir()
    original = out / 'original'
    directory = original / 'Clafer/compile_local'
    proof = directory / 'PROOF.bend'
    declared = re.findall(r'^law ([A-Za-z_][A-Za-z_0-9]*):',
                          (directory / 'LAWS.bend').read_text(), re.MULTILINE)
    if len(declared) != len(LAWS) or set(declared) != set(LAWS):
        raise RuntimeError('Compile local bank laws differ from the checked inventory')
    verdict(command, proof, environment, evidence / 'proof.log')
    verdict(command, directory / 'Comparison.bend', environment, evidence / 'comparison-proof.log')
    book = evidence / 'proof.bendtt'
    run([*command, str(proof), '-o', str(book)], directory, environment, evidence / 'elaboration.log')
    exported = book.read_text()
    for name in LAWS:
        if not re.search(r'^LAWS_3a_' + name.replace('_', '__') + r' :', exported, re.MULTILINE):
            raise RuntimeError(f'Compile local bank law absent from kernel input: {name}')
    direct = run([environment['BENDTT'], str(book)], evidence, environment, evidence / 'direct.log')
    if direct.strip() != 'ALL PROOFS CHECK':
        raise RuntimeError('Missing direct compile local bank kernel verdict')

    bend = observations(command, environment, directory, evidence / 'bend.log', 'Comparison.bend')
    lean = json.loads(run(['lake', 'env', 'lean', '--run', 'tests/bend_compile_local_comparison.lean'],
                          ROOT, environment, evidence / 'lean.log'))
    if bend != lean or bend != EXPECTED:
        raise RuntimeError('Bend, Lean and specified compile local bank observations disagree')

    baseline = source_snapshot(original)
    mutant = evidence / 'mutant'
    shutil.copytree(original, mutant)
    candidate = mutant / MUTATION_FILE
    source = candidate.read_text()
    before = 'def preserve_deref_role() -> Bool:\n  True{}'
    after = 'def preserve_deref_role() -> Bool:\n  False{}'
    if source.count(before) != 1:
        raise RuntimeError('Missing unique compile local bank mutation site')
    candidate.write_text(source.replace(before, after))
    assert_single_mutation(baseline, source_snapshot(mutant))
    for filename in ('Source.bend', 'Candidate.bend', 'Fixture.bend', 'Comparison.bend'):
        verdict(command, candidate.parent / filename, environment,
                evidence / ('mutant-' + filename.removesuffix('.bend').lower() + '.log'))
    observed = observations(command, environment, candidate.parent,
                            evidence / 'mutant-observations.log', 'Comparison.bend')
    if observed != MUTATED or observed[:-1] != bend[:-1]:
        raise RuntimeError('Mutation did not alter the parallel key-leg role while preserving the remaining observations')
    failure = run([*command, str(candidate.parent / 'PROOF.bend'), '--verdict'],
                  candidate.parent, environment, evidence / 'mutation-proof.log', success=False)
    if (not all(token in failure for token in ('SOME PROOFS FAIL', 'expected', 'observed'))
            or not re.search(r'Location: Laws\.candidate_bank_exact\b', failure)):
        raise RuntimeError('Compile local bank mutation failed outside the canonical key-formula identity law')
    assert_single_mutation(baseline, source_snapshot(mutant))
    if source_snapshot(original) != baseline:
        raise RuntimeError('Compile local bank mutation altered the original source tree')
    verdict(command, proof, environment, evidence / 'restored-proof.log')
    (evidence / 'result.json').write_text(json.dumps({
        'sources': {p.relative_to(original).as_posix(): digest(p)
                    for p in original.rglob('*.bend')},
        'compile_local_laws_kernel_checked': True,
        'observations_agree': True,
        'original_observations': bend,
        'mutant_observations': observed,
        'parallel_role_mutation_rejected': True,
        'mutant_realization_admitted': True,
        'whole_source_mutation_guard': True,
        'mathematical_correspondence': 'Clafer.BendCompileLocal',
        'cross_language_equivalence_proved': False,
    }, indent=2) + '\n')
    print('Bend compile local bank, Lean comparison and parallel-role mutation passed.', flush=True)
