"""Check typed resolved core constraints, path navigation, formula bindings, and a shadowed-binder mutation."""

import json
import re
import shutil
import stat

from parallel import run_tasks
from runtime import ROOT, digest
from support import check_only, run, verdict, verdict_bundle
from semantic_equality import observations


LAWS = (
    'scope_fresh_disjoint',
    'scope_var_closed',
    'scope_var_index_lt',
    'scope_var_lookup',
    'path_navigate_nil',
    'signature_arity_valid',
    'constraint_formula_symbol',
    'constraint_formula_binding',
    'constraint_formula_valid',
    'candidate_constraint_exact',
    'candidate_input_valid',
    'fixture_shadowed_name_keeps_ids',
    'fixture_outer_variable_position',
    'fixture_outer_lookup_recovers_b',
    'fixture_path_len_exact',
    'fixture_constraint_input_valid',
    'fixture_external_input_valid',
    'fixture_full_graph_binding',
    'fixture_sample_formula_valid',
    'fixture_closed_var_rejected',
    'fixture_duplicate_binder_id_rejected',
    'fixture_non_primitive_integer_of_rejected',
    'fixture_mismatched_path_step_rejected',
    'fixture_wrong_locals_order_rejected',
    'fixture_mutated_capture_rejected',
    'observations',
)

EXPECTED = [1, 1, 3, 1, 1, 1, 1, 0, 0, 0, 0, 0, 1]
MUTATED = [1, 1, 3, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0]
MUTATION_FILE = 'Clafer/constraint_typing/Candidate.bend'


def source_snapshot(directory):
    """Pin every copied source file and mode, including immutable proof files."""
    return {path.relative_to(directory).as_posix():
            (digest(path), stat.S_IMODE(path.stat().st_mode))
            for path in directory.rglob('*') if path.is_file()}


def assert_single_mutation(before, after):
    if set(before) != set(after):
        raise RuntimeError('Constraint typing mutation changed the source file inventory')
    changed = {name for name in before if before[name] != after[name]}
    if changed != {MUTATION_FILE} or before[MUTATION_FILE][1] != after[MUTATION_FILE][1]:
        raise RuntimeError(f'Constraint typing mutation changed files outside its exact site: {sorted(changed)}')


# [itest->req~clafer-constraint-boundary~1]
# [itest->req~clafer-integer-extraction~1]
def check_constraint_typing(command, environment, out):
    evidence = out / 'constraint-typing'
    evidence.mkdir()
    original = out / 'original'
    directory = original / 'Clafer/constraint_typing'
    proof = directory / 'PROOF.bend'
    declared = re.findall(r'^law ([A-Za-z_][A-Za-z_0-9]*):',
                          (directory / 'LAWS.bend').read_text(), re.MULTILINE)
    if len(declared) != len(LAWS) or set(declared) != set(LAWS):
        raise RuntimeError('Constraint typing laws differ from the checked inventory')
    baseline = source_snapshot(original)
    mutant = evidence / 'mutant'
    shutil.copytree(original, mutant)
    candidate = mutant / MUTATION_FILE
    source = candidate.read_text()
    before = 'def preserve_outer_binder() -> Bool:\n  True{}'
    after = 'def preserve_outer_binder() -> Bool:\n  False{}'
    if source.count(before) != 1:
        raise RuntimeError('Missing unique constraint typing mutation site')
    candidate.write_text(source.replace(before, after))
    assert_single_mutation(baseline, source_snapshot(mutant))

    def check_direct():
        book = evidence / 'proof.bendtt'
        run([*command, str(proof), '-o', str(book)], directory, environment, evidence / 'elaboration.log')
        exported = book.read_text()
        for name in LAWS:
            if not re.search(r'^LAWS_3a_' + name.replace('_', '__') + r' :', exported, re.MULTILINE):
                raise RuntimeError(f'Constraint typing law absent from kernel input: {name}')
        if not re.search(r'^Comparison_3a_main :', exported, re.MULTILINE):
            raise RuntimeError('Comparison main absent from kernel input')
        direct = run([environment['BENDTT'], str(book)], evidence, environment, evidence / 'direct.log')
        if direct.strip() != 'ALL PROOFS CHECK':
            raise RuntimeError('Missing direct constraint typing kernel verdict')

    mutant_files = ('Source.bend', 'Candidate.bend', 'Fixture.bend', 'Comparison.bend')
    results = run_tasks([
        lambda: verdict(command, proof, environment, evidence / 'proof.log'),
        lambda: check_only(command, directory / 'Comparison.bend', environment, evidence / 'comparison-proof.log'),
        check_direct,
        lambda: observations(command, environment, directory, evidence / 'bend.log', 'Comparison.bend'),
        lambda: json.loads(run(['lake', 'env', 'lean', '--run', 'tests/bend_constraint_typing_comparison.lean'],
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
        raise RuntimeError('Bend, Lean and specified constraint typing observations disagree')
    if observed != MUTATED or observed[:-1] != bend[:-1]:
        raise RuntimeError('Mutation did not alter the shadowed variable index while preserving the remaining observations')
    if (not all(token in failure for token in ('SOME PROOFS FAIL', 'expected', 'observed'))
            or not re.search(r'Location: Laws\.candidate_constraint_exact\b', failure)):
        raise RuntimeError('Constraint typing mutation failed outside the canonical constraint identity law')
    assert_single_mutation(baseline, source_snapshot(mutant))
    if source_snapshot(original) != baseline:
        raise RuntimeError('Constraint typing mutation altered the original source tree')
    verdict(command, proof, environment, evidence / 'restored-proof.log')
    (evidence / 'result.json').write_text(json.dumps({
        'sources': {p.relative_to(original).as_posix(): digest(p)
                    for p in original.rglob('*.bend')},
        'constraint_typing_laws_kernel_checked': True,
        'observations_agree': True,
        'original_observations': bend,
        'mutant_observations': observed,
        'shadowed_binder_capture_mutation_rejected': True,
        'mutant_input_admitted': True,
        'whole_source_mutation_guard': True,
        'mathematical_correspondence': 'Clafer.BendConstraintTyping',
        'cross_language_equivalence_proved': False,
    }, indent=2) + '\n')
    print('Bend constraint typing, Lean comparison and shadowed-binder mutation passed.', flush=True)
