"""Check compiled inherited realization declarations, gluing, whole-model correspondence, and a missing-child realized-field group mutation."""

import json
import re
import shutil
import stat

from parallel import run_tasks
from runtime import ROOT, digest
from support import check_only, run, verdict, verdict_bundle
from semantic_equality import observations


MODULES = (
    'Fan.bend',
    'Bank.bend',
    'Semantics.bend',
    'Candidate.bend',
    'Fixture.bend',
    'Comparison.bend',
    'LAWS.bend',
    'PROOF.bend',
)

LAWS = (
    'fan_binding_valid',
    'cover_formula_valid',
    'disjoint_formula_valid',
    'cover_to',
    'cover_of',
    'disjoint_to',
    'disjoint_of',
    'bank_admitted',
    'declarations_to',
    'declarations_of',
    'cover_declared',
    'disjoint_declared',
    'field_declared',
    'defaults',
    'glued_well_formed',
    'glued_declarations_to',
    'glued_declarations_of',
    'descend_reduct',
    'original_satisfaction_to',
    'original_satisfaction_of',
    'glued_model_to',
    'glued_model_of',
    'field_cert_to',
    'field_of',
    'abstract_to',
    'abstract_of',
    'bank_model_to',
    'bank_model_of',
    'correspondence_to',
    'correspondence_of',
    'whole_model_to',
    'whole_model_of',
    'forget_recovers_augmented',
    'candidate_selected_base',
    'candidate_selected_exact',
    'observations',
)

EXPECTED = [1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 1, 1]
MUTATED = [1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 1, 0]
MUTATION_FILE = 'Clafer/compile_realization/Candidate.bend'


def source_snapshot(directory):
    """Pin every copied source file and mode, including immutable proof files."""
    return {path.relative_to(directory).as_posix():
            (digest(path), stat.S_IMODE(path.stat().st_mode))
            for path in directory.rglob('*') if path.is_file()}


def assert_single_mutation(before, after):
    if set(before) != set(after):
        raise RuntimeError('Compile realization mutation changed the source file inventory')
    changed = {name for name in before if before[name] != after[name]}
    if changed != {MUTATION_FILE} or before[MUTATION_FILE][1] != after[MUTATION_FILE][1]:
        raise RuntimeError(f'Compile realization mutation changed files outside its exact site: {sorted(changed)}')


# [itest->req~clafer-compile-groups~1]
def check_compile_realization(command, environment, out):
    evidence = out / 'compile-realization'
    evidence.mkdir()
    original = out / 'original'
    directory = original / 'Clafer/compile_realization'
    proof = directory / 'PROOF.bend'
    present = {path.name for path in directory.glob('*.bend')}
    if present != set(MODULES):
        raise RuntimeError(f'Compile realization module inventory differs: {sorted(present)}')
    declared = re.findall(r'^law ([A-Za-z_][A-Za-z_0-9]*):',
                          (directory / 'LAWS.bend').read_text(), re.MULTILINE)
    if len(declared) != len(LAWS) or set(declared) != set(LAWS):
        raise RuntimeError('Compile realization laws differ from the checked inventory')
    baseline = source_snapshot(original)
    mutant = evidence / 'mutant'
    shutil.copytree(original, mutant)
    candidate = mutant / MUTATION_FILE
    source = candidate.read_text()
    before = 'def include_child() -> Bool:\n  True{}'
    after = 'def include_child() -> Bool:\n  False{}'
    if source.count(before) != 1:
        raise RuntimeError('Missing unique compile realization mutation site')
    candidate.write_text(source.replace(before, after))
    assert_single_mutation(baseline, source_snapshot(mutant))

    def check_direct():
        book = evidence / 'proof.bendtt'
        run([*command, str(proof), '-o', str(book)], directory, environment, evidence / 'elaboration.log')
        exported = book.read_text()
        for name in LAWS:
            if not re.search(r'^LAWS_3a_' + name.replace('_', '__') + r' :', exported, re.MULTILINE):
                raise RuntimeError(f'Compile realization law absent from kernel input: {name}')
        if not re.search(r'^Comparison_3a_main :', exported, re.MULTILINE):
            raise RuntimeError('Comparison main absent from kernel input')
        direct = run([environment['BENDTT'], str(book)], evidence, environment, evidence / 'direct.log')
        if direct.strip() != 'ALL PROOFS CHECK':
            raise RuntimeError('Missing direct compile realization kernel verdict')

    mutant_files = ('Candidate.bend', 'Fixture.bend', 'Comparison.bend')
    results = run_tasks([
        lambda: verdict(command, proof, environment, evidence / 'proof.log'),
        lambda: check_only(command, directory / 'Comparison.bend', environment, evidence / 'comparison-proof.log'),
        check_direct,
        lambda: observations(command, environment, directory, evidence / 'bend.log', 'Comparison.bend'),
        lambda: json.loads(run(['lake', 'env', 'lean', '--run', 'tests/bend_compile_realization_comparison.lean'],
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
        raise RuntimeError('Bend, Lean and specified compile realization observations disagree')
    if observed != MUTATED or observed[:-1] != bend[:-1] or observed[-2] != 1 or observed[-1] != 0:
        raise RuntimeError('Mutation did not break realized field satisfaction while preserving base obligations and remaining observations')
    if (not all(token in failure for token in ('SOME PROOFS FAIL', 'expected', 'observed'))
            or not re.search(r'Location: Laws\.candidate_selected_exact\b', failure)):
        raise RuntimeError('Compile realization mutation failed outside the selected realization satisfaction law')
    assert_single_mutation(baseline, source_snapshot(mutant))
    if source_snapshot(original) != baseline:
        raise RuntimeError('Compile realization mutation altered the original source tree')
    verdict(command, proof, environment, evidence / 'restored-proof.log')
    (evidence / 'result.json').write_text(json.dumps({
        'sources': {p.relative_to(original).as_posix(): digest(p)
                    for p in original.rglob('*.bend')},
        'compile_realization_laws_kernel_checked': True,
        'observations_agree': True,
        'original_observations': bend,
        'mutant_observations': observed,
        'missing_child_field_mutation_rejected': True,
        'mutant_base_obligations_preserved': True,
        'whole_source_mutation_guard': True,
        'mathematical_correspondence': 'Clafer.BendCompileRealization',
        'cross_language_equivalence_proved': False,
    }, indent=2) + '\n')
    print('Bend compile realization, Lean comparison and missing-child realized-field mutation passed.', flush=True)
