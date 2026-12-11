"""Check the actual closed metamodel self-instance and retained-descriptor mutation."""

import json
import re
import shutil
import stat

from parallel import run_tasks
from runtime import ROOT, digest
from support import run, verdict, verdict_bundle
from semantic_equality import observations


LAWS = (
    'inputs_image_valid',
    'inputs_source',
    'inputs_conditions',
    'construct_whole_model',
    'construct_self_model',
    'construct_model_code',
    'construct_raw_encoding',
    'reconstruction_valid',
    'reconstruction_roundtrip',
    'carriers_vertex_action',
    'carriers_arrow_action',
    'carriers_args_action',
    'carriers_formula_index_formula',
    'carriers_formula_formula_index',
    'carriers_formula_embedding',
    'carriers_occurrence_from',
    'carriers_from_occurrence_roundtrip',
    'carriers_argument_owner',
    'carriers_argument_target',
    'carriers_argument_identity',
    'carriers_so_source',
    'carriers_so_target',
    'carriers_ta_source',
    'carriers_ta_target',
    'carriers_formula_surjective',
    'carriers_formula_injective',
    'counts_position_from',
    'counts_from_position_roundtrip',
    'counts_position_index_position',
    'counts_position_position_index',
    'counts_argument_index_argument',
    'counts_argument_argument_index',
    'counts_thirty_formulas',
    'counts_forty_six_arguments',
    'counts_argument_surjective',
    'counts_argument_injective',
    'counts_formula_at',
    'counts_argument_at',
    'candidate_model',
    'candidate_admitted',
    'candidate_context_valid_at',
    'candidate_context_valid',
    'candidate_selected_at',
    'fixture_self_model',
    'fixture_reconstruction',
)
EXPECTED = [1, 30, 46, 1, 1]
MUTATED = [1, 30, 46, 1, 0]
MUTATION_FILE = 'FormalCD/self_instance/Candidate.bend'



def source_snapshot(directory):
    """Pin every copied source file and mode, including immutable proof files."""
    return {path.relative_to(directory).as_posix():
            (digest(path), stat.S_IMODE(path.stat().st_mode))
            for path in directory.rglob('*') if path.is_file()}


def assert_single_mutation(before, after):
    if set(before) != set(after):
        raise RuntimeError('Self-instance descriptor mutation changed the source file inventory')
    changed = {name for name in before if before[name] != after[name]}
    if changed != {MUTATION_FILE} or before[MUTATION_FILE][1] != after[MUTATION_FILE][1]:
        raise RuntimeError(f'Self-instance descriptor mutation changed files outside its exact site: {sorted(changed)}')


# [itest->req~formalcd-metamodel-self-instance~1]
# [itest->req~formalcd-metamodel-realization~1]
def check_self_instance(command, environment, out):
    evidence = out / 'self-instance'
    evidence.mkdir()
    original = out / 'original'
    directory = original / 'FormalCD/self_instance'
    proof = directory / 'PROOF.bend'
    declared = re.findall(r'^law ([A-Za-z_][A-Za-z_0-9]*):',
                          (directory / 'LAWS.bend').read_text(), re.MULTILINE)
    if len(declared) != len(LAWS) or set(declared) != set(LAWS):
        raise RuntimeError('Self-instance laws differ from the checked inventory')
    baseline = source_snapshot(original)
    mutant = evidence / 'mutant'
    shutil.copytree(original, mutant)
    candidate = mutant / MUTATION_FILE
    source = candidate.read_text()
    before = 'def canonical() -> Bool:\n  True{}'
    after = 'def canonical() -> Bool:\n  False{}'
    if source.count(before) != 1:
        raise RuntimeError('Missing unique retained-descriptor mutation site')
    candidate.write_text(source.replace(before, after))
    assert_single_mutation(baseline, source_snapshot(mutant))

    def check_direct():
        book = evidence / 'proof.bendtt'
        run([*command, str(proof), '-o', str(book)], directory, environment, evidence / 'elaboration.log')
        exported = book.read_text()
        for name in LAWS:
            if not re.search(r'^LAWS_3a_' + name.replace('_', '__') + r' :', exported, re.MULTILINE):
                raise RuntimeError(f'Self-instance law absent from kernel input: {name}')
        direct = run([environment['BENDTT'], str(book)], evidence, environment, evidence / 'direct.log')
        if direct.strip() != 'ALL PROOFS CHECK':
            raise RuntimeError('Missing direct self-instance kernel verdict')

    mutant_files = ('Candidate.bend', 'Carriers.bend', 'Counts.bend', 'Fixture.bend', 'Comparison.bend')
    results = run_tasks([
        lambda: verdict(command, proof, environment, evidence / 'proof.log'),
        lambda: verdict(command, directory / 'Comparison.bend', environment, evidence / 'comparison-proof.log'),
        check_direct,
        lambda: observations(command, environment, directory, evidence / 'bend.log', 'Comparison.bend'),
        lambda: json.loads(run(['lake', 'env', 'lean', '--run', 'tests/bend_self_instance_comparison.lean'],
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
        raise RuntimeError('Bend, Lean and specified self-instance observations disagree')
    if observed != MUTATED or observed[:-1] != bend[:-1]:
        raise RuntimeError('Mutation did not remove the actual retained arity candidate while preserving other observations')
    if (not all(token in failure for token in ('SOME PROOFS FAIL', 'expected', 'observed'))
            or not re.search(r'Location: Laws\.candidate_model\b', failure)):
        raise RuntimeError('Self-instance descriptor mutation failed outside the fixed whole-model self-instantiation law')
    assert_single_mutation(baseline, source_snapshot(mutant))
    if source_snapshot(original) != baseline:
        raise RuntimeError('Self-instance descriptor mutation altered the original source tree')
    verdict(command, proof, environment, evidence / 'restored-proof.log')
    (evidence / 'result.json').write_text(json.dumps({
        'sources': {p.relative_to(original).as_posix(): digest(p)
                    for p in original.rglob('*.bend')},
        'self_instance_laws_kernel_checked': True,
        'observations_agree': True,
        'original_observations': bend,
        'mutant_observations': observed,
        'retained_descriptor_mutation_rejected': True,
        'mutant_graph_admission_retained': True,
        'whole_source_mutation_guard': True,
        'mathematical_correspondence': 'FormalCD.BendSelfInstance',
        'cross_language_equivalence_proved': False,
    }, indent=2) + '\n')
    print('Bend closed metamodel self-instance, Lean comparison and descriptor mutation passed.', flush=True)
