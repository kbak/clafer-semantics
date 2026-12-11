"""Check the MCS metamodel, exact corrected ownership and a typed source-bound mutation."""

import json
import re
import shutil
import stat

from parallel import run_tasks
from runtime import ROOT, digest
from support import check_only, run, verdict, verdict_bundle
from semantic_equality import observations


LAWS = (
    'shape_valid',
    'indexing_node_roundtrip',
    'indexing_node_position',
    'indexing_node_injective',
    'indexing_edge_roundtrip',
    'indexing_edge_position',
    'indexing_edge_injective',
    'vocabulary_signature',
    'vocabulary_valid',
    'vocabulary_discipline_valid',
    'bindings_partition_valid',
    'bindings_key_valid',
    'metadata_naming',
    'metadata_live',
    'metadata_correction_boundary',
    'metadata_args_flags',
    'declarations_valid',
    'declarations_indexed',
    'declarations_respects',
    'declarations_corrected_declared',
    'declarations_ownership_declared',
    'declarations_args_total_declared',
    'declarations_literal_key_declared',
    'basic_inclusion',
    'basic_ordinary',
    'basic_well_formed',
    'basic_diagram',
    'facts_partition_vertex_center',
    'facts_partition_vertex_class',
    'facts_partition_vertex_map',
    'facts_partition_edge_class',
    'facts_partition_edge_map',
    'facts_key_vertex_center',
    'facts_key_vertex_map',
    'facts_key_vertex_signature',
    'facts_key_edge_args',
    'facts_key_edge_pred',
    'facts_discipline_vertex',
    'facts_discipline_edge',
    'facts_corrected_headmap',
    'facts_corrected_parentmap',
    'facts_corrected_drefmap',
    'facts_corrected_targetmap',
    'facts_corrected_supers',
    'facts_corrected_superh',
    'facts_corrected_supert',
    'facts_ownership_headclass',
    'facts_ownership_formulas',
    'candidate_corrected',
    'candidate_valid',
    'observationfixture_set_args_respects',
    'observationfixture_source_parent_respects',
    'negativefixture_one_parent_rejected',
    'negativefixture_args_set_rejected',
    'fixture_nodes_complete',
    'fixture_nodes_unique',
    'fixture_edges_complete',
    'fixture_edges_unique',
    'fixture_seven_corrected',
    'fixture_declared',
    'fixture_parent_corrected',
    'fixture_head_name_equal',
    'fixture_head_identity_distinct',
    'fixture_args_bag',
    'observations',
)
EXPECTED = [9, 20, 7, 1, 1, 2, 1, 1, 0, 0, 1, 1, 0]
MUTATED = [9, 20, 7, 1, 1, 2, 1, 1, 0, 0, 1, 1, 1]
MUTATION_FILE = 'Clafer/mcs_metamodel/Candidate.bend'



def source_snapshot(directory):
    """Pin every copied source file and mode, including immutable proof files."""
    return {path.relative_to(directory).as_posix():
            (digest(path), stat.S_IMODE(path.stat().st_mode))
            for path in directory.rglob('*') if path.is_file()}


def assert_single_mutation(before, after):
    if set(before) != set(after):
        raise RuntimeError('MCS source-bound mutation changed the source file inventory')
    changed = {name for name in before if before[name] != after[name]}
    if changed != {MUTATION_FILE} or before[MUTATION_FILE][1] != after[MUTATION_FILE][1]:
        raise RuntimeError(f'MCS source-bound mutation changed files outside its exact site: {sorted(changed)}')


# [itest->req~clafer-mcs-metamodel~1]
def check_mcs_metamodel(command, environment, out):
    evidence = out / 'mcs-metamodel'
    evidence.mkdir()
    original = out / 'original'
    directory = original / 'Clafer/mcs_metamodel'
    proof = directory / 'PROOF.bend'
    declared = re.findall(r'^law ([A-Za-z_][A-Za-z_0-9]*):',
                          (directory / 'LAWS.bend').read_text(), re.MULTILINE)
    if len(declared) != len(LAWS) or set(declared) != set(LAWS):
        raise RuntimeError('MCS metamodel laws differ from the checked inventory')
    baseline = source_snapshot(original)
    mutant = evidence / 'mutant'
    shutil.copytree(original, mutant)
    candidate = mutant / MUTATION_FILE
    source = candidate.read_text()
    before = 'def lower() -> Nat:\n  0n'
    after = 'def lower() -> Nat:\n  1n'
    if source.count(before) != 1:
        raise RuntimeError('Missing unique source-bound mutation site')
    candidate.write_text(source.replace(before, after))
    assert_single_mutation(baseline, source_snapshot(mutant))

    def check_direct():
        book = evidence / 'proof.bendtt'
        run([*command, str(proof), '-o', str(book)], directory, environment, evidence / 'elaboration.log')
        exported = book.read_text()
        for name in LAWS:
            if not re.search(r'^LAWS_3a_' + name.replace('_', '__') + r' :', exported, re.MULTILINE):
                raise RuntimeError(f'MCS metamodel law absent from kernel input: {name}')
        if not re.search(r'^Comparison_3a_main :', exported, re.MULTILINE):
            raise RuntimeError('Comparison main absent from kernel input')
        direct = run([environment['BENDTT'], str(book)], evidence, environment, evidence / 'direct.log')
        if direct.strip() != 'ALL PROOFS CHECK':
            raise RuntimeError('Missing direct MCS metamodel kernel verdict')

    mutant_files = ('Candidate.bend', 'ObservationFixture.bend', 'NegativeFixture.bend', 'Fixture.bend', 'Comparison.bend')
    results = run_tasks([
        lambda: verdict(command, proof, environment, evidence / 'proof.log'),
        lambda: check_only(command, directory / 'Comparison.bend', environment, evidence / 'comparison-proof.log'),
        check_direct,
        lambda: observations(command, environment, directory, evidence / 'bend.log', 'Comparison.bend'),
        lambda: json.loads(run(['lake', 'env', 'lean', '--run', 'tests/bend_mcs_metamodel_comparison.lean'],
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
        raise RuntimeError('Bend, Lean and specified MCS metamodel observations disagree')
    if observed != MUTATED or observed[:-1] != bend[:-1]:
        raise RuntimeError('Mutation did not change the actual corrected source bound while preserving the graph, metadata and other observations')
    if (not all(token in failure for token in ('SOME PROOFS FAIL', 'expected', 'observed'))
            or not re.search(r'Location: Laws\.candidate_corrected\b', failure)):
        raise RuntimeError('MCS source-bound mutation failed outside the fixed corrected-membership law')
    assert_single_mutation(baseline, source_snapshot(mutant))
    if source_snapshot(original) != baseline:
        raise RuntimeError('MCS source-bound mutation altered the original source tree')
    verdict(command, proof, environment, evidence / 'restored-proof.log')
    (evidence / 'result.json').write_text(json.dumps({
        'sources': {p.relative_to(original).as_posix(): digest(p)
                    for p in original.rglob('*.bend')},
        'mcs_metamodel_laws_kernel_checked': True,
        'observations_agree': True,
        'original_observations': bend,
        'mutant_observations': observed,
        'source_bound_mutation_rejected': True,
        'mutant_full_binding_valid_graph_and_metadata_retained': True,
        'whole_source_mutation_guard': True,
        'mathematical_correspondence': 'Clafer.BendMCSMetamodel',
        'cross_language_equivalence_proved': False,
    }, indent=2) + '\n')
    print('Bend MCS metamodel, Lean comparison and source-bound mutation passed.', flush=True)
