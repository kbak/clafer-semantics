"""Check complete constraint bindings, combined formula bank, structural Compile, and an isolated-vertex binding mutation."""

import json
import re
import shutil
import stat

from runtime import ROOT, digest
from support import run, verdict
from semantic_equality import observations


LAWS = (
    'binding_vertices',
    'binding_maps',
    'binding_context',
    'binding_valid',
    'vocabulary_valid',
    'vocabulary_signature',
    'formulas_admitted',
    'formulas_well_formed',
    'compile_well_formed',
    'shape_declared',
    'inclusion_declared',
    'constraint_declared',
    'fixture_repeated_support_maps',
    'fixture_repeated_support_vertices',
    'fixture_repeated_constraint_boundaries',
    'fixture_isolated_vertex_retained',
    'candidate_original_exact',
    'candidate_binding_valid',
    'candidate_mutated_rejected',
    'observations',
)

EXPECTED = [1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 2]
MUTATED = [1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0]
MUTATION_FILE = 'Clafer/compile_basic/Candidate.bend'


def source_snapshot(directory):
    """Pin every copied source file and mode, including immutable proof files."""
    return {path.relative_to(directory).as_posix():
            (digest(path), stat.S_IMODE(path.stat().st_mode))
            for path in directory.rglob('*') if path.is_file()}


def assert_single_mutation(before, after):
    if set(before) != set(after):
        raise RuntimeError('Compile basic mutation changed the source file inventory')
    changed = {name for name in before if before[name] != after[name]}
    if changed != {MUTATION_FILE} or before[MUTATION_FILE][1] != after[MUTATION_FILE][1]:
        raise RuntimeError(f'Compile basic mutation changed files outside its exact site: {sorted(changed)}')


# [itest->req~clafer-mcs-formulas~1]
# [itest->req~formalcd-signature-extension~1]
def check_compile_basic(command, environment, out):
    evidence = out / 'compile-basic'
    evidence.mkdir()
    original = out / 'original'
    directory = original / 'Clafer/compile_basic'
    proof = directory / 'PROOF.bend'
    declared = re.findall(r'^law ([A-Za-z_][A-Za-z_0-9]*):',
                          (directory / 'LAWS.bend').read_text(), re.MULTILINE)
    if len(declared) != len(LAWS) or set(declared) != set(LAWS):
        raise RuntimeError('Compile basic laws differ from the checked inventory')
    verdict(command, proof, environment, evidence / 'proof.log')
    verdict(command, directory / 'Comparison.bend', environment, evidence / 'comparison-proof.log')
    book = evidence / 'proof.bendtt'
    run([*command, str(proof), '-o', str(book)], directory, environment, evidence / 'elaboration.log')
    exported = book.read_text()
    for name in LAWS:
        if not re.search(r'^LAWS_3a_' + name.replace('_', '__') + r' :', exported, re.MULTILINE):
            raise RuntimeError(f'Compile basic law absent from kernel input: {name}')
    direct = run([environment['BENDTT'], str(book)], evidence, environment, evidence / 'direct.log')
    if direct.strip() != 'ALL PROOFS CHECK':
        raise RuntimeError('Missing direct compile basic kernel verdict')

    bend = observations(command, environment, directory, evidence / 'bend.log', 'Comparison.bend')
    lean = json.loads(run(['lake', 'env', 'lean', '--run', 'tests/bend_compile_comparison.lean'],
                          ROOT, environment, evidence / 'lean.log'))
    if bend != lean or bend != EXPECTED:
        raise RuntimeError('Bend, Lean and specified compile basic observations disagree')

    baseline = source_snapshot(original)
    mutant = evidence / 'mutant'
    shutil.copytree(original, mutant)
    candidate = mutant / MUTATION_FILE
    source = candidate.read_text()
    before = 'def preserve_isolated_vertex() -> Bool:\n  True{}'
    after = 'def preserve_isolated_vertex() -> Bool:\n  False{}'
    if source.count(before) != 1:
        raise RuntimeError('Missing unique compile basic mutation site')
    candidate.write_text(source.replace(before, after))
    assert_single_mutation(baseline, source_snapshot(mutant))
    for filename in ('Source.bend', 'Candidate.bend', 'Fixture.bend', 'Comparison.bend'):
        verdict(command, candidate.parent / filename, environment,
                evidence / ('mutant-' + filename.removesuffix('.bend').lower() + '.log'))
    observed = observations(command, environment, candidate.parent,
                            evidence / 'mutant-observations.log', 'Comparison.bend')
    if observed != MUTATED or observed[:-1] != bend[:-1]:
        raise RuntimeError('Mutation did not alter the isolated support vertex binding while preserving the remaining observations')
    failure = run([*command, str(candidate.parent / 'PROOF.bend'), '--verdict'],
                  candidate.parent, environment, evidence / 'mutation-proof.log', success=False)
    if (not all(token in failure for token in ('SOME PROOFS FAIL', 'expected', 'observed'))
            or not re.search(r'Location: Laws\.candidate_original_exact\b', failure)):
        raise RuntimeError('Compile basic mutation failed outside the full-support isolated-vertex binding law')
    assert_single_mutation(baseline, source_snapshot(mutant))
    if source_snapshot(original) != baseline:
        raise RuntimeError('Compile basic mutation altered the original source tree')
    verdict(command, proof, environment, evidence / 'restored-proof.log')
    (evidence / 'result.json').write_text(json.dumps({
        'sources': {p.relative_to(original).as_posix(): digest(p)
                    for p in original.rglob('*.bend')},
        'compile_basic_laws_kernel_checked': True,
        'observations_agree': True,
        'original_observations': bend,
        'mutant_observations': observed,
        'isolated_vertex_binding_mutation_rejected': True,
        'mutant_graph_valid_and_argument_bag_preserved': True,
        'whole_source_mutation_guard': True,
        'mathematical_correspondence': 'Clafer.BendCompile',
        'cross_language_equivalence_proved': False,
    }, indent=2) + '\n')
    print('Bend compile basic, Lean comparison and isolated-vertex binding mutation passed.', flush=True)
