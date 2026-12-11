"""Check closed local reconstruction and a typed missing-descriptor mutation."""

import json
import re
import shutil
import stat

from parallel import run_tasks
from runtime import ROOT, digest
from support import run, verdict, verdict_bundle
from semantic_equality import observations


LAWS = (
    'representation_restriction',
    'decode_mode_exact',
    'canonical_valid',
    'canonical_candidate_roundtrip',
    'canonical_class_names',
    'canonical_map_names',
    'canonical_identifiers',
    'canonical_modes',
    'full_roundtrip',
    'agreement_valid',
    'agreement_raw',
    'closed_valid',
    'closed_descriptor_exact',
    'closed_canonical_valid',
    'closed_roundtrip',
    'observe_shape_exact',
    'observe_metadata_exact',
    'candidate_roundtrip',
    'fixture_empty_valid',
    'fixture_empty_roundtrip',
    'fixture_repeated_valid',
    'fixture_repeated_roundtrip',
    'fixture_zero_valid',
    'fixture_zero_roundtrip',
    'fixture_collision_valid',
    'fixture_collision_roundtrip',
    'fixture_candidate_valid_at',
    'fixture_candidate_valid',
    'fixture_missing_member',
    'fixture_missing_roundtrip_rejected',
    'fixture_zero_not_model',
    'fixture_collision_not_model',
    'observation_local_candidate',
    'observation_chosen',
    'observation_isolated_exact',
    'observation_duplicate_class_names',
    'observation_duplicate_map_names',
    'observation_retained_mode',
    'candidate_selected_at',
    'bridgefixture_valid',
    'bridgefixture_roundtrip',
    'bridgefixture_descriptor_exact',
)
EXPECTED = [1, 1, 1, 1, 1, 1, 2, 0, 1, 2, 1]
MUTATED = [1, 1, 1, 1, 1, 1, 2, 0, 1, 2, 0]
MUTATION_FILE = 'FormalCD/local_reconstruction/Candidate.bend'



def source_snapshot(directory):
    """Pin every copied source file and mode, including immutable proof files."""
    return {path.relative_to(directory).as_posix():
            (digest(path), stat.S_IMODE(path.stat().st_mode))
            for path in directory.rglob('*') if path.is_file()}


def assert_single_mutation(before, after):
    if set(before) != set(after):
        raise RuntimeError('Local descriptor mutation changed the source file inventory')
    changed = {name for name in before if before[name] != after[name]}
    if changed != {MUTATION_FILE} or before[MUTATION_FILE][1] != after[MUTATION_FILE][1]:
        raise RuntimeError(f'Local descriptor mutation changed files outside its exact site: {sorted(changed)}')


# [itest->req~formalcd-realization-boundaries~1]
# [itest->req~formalcd-metamodel-realization~1]
def check_local_reconstruction(command, environment, out):
    evidence = out / 'local-reconstruction'
    evidence.mkdir()
    original = out / 'original'
    directory = original / 'FormalCD/local_reconstruction'
    proof = directory / 'PROOF.bend'
    declared = re.findall(r'^law ([A-Za-z_][A-Za-z_0-9]*):',
                          (directory / 'LAWS.bend').read_text(), re.MULTILINE)
    if len(declared) != len(LAWS) or set(declared) != set(LAWS):
        raise RuntimeError('Local reconstruction laws differ from the checked inventory')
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
                raise RuntimeError(f'Local reconstruction law absent from kernel input: {name}')
        direct = run([environment['BENDTT'], str(book)], evidence, environment, evidence / 'direct.log')
        if direct.strip() != 'ALL PROOFS CHECK':
            raise RuntimeError('Missing direct local reconstruction kernel verdict')

    mutant_files = ('Candidate.bend', 'Fixture.bend', 'BridgeFixture.bend', 'Observation.bend', 'Comparison.bend')
    results = run_tasks([
        lambda: verdict(command, proof, environment, evidence / 'proof.log'),
        lambda: verdict(command, directory / 'Comparison.bend', environment, evidence / 'comparison-proof.log'),
        check_direct,
        lambda: observations(command, environment, directory, evidence / 'bend.log', 'Comparison.bend'),
        lambda: json.loads(run(['lake', 'env', 'lean', '--run', 'tests/bend_local_reconstruction_comparison.lean'],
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
        raise RuntimeError('Bend, Lean and specified local reconstruction observations disagree')
    if observed != MUTATED or observed[:-1] != bend[:-1]:
        raise RuntimeError('Mutation did not remove the actual retained local candidate while preserving other observations')
    if (not all(token in failure for token in ('SOME PROOFS FAIL', 'expected', 'observed'))
            or not re.search(r'Location: Laws\.candidate_roundtrip\b', failure)):
        raise RuntimeError('Local descriptor mutation failed outside the fixed complete raw roundtrip law')
    assert_single_mutation(baseline, source_snapshot(mutant))
    if source_snapshot(original) != baseline:
        raise RuntimeError('Local descriptor mutation altered the original source tree')
    verdict(command, proof, environment, evidence / 'restored-proof.log')
    (evidence / 'result.json').write_text(json.dumps({
        'sources': {p.relative_to(original).as_posix(): digest(p)
                    for p in original.rglob('*.bend')},
        'local_reconstruction_laws_kernel_checked': True,
        'observations_agree': True,
        'original_observations': bend,
        'mutant_observations': observed,
        'missing_descriptor_mutation_rejected': True,
        'mutant_representation_valid': True,
        'whole_source_mutation_guard': True,
        'mathematical_correspondence': 'FormalCD.BendLocalReconstruction',
        'cross_language_equivalence_proved': False,
    }, indent=2) + '\n')
    print('Bend closed local reconstruction, Lean comparison and descriptor mutation passed.', flush=True)
