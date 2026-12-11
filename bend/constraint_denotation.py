"""Check constraint environments, core expression denotation, semantic laws, and a Q3 intersection mutation."""

import json
import re
import shutil
import stat

from parallel import run_tasks
from runtime import ROOT, digest
from support import check_only, run, verdict, verdict_bundle
from semantic_equality import observations


MODULES = (
    'Arith.bend',
    'Environment.bend',
    'Collection.bend',
    'Footprint.bend',
    'Denotation.bend',
    'Sugar.bend',
    'CollectionMeaning.bend',
    'Empty.bend',
    'Defined.bend',
    'Candidate.bend',
    'Fixture.bend',
    'Comparison.bend',
    'LAWS.bend',
    'PROOF.bend',
)

LAWS = (
    'arith_not_lt_eq_le',
    'env_push_this',
    'env_push_here',
    'env_push_there',
    'env_push_admissible',
    'finite_card_unique',
    'finite_card_finite',
    'finite_card_infinite',
    'universal_empty',
    'universal_defined',
    'universal_undefined',
    'denotes_some',
    'denotes_no',
    'denotes_one',
    'denotes_lone',
    'denotes_implies',
    'denotes_iff',
    'denotes_ge',
    'denotes_iff_true',
    'collection_meaning',
    'cardinality_objects_defined',
    'cardinality_relation_defined',
    'integer_of_singleton_defined',
    'all_defined',
    'empty_defined',
    'empty_extents_and_maps',
    'empty_cardinality_and_multiplicity',
    'empty_set_identities',
    'empty_strict_laws',
    'all_empty',
    'integer_of_empty',
    'defined_combinators',
    'version_denote',
    'display_version_denote',
    'server_version_denote',
    'version_denotation_defined',
    'version_comparison_agrees',
    'candidate_typed_and_card_one',
    'candidate_q3_intersection_exact',
    'observations',
)

EXPECTED = [1, 0, 1, 1, 1, 1, 1, 0, 1, 0, 1, 0, 0, 1, 1, 1]
MUTATED = [1, 0, 1, 1, 1, 1, 1, 0, 1, 0, 1, 0, 0, 1, 1, 0]
MUTATION_FILE = 'Clafer/constraint_denotation/Candidate.bend'


def source_snapshot(directory):
    """Pin every copied source file and mode, including immutable proof files."""
    return {path.relative_to(directory).as_posix():
            (digest(path), stat.S_IMODE(path.stat().st_mode))
            for path in directory.rglob('*') if path.is_file()}


def assert_single_mutation(before, after):
    if set(before) != set(after):
        raise RuntimeError('Constraint denotation mutation changed the source file inventory')
    changed = {name for name in before if before[name] != after[name]}
    if changed != {MUTATION_FILE} or before[MUTATION_FILE][1] != after[MUTATION_FILE][1]:
        raise RuntimeError(f'Constraint denotation mutation changed files outside its exact site: {sorted(changed)}')


# [itest->req~clafer-integer-extraction~1]
def check_constraint_denotation(command, environment, out):
    evidence = out / 'constraint-denotation'
    evidence.mkdir()
    original = out / 'original'
    directory = original / 'Clafer/constraint_denotation'
    proof = directory / 'PROOF.bend'
    present = {path.name for path in directory.glob('*.bend')}
    if present != set(MODULES):
        raise RuntimeError(f'Constraint denotation module inventory differs: {sorted(present)}')
    declared = re.findall(r'^law ([A-Za-z_][A-Za-z_0-9]*):',
                          (directory / 'LAWS.bend').read_text(), re.MULTILINE)
    if len(declared) != len(LAWS) or set(declared) != set(LAWS):
        raise RuntimeError('Constraint denotation laws differ from the checked inventory')
    baseline = source_snapshot(original)
    mutant = evidence / 'mutant'
    shutil.copytree(original, mutant)
    candidate = mutant / MUTATION_FILE
    source = candidate.read_text()
    before = 'def use_ordinary_intersection() -> Bool:\n  True{}'
    after = 'def use_ordinary_intersection() -> Bool:\n  False{}'
    if source.count(before) != 1:
        raise RuntimeError('Missing unique constraint denotation mutation site')
    candidate.write_text(source.replace(before, after))
    assert_single_mutation(baseline, source_snapshot(mutant))

    def check_direct():
        book = evidence / 'proof.bendtt'
        run([*command, str(proof), '-o', str(book)], directory, environment, evidence / 'elaboration.log')
        exported = book.read_text()
        for name in LAWS:
            if not re.search(r'^LAWS_3a_' + name.replace('_', '__') + r' :', exported, re.MULTILINE):
                raise RuntimeError(f'Constraint denotation law absent from kernel input: {name}')
        if not re.search(r'^Comparison_3a_main :', exported, re.MULTILINE):
            raise RuntimeError('Comparison main absent from kernel input')
        direct = run([environment['BENDTT'], str(book)], evidence, environment, evidence / 'direct.log')
        if direct.strip() != 'ALL PROOFS CHECK':
            raise RuntimeError('Missing direct constraint denotation kernel verdict')

    mutant_files = ('Candidate.bend', 'Fixture.bend', 'Comparison.bend')
    results = run_tasks([
        lambda: verdict(command, proof, environment, evidence / 'proof.log'),
        lambda: check_only(command, directory / 'Comparison.bend', environment, evidence / 'comparison-proof.log'),
        check_direct,
        lambda: observations(command, environment, directory, evidence / 'bend.log', 'Comparison.bend'),
        lambda: json.loads(run(['lake', 'env', 'lean', '--run', 'tests/bend_constraint_denotation_comparison.lean'],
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
        raise RuntimeError('Bend, Lean and specified constraint denotation observations disagree')
    if observed != MUTATED or observed[:-1] != bend[:-1] or observed[-2] != 1 or observed[-1] != 0:
        raise RuntimeError('Mutation did not break Q3 intersection while preserving typedness, card-one and remaining observations')
    if (not all(token in failure for token in ('SOME PROOFS FAIL', 'expected', 'observed'))
            or not re.search(r'Location: Laws\.candidate_q3_intersection_exact\b', failure)):
        raise RuntimeError('Constraint denotation mutation failed outside the Q3 intersection law')
    assert_single_mutation(baseline, source_snapshot(mutant))
    if source_snapshot(original) != baseline:
        raise RuntimeError('Constraint denotation mutation altered the original source tree')
    verdict(command, proof, environment, evidence / 'restored-proof.log')
    (evidence / 'result.json').write_text(json.dumps({
        'sources': {p.relative_to(original).as_posix(): digest(p)
                    for p in original.rglob('*.bend')},
        'constraint_denotation_laws_kernel_checked': True,
        'observations_agree': True,
        'original_observations': bend,
        'mutant_observations': observed,
        'q3_intersection_mutation_rejected': True,
        'mutant_typed_and_card_one_preserved': True,
        'whole_source_mutation_guard': True,
        'mathematical_correspondence': 'Clafer.BendConstraintDenotation',
        'cross_language_equivalence_proved': False,
    }, indent=2) + '\n')
    print('Bend constraint denotation, Lean comparison and Q3 intersection mutation passed.', flush=True)
