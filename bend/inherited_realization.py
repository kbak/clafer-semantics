"""Check selected inherited realization core, contextual views, local-bank model, guarded compatibility, and a missing-child group-obligation mutation."""

import json
import re
import shutil
import stat

from parallel import run_tasks
from runtime import ROOT, digest
from support import check_only, run, verdict, verdict_bundle
from semantic_equality import observations


MODULES = (
    'Core.bend',
    'Views.bend',
    'Local.bend',
    'Compatibility.bend',
    'Source.bend',
    'Candidate.bend',
    'Fixture.bend',
    'Comparison.bend',
    'LAWS.bend',
    'PROOF.bend',
)

LAWS = (
    'forget_ast',
    'explicit_abstract_of_ast_at',
    'abstracts_generic_to',
    'abstracts_generic_of',
    'explicit_leaf_empty',
    'ancestor_subset',
    'reaches',
    'view_subset',
    'view_mono',
    'same_parent_fiber_to',
    'same_parent_fiber_of',
    'disjoint_views',
    'view_cover',
    'abstract_parent_cover',
    'constraint_on_subtype',
    'constraint_on_view',
    'context_parents',
    'context_references',
    'context_multiplicity',
    'deref_agrees',
    'owner_agrees',
    'child_view_to',
    'child_view_of',
    'view_inverse',
    'view_commutes',
    'head_links_injective',
    'deref_links_injective',
    'target_links_injective',
    'head_view_relation_to',
    'head_view_relation_of',
    'deref_view_relation_to',
    'deref_view_relation_of',
    'local_model',
    'local_model_to',
    'strict_ancestor_abstract',
    'guarded_flags',
    'guarded_groups_to',
    'guarded_groups_of',
    'guarded_compatibility_to',
    'guarded_compatibility_of',
    'supported_input_compatibility_to',
    'supported_input_compatibility_of',
    'candidate_selected_local_and_abstracts',
    'candidate_selected_exact',
    'observations',
)

EXPECTED = [1, 1, 1, 1, 1, 1, 0, 0, 1, 0, 1, 1]
MUTATED = [1, 1, 1, 1, 1, 1, 0, 0, 1, 0, 1, 0]
MUTATION_FILE = 'Clafer/inherited_realization/Candidate.bend'


def source_snapshot(directory):
    """Pin every copied source file and mode, including immutable proof files."""
    return {path.relative_to(directory).as_posix():
            (digest(path), stat.S_IMODE(path.stat().st_mode))
            for path in directory.rglob('*') if path.is_file()}


def assert_single_mutation(before, after):
    if set(before) != set(after):
        raise RuntimeError('Inherited realization mutation changed the source file inventory')
    changed = {name for name in before if before[name] != after[name]}
    if changed != {MUTATION_FILE} or before[MUTATION_FILE][1] != after[MUTATION_FILE][1]:
        raise RuntimeError(f'Inherited realization mutation changed files outside its exact site: {sorted(changed)}')


# [itest->req~clafer-effective-core~1]
def check_inherited_realization(command, environment, out):
    evidence = out / 'inherited-realization'
    evidence.mkdir()
    original = out / 'original'
    directory = original / 'Clafer/inherited_realization'
    proof = directory / 'PROOF.bend'
    present = {path.name for path in directory.glob('*.bend')}
    if present != set(MODULES):
        raise RuntimeError(f'Inherited realization module inventory differs: {sorted(present)}')
    declared = re.findall(r'^law ([A-Za-z_][A-Za-z_0-9]*):',
                          (directory / 'LAWS.bend').read_text(), re.MULTILINE)
    if len(declared) != len(LAWS) or set(declared) != set(LAWS):
        raise RuntimeError('Inherited realization laws differ from the checked inventory')
    baseline = source_snapshot(original)
    mutant = evidence / 'mutant'
    shutil.copytree(original, mutant)
    candidate = mutant / MUTATION_FILE
    source = candidate.read_text()
    before = 'def include_child() -> Bool:\n  True{}'
    after = 'def include_child() -> Bool:\n  False{}'
    if source.count(before) != 1:
        raise RuntimeError('Missing unique inherited realization mutation site')
    candidate.write_text(source.replace(before, after))
    assert_single_mutation(baseline, source_snapshot(mutant))

    def check_direct():
        book = evidence / 'proof.bendtt'
        run([*command, str(proof), '-o', str(book)], directory, environment, evidence / 'elaboration.log')
        exported = book.read_text()
        for name in LAWS:
            if not re.search(r'^LAWS_3a_' + name.replace('_', '__') + r' :', exported, re.MULTILINE):
                raise RuntimeError(f'Inherited realization law absent from kernel input: {name}')
        if not re.search(r'^Comparison_3a_main :', exported, re.MULTILINE):
            raise RuntimeError('Comparison main absent from kernel input')
        direct = run([environment['BENDTT'], str(book)], evidence, environment, evidence / 'direct.log')
        if direct.strip() != 'ALL PROOFS CHECK':
            raise RuntimeError('Missing direct inherited realization kernel verdict')

    mutant_files = ('Source.bend', 'Candidate.bend', 'Fixture.bend', 'Comparison.bend')
    results = run_tasks([
        lambda: verdict(command, proof, environment, evidence / 'proof.log'),
        lambda: check_only(command, directory / 'Comparison.bend', environment, evidence / 'comparison-proof.log'),
        check_direct,
        lambda: observations(command, environment, directory, evidence / 'bend.log', 'Comparison.bend'),
        lambda: json.loads(run(['lake', 'env', 'lean', '--run', 'tests/bend_inherited_realization_comparison.lean'],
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
        raise RuntimeError('Bend, Lean and specified inherited realization observations disagree')
    if observed != MUTATED or observed[:-1] != bend[:-1] or observed[-2] != 1 or observed[-1] != 0:
        raise RuntimeError('Mutation did not break realized group satisfaction while preserving local/abstracts and remaining observations')
    if (not all(token in failure for token in ('SOME PROOFS FAIL', 'expected', 'observed'))
            or not re.search(r'Location: Laws\.candidate_selected_exact\b', failure)):
        raise RuntimeError('Inherited realization mutation failed outside the selected realization satisfaction law')
    assert_single_mutation(baseline, source_snapshot(mutant))
    if source_snapshot(original) != baseline:
        raise RuntimeError('Inherited realization mutation altered the original source tree')
    verdict(command, proof, environment, evidence / 'restored-proof.log')
    (evidence / 'result.json').write_text(json.dumps({
        'sources': {p.relative_to(original).as_posix(): digest(p)
                    for p in original.rglob('*.bend')},
        'inherited_realization_laws_kernel_checked': True,
        'observations_agree': True,
        'original_observations': bend,
        'mutant_observations': observed,
        'missing_child_group_mutation_rejected': True,
        'mutant_local_and_abstracts_preserved': True,
        'whole_source_mutation_guard': True,
        'mathematical_correspondence': 'Clafer.BendInheritedRealization',
        'cross_language_equivalence_proved': False,
    }, indent=2) + '\n')
    print('Bend inherited realization, Lean comparison and missing-child group mutation passed.', flush=True)
