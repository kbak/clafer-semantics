"""Compare resolved syntax and independently mutate child traversal/default provenance."""

import json
import re
import shutil
import stat

from parallel import run_tasks
from runtime import ROOT, digest
from support import check_only, run, verdict, verdict_bundle
from semantic_equality import observations

LAWS = (
    'kinds_sound',
    'kinds_complete',
    'defaults_apply_correct',
    'defaults_numeric_unrestricted_child',
    'defaults_opt_child',
    'defaults_opt_range',
    'defaults_numeric_finite_child',
    'defaults_numeric_positive_child',
    'defaults_apply_preserves',
    'defaults_authored_override',
    'defaults_group_inherited',
    'lists_every_member',
    'lists_indexed_member',
    'lists_get_exact',
    'resolution_referenced_exact',
    'resolution_every_reference',
    'resolution_context_known',
    'resolution_scope_known',
    'resolution_binders_unique',
    'resolution_domain_known',
    'forest_list_forest',
    'forest_forest_list',
    'forest_child_smaller',
    'forest_branch_child_smaller',
    'traversal_entries_empty',
    'traversal_entries_branch',
    'traversal_entries_cons',
    'traversal_entries_length',
    'traversal_every_entry',
    'traversal_at_member',
    'traversal_at_exact',
    'fold_run_correct',
    'fold_empty_equation',
    'fold_branch_equation',
    'fold_tree_correct',
    'fold_tree_equation',
    'candidate_traversal',
    'candidate_default',
    'sourcefixture_repeated_names',
    'sourcefixture_first_identity',
    'sourcefixture_second_identity',
    'sourcefixture_first_reference',
    'sourcefixture_second_reference',
    'sourcefixture_first_super',
    'sourcefixture_repeated_constraints',
    'sourcefixture_repeated_scope',
    'sourcefixture_repeated_domain',
    'sourcefixture_primitive_origin',
    'sourcefixture_primitive_name',
    'defaultfixture_first_defaults',
    'defaultfixture_second_defaults',
    'defaultfixture_override_defaults',
    'defaultfixture_inherited_abstract',
    'defaultfixture_inherited_group',
    'defaultfixture_override',
    'defaultfixture_abstract',
    'defaultfixture_equal_ranges',
    'defaultfixture_opt_child',
    'defaultfixture_numeric_child',
    'defaultfixture_authored_group_override',
    'fixture_preorder',
    'fixture_third_exact',
    'fixture_fourth_exact',
    'fixture_postorder_exact',
    'fixture_postorder_meaning',
    'fixture_repeated_scope_indices',
    'fixture_repeated_domain_indices',
    'boundaryfixture_known_first',
    'boundaryfixture_known_second',
    'boundaryfixture_resolved',
    'boundaryfixture_specialization',
    'observations',
)
EXPECTED = [4, 3, 2, 1, 2, 3120, 2, 3, 1, 1, 3, 2, 2, 0, 1, 2, 1, 1, 4, 0]
MUTATIONS = (
    ('child-traversal', 'Clafer/syntax/CandidateTraversal.bend',
     'def children(forest: Forest.Forest) -> Forest.Forest:\n  forest',
     'def children(forest: Forest.Forest) -> Forest.Forest:\n  Forest.EmptyForest{}',
     'candidate_traversal', EXPECTED[:-2] + [1, 0]),
    ('opt-default', 'Clafer/syntax/CandidateDefault.bend',
     'def opt() -> Bounds.Range:\n  Defaults.optional()',
     'def opt() -> Bounds.Range:\n  Defaults.one()',
     'candidate_default', EXPECTED[:-1] + [1]),
)


def source_snapshot(directory):
    """Pin complete original sources and modes, including every immutable law."""
    return {path.relative_to(directory).as_posix():
            (digest(path), stat.S_IMODE(path.stat().st_mode))
            for path in directory.rglob('*') if path.is_file()}


def assert_single_mutation(before, after, allowed):
    if set(before) != set(after):
        raise RuntimeError('Syntax mutation changed the source file inventory')
    changed = {name for name in before if before[name] != after[name]}
    if changed != {allowed} or before[allowed][1] != after[allowed][1]:
        raise RuntimeError(f'Syntax mutation changed files outside its exact site: {sorted(changed)}')


# [itest->req~clafer-resolved-syntax~1]
# [itest->req~clafer-finite-traversal~1]
# [itest->req~clafer-constraint-boundary~1]
# [itest->req~clafer-input-wellformedness~1]
def check_resolved_syntax(command, environment, out):
    evidence = out / 'resolved-syntax'
    evidence.mkdir()
    original = out / 'original'
    directory = original / 'Clafer/syntax'
    proof = directory / 'PROOF.bend'
    declared = re.findall(r'^law ([A-Za-z_][A-Za-z_0-9]*):',
                          (directory / 'LAWS.bend').read_text(), re.MULTILINE)
    if len(declared) != len(LAWS) or set(declared) != set(LAWS):
        raise RuntimeError('Resolved syntax laws differ from the checked inventory')
    baseline = source_snapshot(original)

    def check_direct():
        book = evidence / 'proof.bendtt'
        run([*command, str(proof), '-o', str(book)], directory, environment, evidence / 'elaboration.log')
        exported = book.read_text()
        for name in LAWS:
            if not re.search(r'^LAWS_3a_' + name.replace('_', '__') + r' :', exported, re.MULTILINE):
                raise RuntimeError(f'Resolved syntax law absent from kernel input: {name}')
        if not re.search(r'^Comparison_3a_main :', exported, re.MULTILINE):
            raise RuntimeError('Comparison main absent from kernel input')
        direct = run([environment['BENDTT'], str(book)], evidence, environment, evidence / 'direct.log')
        if direct.strip() != 'ALL PROOFS CHECK':
            raise RuntimeError('Missing direct resolved syntax kernel verdict')

    def run_mutation(entry):
        label, relative, before, after, law, expected = entry
        case = evidence / label
        case.mkdir()
        mutant = case / 'mutant'
        shutil.copytree(original, mutant)
        candidate = mutant / relative
        source = candidate.read_text()
        if source.count(before) != 1:
            raise RuntimeError(f'Missing unique {label} mutation site')
        candidate.write_text(source.replace(before, after))
        assert_single_mutation(baseline, source_snapshot(mutant), relative)
        mutant_files = ('CandidateTraversal.bend', 'CandidateDefault.bend', 'Fixture.bend',
                        'DefaultFixture.bend', 'BoundaryFixture.bend', 'Comparison.bend')
        verdict_bundle(command, [candidate.parent / name for name in mutant_files],
                       environment, case, case / 'typed-bundle.log')
        observed = observations(command, environment, candidate.parent,
                                case / 'observations.log', 'Comparison.bend')
        if observed != expected:
            raise RuntimeError(f'{label} mutation did not change the specified actual observation')
        failure = run([*command, str(candidate.parent / 'PROOF.bend'), '--verdict'],
                      candidate.parent, environment, case / 'proof.log', success=False)
        if (not all(token in failure for token in ('SOME PROOFS FAIL', 'expected', 'observed'))
                or not re.search(r'Location: Laws\.' + law + r'\b', failure)):
            raise RuntimeError(f'{label} mutation failed outside its fixed semantic law')
        assert_single_mutation(baseline, source_snapshot(mutant), relative)
        if source_snapshot(original) != baseline:
            raise RuntimeError(f'{label} mutation altered the original source tree')
        return {'mutation': label, 'file': relative, 'law': law,
                'observations': observed, 'typed_mutant': True,
                'whole_source_mutation_guard': True}

    task_results = run_tasks([
        lambda: verdict(command, proof, environment, evidence / 'proof.log'),
        lambda: check_only(command, directory / 'Comparison.bend', environment, evidence / 'comparison-proof.log'),
        check_direct,
        lambda: observations(command, environment, directory, evidence / 'bend.log', 'Comparison.bend'),
        lambda: json.loads(run(['lake', 'env', 'lean', '--run', 'tests/bend_resolved_syntax_comparison.lean'],
                               ROOT, environment, evidence / 'lean.log')),
        *[(lambda m=entry: run_mutation(m)) for entry in MUTATIONS],
    ])
    bend, lean = task_results[3], task_results[4]
    results = task_results[5:]
    if bend != lean or bend != EXPECTED:
        raise RuntimeError('Bend, Lean and specified resolved syntax observations disagree')
    verdict(command, proof, environment, evidence / 'restored-proof.log')
    (evidence / 'result.json').write_text(json.dumps({
        'sources': {p.relative_to(original).as_posix(): digest(p)
                    for p in original.rglob('*.bend')},
        'resolved_syntax_laws_kernel_checked': True,
        'observations_agree': True,
        'original_observations': bend,
        'independent_mutations': results,
        'mathematical_correspondence': 'Clafer.BendResolvedSyntax',
        'cross_language_equivalence_proved': False,
    }, indent=2) + '\n')
    print('Bend resolved syntax, Lean comparison and both semantic mutations passed.', flush=True)
