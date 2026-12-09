"""Check unary span predicates, Lean agreement and a target-count mutation."""

import json
import re
import shutil

from runtime import ROOT, digest
from support import run, verdict
from semantic_equality import observations


LAWS = (
    'checker_sound', 'checker_complete', 'total_to_fibers', 'total_of_fibers',
    'single_to_fibers', 'single_of_fibers', 'set_to_fibers', 'set_of_fibers',
    'single_to_set', 'fiber_eval_respects', 'duplicate_single', 'unit_total',
    'duplicate_fibers', 'parallel_not_single', 'parallel_target_unique',
    'two_targets_set', 'two_targets_not_single', 'two_targets_fibers',
    'empty_valid', 'empty_single', 'empty_not_total', 'empty_source_total',
    'infinite_total', 'infinite_single', 'infinite_valid',
    'infinite_single_from_fibers', 'infinite_set_from_fibers',
    'infinite_indices', 'observations',
)


# [itest->req~predicate-unary-maps~1]
# [itest->req~predicate-examples~1]
# [itest->req~span-family-correspondence~1]
# [itest->req~span-set-valuedness~1]
# [itest->req~span-examples~1]
def check_unary_predicates(command, environment, out):
    evidence = out / 'unary-predicates'
    evidence.mkdir()
    original = out / 'original/DPGraph'
    directory = original / 'predicates'
    proof = directory / 'PROOF.bend'
    declared = set(re.findall(r'^law ([A-Za-z_][A-Za-z_0-9]*):',
                              (directory / 'LAWS.bend').read_text(), re.MULTILINE))
    if declared != set(LAWS):
        raise RuntimeError('Unary predicate law declarations differ from the checked inventory')
    verdict(command, proof, environment, evidence / 'proof.log')
    book = evidence / 'proof.bendtt'
    run([*command, str(proof), '-o', str(book)], directory, environment, evidence / 'elaboration.log')
    exported = book.read_text()
    for name in LAWS:
        if not re.search(r'^LAWS_3a_' + name.replace('_', '__') + r' :', exported, re.MULTILINE):
            raise RuntimeError(f'Unary predicate law absent from kernel input: {name}')
    direct = run([environment['BENDTT'], str(book)], evidence, environment, evidence / 'direct.log')
    if direct.strip() != 'ALL PROOFS CHECK':
        raise RuntimeError('Missing direct unary predicate kernel verdict')

    bend = observations(command, environment, directory, evidence / 'bend.log')
    lean = json.loads(run(['lake', 'env', 'lean', '--run', 'tests/bend_unary_comparison.lean'],
                          ROOT, environment, evidence / 'lean.log'))
    if bend != lean or bend != [0, 1, 0, 1, 5]:
        raise RuntimeError('Bend, Lean and specified unary observations disagree')

    mutant = evidence / 'mutant/DPGraph'
    shutil.copytree(original, mutant)
    checker = mutant / 'predicates/TwoSupport.bend'
    source = checker.read_text()
    before = '  condition(s0,s1,k0,k1)\n'
    if source.count(before) != 1:
        raise RuntimeError('Missing unique target-count mutation site')
    checker.write_text(source.replace(before, '  condition(s0,s1,t0,t1)\n'))
    for path in original.rglob('*.bend'):
        relative = path.relative_to(original)
        if relative.as_posix() != 'predicates/TwoSupport.bend' and digest(mutant / relative) != digest(path):
            raise RuntimeError(f'Target-count mutation changed {relative}')
    verdict(command, checker, environment, evidence / 'mutant-code.log')
    if observations(command, environment, checker.parent, evidence / 'mutant-observations.log') != [1, 1, 0, 1, 5]:
        raise RuntimeError('Mutation did not accept distinct link keys with one target')
    failure = run([*command, str(checker.parent / 'PROOF.bend'), '--verdict'], checker.parent, environment,
                  evidence / 'mutation-proof.log', success=False)
    if not all(token in failure for token in
               ('SOME PROOFS FAIL', 'expected', 'observed', 'Location: Laws.checker_sound')):
        raise RuntimeError('Target-count mutation failed outside the independent checker soundness law')
    verdict(command, proof, environment, evidence / 'restored-proof.log')
    (evidence / 'result.json').write_text(json.dumps({
        'sources': {p.relative_to(original).as_posix(): digest(p) for p in original.rglob('*.bend')},
        'unary_laws_kernel_checked': True,
        'observations_agree': True,
        'target_count_mutation_rejected': True,
        'mathematical_correspondence': 'DPGraph.BendUnary',
        'cross_language_equivalence_proved': False,
    }, indent=2) + '\n')
    print('Bend unary predicate laws, Lean comparison and target-count mutation passed.', flush=True)
