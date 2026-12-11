"""Check the actual metamodel inventory and a count-preserving arrow mutation."""

import json
import re
import shutil
import stat

from parallel import run_tasks
from runtime import ROOT, digest
from support import run, verdict, verdict_bundle
from semantic_equality import observations


LAWS = (
    'declarations_declaration_index',
    'declarations_index_declaration',
    'aritylaws_arrow_index',
    'aritylaws_index_arrow',
    'classifier_classifies',
    'classifier_supported',
    'separation_separated',
    'bank_unique',
    'bank_exact',
    'bank_arguments',
    'enumeration_thirty_formulas',
    'enumeration_forty_six_arguments',
    'enumeration_declaration_at',
    'enumeration_arrow_length',
    'enumeration_arrow_at',
)
EXPECTED = [30, 46, 9, 4, 1]
MUTATED = [30, 46, 9, 4, 0]
MUTATION_FILE = 'FormalCD/self_inventory/Candidate.bend'


def source_snapshot(directory):
    """Pin every copied source file and mode, including immutable proof files."""
    return {path.relative_to(directory).as_posix():
            (digest(path), stat.S_IMODE(path.stat().st_mode))
            for path in directory.rglob('*') if path.is_file()}


def assert_single_mutation(before, after):
    if set(before) != set(after):
        raise RuntimeError('Inventory mutation changed the source file inventory')
    changed = {name for name in before if before[name] != after[name]}
    if changed != {MUTATION_FILE} or before[MUTATION_FILE][1] != after[MUTATION_FILE][1]:
        raise RuntimeError(f'Inventory mutation changed files outside its exact site: {sorted(changed)}')


# [itest->req~formalcd-metamodel-self-instance~1]
# [itest->req~formalcd-metamodel-realization~1]
def check_self_inventory(command, environment, out):
    evidence = out / 'self-inventory'
    evidence.mkdir()
    original = out / 'original'
    directory = original / 'FormalCD/self_inventory'
    proof = directory / 'PROOF.bend'
    declared = re.findall(r'^law ([A-Za-z_][A-Za-z_0-9]*):',
                          (directory / 'LAWS.bend').read_text(), re.MULTILINE)
    if len(declared) != len(LAWS) or set(declared) != set(LAWS):
        raise RuntimeError('Metamodel inventory laws differ from the checked inventory')
    baseline = source_snapshot(original)
    mutant = evidence / 'mutant'
    shutil.copytree(original, mutant)
    candidate = mutant / MUTATION_FILE
    source = candidate.read_text()
    before = 'case Index.ZeroIndex{}: Shape.NClassIn{}'
    after = 'case Index.ZeroIndex{}: Shape.NPredefStrIn{}'
    if source.count(before) != 1:
        raise RuntimeError('Missing unique second name-arity occurrence mutation site')
    candidate.write_text(source.replace(before, after))
    assert_single_mutation(baseline, source_snapshot(mutant))

    def check_direct():
        book = evidence / 'proof.bendtt'
        run([*command, str(proof), '-o', str(book)], directory, environment, evidence / 'elaboration.log')
        exported = book.read_text()
        for name in LAWS:
            if not re.search(r'^LAWS_3a_' + name.replace('_', '__') + r' :', exported, re.MULTILINE):
                raise RuntimeError(f'Metamodel inventory law absent from kernel input: {name}')
        direct = run([environment['BENDTT'], str(book)], evidence, environment, evidence / 'direct.log')
        if direct.strip() != 'ALL PROOFS CHECK':
            raise RuntimeError('Missing direct metamodel inventory kernel verdict')

    mutant_files = ('Candidate.bend', 'Arity.bend', 'Enumeration.bend', 'Fixture.bend', 'Comparison.bend')
    results = run_tasks([
        lambda: verdict(command, proof, environment, evidence / 'proof.log'),
        lambda: verdict(command, directory / 'Comparison.bend', environment, evidence / 'comparison-proof.log'),
        check_direct,
        lambda: observations(command, environment, directory, evidence / 'bend.log', 'Comparison.bend'),
        lambda: json.loads(run(['lake', 'env', 'lean', '--run', 'tests/bend_self_inventory_comparison.lean'],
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
        raise RuntimeError('Bend, Lean and specified metamodel inventories disagree')
    if observed != MUTATED or observed[:4] != bend[:4]:
        raise RuntimeError('Mutation failed to preserve counts while duplicating an original arrow')
    if (not all(token in failure for token in ('SOME PROOFS FAIL', 'expected', 'observed'))
            or not re.search(r'Location: (?:[A-Za-z_][A-Za-z_0-9]*\.)?(?:arrow_index|index_arrow)\b', failure)
            or 'ArityLaws.bend:' not in failure):
        raise RuntimeError('Inventory mutation failed outside the fixed original-arrow inverse law')
    assert_single_mutation(baseline, source_snapshot(mutant))
    if source_snapshot(original) != baseline:
        raise RuntimeError('Inventory mutation altered the original source tree')
    verdict(command, proof, environment, evidence / 'restored-proof.log')
    (evidence / 'result.json').write_text(json.dumps({
        'sources': {p.relative_to(original).as_posix(): digest(p)
                    for p in original.rglob('*.bend')},
        'inventory_laws_kernel_checked': True,
        'observations_agree': True,
        'original_observations': bend,
        'mutant_observations': observed,
        'count_preserving_arrow_mutation_rejected': True,
        'mutant_implementation_retained': True,
        'whole_source_mutation_guard': True,
        'mathematical_correspondence': 'FormalCD.BendMetamodelInventory',
        'cross_language_equivalence_proved': False,
    }, indent=2) + '\n')
    print('Bend metamodel inventory, Lean comparison and count-preserving mutation passed.', flush=True)
