"""Check cover/disjointness, Lean agreement and the equal-source overlap mutation."""

import json
import re
import shutil

from runtime import ROOT, digest
from support import run, verdict
from semantic_equality import observations


LAWS = (
    'zero_to_empty',
    'zero_of_empty',
    'zero_disjoint',
    'image',
    'preimage',
    'cover_forward',
    'cover_backward',
    'disjoint_forward',
    'disjoint_backward',
    'refl',
    'flip',
    'member',
    'partition_valid',
    'partition_cover',
    'partition_disjoint',
    'partition_bag',
    'bag_valid',
    'bag_cover_at',
    'bag_cover',
    'bag_disjoint',
    'transported_bag_cover',
    'transported_bag_disjoint',
    'bag_not_set',
    'repeated_valid',
    'repeated_inclusion',
    'repeated_cover',
    'repeated_rejected',
    'empty_disjoint',
    'empty_not_cover',
    'fixture_zero_disjoint',
    'zero_not_cover',
    'zero_empty_cover',
    'singleton_valid',
    'checker_sound',
    'checker_complete',
    'partition_index',
    'infinite_member',
    'infinite_link',
    'observations',
)


# [itest->req~span-representation~1]
# [itest->req~predicate-cover~1]
# [itest->req~predicate-disjointness~1]
# [itest->req~predicate-examples~1]
def check_coverage(command, environment, out):
    evidence = out / 'coverage'
    evidence.mkdir()
    original = out / 'original/DPGraph'
    directory = original / 'coverage'
    proof = directory / 'PROOF.bend'
    declared = set(re.findall(r'^law ([A-Za-z_][A-Za-z_0-9]*):',
                              (directory / 'LAWS.bend').read_text(), re.MULTILINE))
    if declared != set(LAWS):
        raise RuntimeError('Coverage law declarations differ from the checked inventory')
    verdict(command, proof, environment, evidence / 'proof.log')
    book = evidence / 'proof.bendtt'
    run([*command, str(proof), '-o', str(book)], directory, environment, evidence / 'elaboration.log')
    exported = book.read_text()
    for name in LAWS:
        if not re.search(r'^LAWS_3a_' + name.replace('_', '__') + r' :', exported, re.MULTILINE):
            raise RuntimeError(f'Coverage law absent from kernel input: {name}')
    direct = run([environment['BENDTT'], str(book)], evidence, environment, evidence / 'direct.log')
    if direct.strip() != 'ALL PROOFS CHECK':
        raise RuntimeError('Missing direct coverage kernel verdict')

    bend = observations(command, environment, directory, evidence / 'bend.log')
    lean = json.loads(run(['lake', 'env', 'lean', '--run', 'tests/bend_coverage_comparison.lean'],
                          ROOT, environment, evidence / 'lean.log'))
    if bend != lean or bend != [0, 0, 1, 1, 0, 1, 1, 5]:
        raise RuntimeError('Bend, Lean and specified coverage observations disagree')

    mutant = evidence / 'mutant/DPGraph'
    shutil.copytree(original, mutant)
    fixture = mutant / 'coverage/Fixture.bend'
    source = fixture.read_text()
    before = 'def candidate(s0: Bool, s1: Bool, t0: Bool, t1: Bool) -> Bool:\n  Bool.not(Two.equal(t0,t1))'
    if source.count(before) != 1:
        raise RuntimeError('Missing unique equal-source overlap mutation site')
    fixture.write_text(source.replace(before, 'def candidate(s0: Bool, s1: Bool, t0: Bool, t1: Bool) -> Bool:\n  Bool.or(Two.equal(s0,s1),Bool.not(Two.equal(t0,t1)))'))
    for path in original.rglob('*.bend'):
        relative = path.relative_to(original)
        if relative.as_posix() != 'coverage/Fixture.bend' and digest(mutant / relative) != digest(path):
            raise RuntimeError(f'Equal-source overlap mutation changed {relative}')
    verdict(command, fixture, environment, evidence / 'mutant-code.log')
    if observations(command, environment, fixture.parent, evidence / 'mutant-observations.log') != [1, 0, 1, 1, 0, 1, 1, 5]:
        raise RuntimeError('Mutation did not wrongly accept equal-source overlap')
    failure = run([*command, str(fixture.parent / 'PROOF.bend'), '--verdict'], fixture.parent, environment,
                  evidence / 'mutation-proof.log', success=False)
    if not all(token in failure for token in
               ('SOME PROOFS FAIL', 'expected', 'observed', 'Location: Laws.checker_sound')):
        raise RuntimeError('Equal-source overlap mutation failed outside the fixed disjointness soundness law')
    verdict(command, proof, environment, evidence / 'restored-proof.log')
    (evidence / 'result.json').write_text(json.dumps({
        'sources': {p.relative_to(original).as_posix(): digest(p) for p in original.rglob('*.bend')},
        'coverage_laws_kernel_checked': True,
        'observations_agree': True,
        'equal_source_overlap_mutation_rejected': True,
        'mathematical_correspondence': 'DPGraph.BendCoverage',
        'cross_language_equivalence_proved': False,
    }, indent=2) + '\n')
    print('Bend cover/disjointness laws, Lean comparison and equal-source overlap mutation passed.', flush=True)
