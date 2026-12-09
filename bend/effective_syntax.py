"""Check effective formula identities and original indexed argument occurrences."""

import json
import re
import shutil

from runtime import ROOT, digest
from support import run, verdict
from semantic_equality import observations


LAWS = (
    'bank_identity_forward',
    'bank_identity_of_keys',
    'bank_keys_of_identity',
    'bank_registered',
    'bank_complete',
    'arguments_family',
    'arguments_target_exact',
    'fiber_head_extract',
    'fiber_extract_head',
    'fiber_index_roundtrip',
    'fiber_fiber_roundtrip',
    'conditions_arguments_refl',
    'conditions_arguments_symm',
    'fixture_canonical_identity',
    'fixture_infinite_bank',
    'fixture_isolated_distinct',
    'fixture_unsupported',
    'fixture_zero_arguments',
    'fixture_empty_bank',
    'fixture_empty_supported',
    'fixture_same_empty_bags',
    'fixture_not_separated',
    'repeated_bank',
    'repeated_arguments',
    'repeated_repeated_distinct',
    'repeated_recovered',
    'repeated_reorder',
    'repeated_supported',
    'repeated_separated',
    'repeated_count_exact',
    'observations',
)


# [itest->req~formalcd-metamodel-realization~1]
# [itest->req~formalcd-realization-boundaries~1]
# [itest->req~formalcd-formula-identity~1]
def check_effective_syntax(command, environment, out):
    evidence = out / 'effective_syntax'
    evidence.mkdir()
    original = out / 'original'
    directory = original / 'FormalCD/realization'
    proof = directory / 'PROOF.bend'
    declared = set(re.findall(r'^law ([A-Za-z_][A-Za-z_0-9]*):',
                              (directory / 'LAWS.bend').read_text(), re.MULTILINE))
    if declared != set(LAWS):
        raise RuntimeError('EffectiveSyntax law declarations differ from the checked inventory')
    verdict(command, proof, environment, evidence / 'proof.log')
    book = evidence / 'proof.bendtt'
    run([*command, str(proof), '-o', str(book)], directory, environment, evidence / 'elaboration.log')
    exported = book.read_text()
    for name in LAWS:
        if not re.search(r'^LAWS_3a_' + name.replace('_', '__') + r' :', exported, re.MULTILINE):
            raise RuntimeError(f'EffectiveSyntax law absent from kernel input: {name}')
    direct = run([environment['BENDTT'], str(book)], evidence, environment, evidence / 'direct.log')
    if direct.strip() != 'ALL PROOFS CHECK':
        raise RuntimeError('Missing direct effective_syntax kernel verdict')

    bend = observations(command, environment, directory, evidence / 'bend.log', 'Observation.bend')
    lean = json.loads(run(['lake', 'env', 'lean', '--run', 'tests/bend_effective_syntax_comparison.lean'],
                          ROOT, environment, evidence / 'lean.log'))
    if bend != lean or bend != [0, 1, 7, 2, 0, 1]:
        raise RuntimeError('Bend, Lean and specified effective_syntax observations disagree')

    mutant = evidence / 'mutant'
    shutil.copytree(original, mutant)
    fixture = mutant / 'FormalCD/realization/Candidate.bend'
    source = fixture.read_text()
    before = '  value\n'
    if source.count(before) != 1:
        raise RuntimeError('Missing unique isolated-vertex mutation site')
    fixture.write_text(source.replace(before, '  0n\n'))
    for path in original.rglob('*.bend'):
        relative = path.relative_to(original)
        if relative.as_posix() != 'FormalCD/realization/Candidate.bend' and digest(mutant / relative) != digest(path):
            raise RuntimeError(f'EffectiveSyntax mutation changed {relative}')
    verdict(command, fixture.parent / 'Observation.bend', environment, evidence / 'mutant-code.log')
    if observations(command, environment, fixture.parent, evidence / 'mutant-observations.log', 'Observation.bend') != [0, 0, 0, 2, 0, 1]:
        raise RuntimeError('Mutation did not change the actual represented isolated vertices')
    failure = run([*command, str(fixture.parent / 'PROOF.bend'), '--verdict'], fixture.parent, environment,
                  evidence / 'mutation-proof.log', success=False)
    if not all(token in failure for token in
               ('SOME PROOFS FAIL', 'expected', 'observed', 'canonical_identity')):
        raise RuntimeError('EffectiveSyntax mutation failed outside the fixed full formula-identity law')
    verdict(command, proof, environment, evidence / 'restored-proof.log')
    (evidence / 'result.json').write_text(json.dumps({
        'sources': {p.relative_to(original).as_posix(): digest(p) for p in original.rglob('*.bend')},
        'effective_syntax_laws_kernel_checked': True,
        'observations_agree': True,
        'isolated_vertex_mutation_rejected': True,
        'mathematical_correspondence': 'FormalCD.BendEffectiveSyntax',
        'cross_language_equivalence_proved': False,
    }, indent=2) + '\n')
    print('Bend effective formula banks, indexed arguments, Lean comparison and isolated-vertex mutation passed.', flush=True)
