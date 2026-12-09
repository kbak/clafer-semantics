"""Check compatible vocabulary laws with full arity-permutation mutation."""

import json
import re
import shutil

from runtime import ROOT, digest
from support import run, verdict
from semantic_equality import observations


LAWS = (
    'projection_vertex',
    'projection_edge',
    'actual_output',
    'isolated_center',
    'repeated_arguments',
    'coherence_identity_reflect',
    'coherence_left_reflect',
    'formula_refl',
    'formula_cast_valid',
    'formula_translate_symbol',
    'embed_valid_at',
    'embed_translate',
    'embed_injective_at',
    'embed_formula',
    'injective_formulas',
    'formulaequality_sym',
    'formulaequality_trans',
    'formulaequality_actual_injective',
    'formulaequality_embedded_injective',
    'builtins_valid',
    'extension_valid',
    'extension_signature',
    'extension_interpretation',
    'extension_recover_forward',
    'extension_recover_backward',
    'meaning_satisfies_forward',
    'meaning_satisfies_backward',
    'meaning_respects',
    'meaning_interpretation',
    'fixture_perm_valid',
    'fixture_perm_inverse',
    'fixture_vocabulary',
    'fixture_included',
    'fixture_repeated_included',
    'fixture_isolated_included',
    'fixture_interpretation',
    'fixture_restricted_interpretation',
    'fixture_satisfies_permuted',
    'fixture_recovered',
    'fixture_extra_satisfied',
    'fixture_actual_injectivity',
    'observations',
)


# [itest->req~formalcd-signature-extension~1]
def check_vocabulary(command, environment, out):
    evidence = out / 'vocabulary'
    evidence.mkdir()
    original = out / 'original'
    directory = original / 'FormalCD/vocabulary'
    proof = directory / 'PROOF.bend'
    declared = set(re.findall(r'^law ([A-Za-z_][A-Za-z_0-9]*):',
                              (directory / 'LAWS.bend').read_text(), re.MULTILINE))
    if declared != set(LAWS):
        raise RuntimeError('Vocabulary law declarations differ from the checked inventory')
    verdict(command, proof, environment, evidence / 'proof.log')
    book = evidence / 'proof.bendtt'
    run([*command, str(proof), '-o', str(book)], directory, environment, evidence / 'elaboration.log')
    exported = book.read_text()
    for name in LAWS:
        if not re.search(r'^LAWS_3a_' + name.replace('_', '__') + r' :', exported, re.MULTILINE):
            raise RuntimeError(f'Vocabulary law absent from kernel input: {name}')
    direct = run([environment['BENDTT'], str(book)], evidence, environment, evidence / 'direct.log')
    if direct.strip() != 'ALL PROOFS CHECK':
        raise RuntimeError('Missing direct vocabulary kernel verdict')

    bend = observations(command, environment, directory, evidence / 'bend.log')
    lean = json.loads(run(['lake', 'env', 'lean', '--run', 'tests/bend_vocabulary_comparison.lean'],
                          ROOT, environment, evidence / 'lean.log'))
    if bend != lean or bend != [1, 1, 0, 7, 1]:
        raise RuntimeError('Bend, Lean and specified vocabulary observations disagree')

    mutant = evidence / 'mutant'
    shutil.copytree(original, mutant)
    fixture = mutant / 'FormalCD/vocabulary/Candidate.bend'
    source = fixture.read_text()
    before = '  True{}\n'
    if source.count(before) != 1:
        raise RuntimeError('Missing unique arity-permutation mutation site')
    fixture.write_text(source.replace(before, '  False{}\n'))
    for path in original.rglob('*.bend'):
        relative = path.relative_to(original)
        if relative.as_posix() != 'FormalCD/vocabulary/Candidate.bend' and digest(mutant / relative) != digest(path):
            raise RuntimeError(f'Vocabulary mutation changed {relative}')
    verdict(command, fixture.parent / 'Fixture.bend', environment, evidence / 'mutant-code.log')
    if observations(command, environment, fixture.parent, evidence / 'mutant-observations.log') != [0, 0, 0, 7, 1]:
        raise RuntimeError('Mutation did not change the actual arity projection')
    failure = run([*command, str(fixture.parent / 'PROOF.bend'), '--verdict'], fixture.parent, environment,
                  evidence / 'mutation-proof.log', success=False)
    if not all(token in failure for token in
               ('SOME PROOFS FAIL', 'expected', 'observed', 'Location: Laws.projection_vertex')):
        raise RuntimeError('Vocabulary mutation failed outside the fixed full arity-projection law')
    verdict(command, proof, environment, evidence / 'restored-proof.log')
    (evidence / 'result.json').write_text(json.dumps({
        'sources': {p.relative_to(original).as_posix(): digest(p) for p in original.rglob('*.bend')},
        'vocabulary_laws_kernel_checked': True,
        'observations_agree': True,
        'arity_permutation_mutation_rejected': True,
        'mathematical_correspondence': 'FormalCD.BendVocabulary',
        'cross_language_equivalence_proved': False,
    }, indent=2) + '\n')
    print('Bend vocabulary laws, Lean comparison and arity-permutation mutation passed.', flush=True)
