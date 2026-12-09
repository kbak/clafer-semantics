"""Check canonical name discipline and an admitted wrong-decoder mutation."""

import json
import re
import shutil

from runtime import ROOT, digest
from support import run, verdict
from semantic_equality import observations


LAWS = (
    'context_valid',
    'packet_vertex_exact',
    'packet_edge_exact',
    'packet_full_map_same',
    'naming_names',
    'naming_predefined_names',
    'naming_user_names',
    'naming_unique_identifier',
    'realized_forward',
    'realized_backward',
    'reserved_forward',
    'reserved_backward',
    'kinds_single_forward',
    'kinds_single_backward',
    'kinds_domain_forward',
    'kinds_domain_backward',
    'inclusion_inclusion_names',
    'functionpath_function_comp',
    'functionpath_function_same',
    'functionpath_three',
    'square_agreement',
    'square_restriction',
    'admission_restricted',
    'construct_discipline',
    'construct_meaning',
    'primary_naming',
    'primary_admitted',
    'fixture_context',
    'fixture_discipline',
    'fixture_meaning',
    'candidate_valid',
    'decoderlaw_names',
    'user_naming',
    'user_context',
    'user_discipline',
    'user_unrealized_alias',
    'inclusionfixture_naming',
    'inclusionfixture_name',
    'observations',
)


# [itest->req~formalcd-metamodel-realization~1]
# [itest->req~formalcd-realization-boundaries~1]
# [itest->req~formalcd-naming~1]
def check_canonical_names(command, environment, out):
    evidence = out / 'canonical_names'
    evidence.mkdir()
    original = out / 'original'
    directory = original / 'FormalCD/canonical_names'
    proof = directory / 'PROOF.bend'
    declared = set(re.findall(r'^law ([A-Za-z_][A-Za-z_0-9]*):',
                              (directory / 'LAWS.bend').read_text(), re.MULTILINE))
    if declared != set(LAWS):
        raise RuntimeError('CanonicalNames law declarations differ from the checked inventory')
    verdict(command, proof, environment, evidence / 'proof.log')
    book = evidence / 'proof.bendtt'
    run([*command, str(proof), '-o', str(book)], directory, environment, evidence / 'elaboration.log')
    exported = book.read_text()
    for name in LAWS:
        if not re.search(r'^LAWS_3a_' + name.replace('_', '__') + r' :', exported, re.MULTILINE):
            raise RuntimeError(f'CanonicalNames law absent from kernel input: {name}')
    direct = run([environment['BENDTT'], str(book)], evidence, environment, evidence / 'direct.log')
    if direct.strip() != 'ALL PROOFS CHECK':
        raise RuntimeError('Missing direct canonical_names kernel verdict')

    bend = observations(command, environment, directory, evidence / 'bend.log', 'Comparison.bend')
    lean = json.loads(run(['lake', 'env', 'lean', '--run', 'tests/bend_canonical_names_comparison.lean'],
                          ROOT, environment, evidence / 'lean.log'))
    if bend != lean or bend != [1, 1, 1, 0, 1, 0, 1, 1, 1, 1, 1]:
        raise RuntimeError('Bend, Lean and specified canonical_names observations disagree')

    mutant = evidence / 'mutant'
    shutil.copytree(original, mutant)
    fixture = mutant / 'FormalCD/canonical_names/Candidate.bend'
    source = fixture.read_text()
    before = 'def class_name(v: Bool) -> Name.Name:\n  Name.Name{"Reserved",{==}}\n'
    if source.count(before) != 1:
        raise RuntimeError('Missing unique name-decoder mutation site')
    fixture.write_text(source.replace(before, before.replace('Reserved', 'Wrong')))
    for path in original.rglob('*.bend'):
        relative = path.relative_to(original)
        if relative.as_posix() != 'FormalCD/canonical_names/Candidate.bend' and digest(mutant / relative) != digest(path):
            raise RuntimeError(f'CanonicalNames mutation changed {relative}')
    verdict(command, fixture, environment, evidence / 'mutant-context.log')
    verdict(command, fixture.parent / 'Comparison.bend', environment, evidence / 'mutant-code.log')
    if observations(command, environment, fixture.parent, evidence / 'mutant-observations.log', 'Comparison.bend') != [0, 0, 1, 0, 1, 0, 1, 1, 1, 1, 1]:
        raise RuntimeError('Mutation did not change the actual decoded names')
    failure = run([*command, str(fixture.parent / 'PROOF.bend'), '--verdict'], fixture.parent, environment,
                  evidence / 'mutation-proof.log', success=False)
    if not all(token in failure for token in
               ('SOME PROOFS FAIL', 'expected', 'observed', 'names_at')):
        raise RuntimeError('CanonicalNames mutation failed outside the fixed naming law')
    verdict(command, proof, environment, evidence / 'restored-proof.log')
    (evidence / 'result.json').write_text(json.dumps({
        'sources': {p.relative_to(original).as_posix(): digest(p) for p in original.rglob('*.bend')},
        'canonical_names_laws_kernel_checked': True,
        'observations_agree': True,
        'name_decoder_mutation_rejected': True,
        'mathematical_correspondence': 'FormalCD.BendCanonicalNames',
        'cross_language_equivalence_proved': False,
    }, indent=2) + '\n')
    print('Bend canonical name discipline, Lean comparison and name-decoder mutation passed.', flush=True)
