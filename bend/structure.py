"""Check FormalCD metadata and defaults with full-binding mutation."""

import json
import re
import shutil

from runtime import ROOT, digest
from support import run, verdict
from semantic_equality import observations


LAWS = (
    'candidate_binding',
    'name_refl',
    'name_sym',
    'name_trans',
    'metadata_canonical',
    'metadata_unreserved',
    'metadata_unique',
    'metadata_inclusion_named',
    'arrow_valid',
    'arrow_translated',
    'arrow_inclusion_valid',
    'arrow_set_valued_valid',
    'arrow_embedded_translated',
    'raw_forget',
    'fixture_naming',
    'fixture_defaults',
    'fixture_well_formed',
    'fixture_diagram',
    'fixture_bag_no_default',
    'fixture_authored_bag',
    'fixture_authored_total',
    'fixture_candidate_valid',
    'fixture_wrong_predefined_rejected',
    'fixture_reserved_user_rejected',
    'fixture_duplicate_rejected',
    'fixture_wrong_inclusion_rejected',
    'fixture_missing_inclusion',
    'fixture_missing_ordinary',
    'fixture_no_model',
    'fixture_repeated_names',
    'fixture_inclusion_names',
    'fixture_infinite_names',
    'fixture_translated',
    'scalar_zero',
    'scalar_before_surrogate',
    'scalar_surrogate_start',
    'scalar_surrogate_end',
    'scalar_after_surrogate',
    'scalar_last',
    'scalar_too_large',
    'observations',
    'supported_build',
    'supported_split',
    'supported_forget',
    'supported_fixture',
)


# [itest->req~formalcd-structure~1]
# [itest->req~formalcd-naming~1]
# [itest->req~formalcd-declarations~1]
# [itest->req~formalcd-examples~1]
def check_structure(command, environment, out):
    evidence = out / 'structure'
    evidence.mkdir()
    original = out / 'original'
    directory = original / 'FormalCD/structure'
    proof = directory / 'PROOF.bend'
    declared = set(re.findall(r'^law ([A-Za-z_][A-Za-z_0-9]*):',
                              (directory / 'LAWS.bend').read_text(), re.MULTILINE))
    if declared != set(LAWS):
        raise RuntimeError('Structure law declarations differ from the checked inventory')
    verdict(command, proof, environment, evidence / 'proof.log')
    book = evidence / 'proof.bendtt'
    run([*command, str(proof), '-o', str(book)], directory, environment, evidence / 'elaboration.log')
    exported = book.read_text()
    for name in LAWS:
        if not re.search(r'^LAWS_3a_' + name.replace('_', '__') + r' :', exported, re.MULTILINE):
            raise RuntimeError(f'Structure law absent from kernel input: {name}')
    direct = run([environment['BENDTT'], str(book)], evidence, environment, evidence / 'direct.log')
    if direct.strip() != 'ALL PROOFS CHECK':
        raise RuntimeError('Missing direct structure kernel verdict')

    bend = observations(command, environment, directory, evidence / 'bend.log')
    lean = json.loads(run(['lake', 'env', 'lean', '--run', 'tests/bend_structure_comparison.lean'],
                          ROOT, environment, evidence / 'lean.log'))
    if bend != lean or bend != [2, 4, 3, 0, 3, 4]:
        raise RuntimeError('Bend, Lean and specified structure observations disagree')

    mutant = evidence / 'mutant'
    shutil.copytree(original, mutant)
    fixture = mutant / 'FormalCD/structure/Fixture.bend'
    source = fixture.read_text()
    before = 'def candidate_edge(e: Edge) -> Edge:\n  e\n'
    if source.count(before) != 1:
        raise RuntimeError('Missing unique full-binding mutation site')
    fixture.write_text(source.replace(before, 'def candidate_edge(e: Edge) -> Edge:\n  OrdinaryArrow{}\n'))
    for path in original.rglob('*.bend'):
        relative = path.relative_to(original)
        if relative.as_posix() != 'FormalCD/structure/Fixture.bend' and digest(mutant / relative) != digest(path):
            raise RuntimeError(f'Structure mutation changed {relative}')
    verdict(command, fixture.parent / 'Fixture.bend', environment, evidence / 'mutant-code.log')
    if observations(command, environment, fixture.parent, evidence / 'mutant-observations.log') != [2, 2, 3, 0, 3, 4]:
        raise RuntimeError('Mutation did not change the actual full default binding')
    failure = run([*command, str(fixture.parent / 'PROOF.bend'), '--verdict'], fixture.parent, environment,
                  evidence / 'mutation-proof.log', success=False)
    if not all(token in failure for token in
               ('SOME PROOFS FAIL', 'expected', 'observed', 'Location: Laws.candidate_binding')):
        raise RuntimeError('Structure mutation failed outside the fixed full default-binding law')
    verdict(command, proof, environment, evidence / 'restored-proof.log')
    (evidence / 'result.json').write_text(json.dumps({
        'sources': {p.relative_to(original).as_posix(): digest(p) for p in original.rglob('*.bend')},
        'structure_laws_kernel_checked': True,
        'observations_agree': True,
        'full_binding_mutation_rejected': True,
        'mathematical_correspondence': 'FormalCD.BendStructure',
        'cross_language_equivalence_proved': False,
    }, indent=2) + '\n')
    print('Bend structure laws, Lean comparison and full-binding mutation passed.', flush=True)
