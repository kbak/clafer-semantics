"""Check FormalCD morphisms and model reduct with isolated-vertex mutation."""

import json
import re
import shutil

from runtime import ROOT, digest
from support import run, verdict
from semantic_equality import observations


LAWS = (
    'reduct_isolated',
    'candidate_whole_map',
    'noninjective',
    'metadata_identity',
    'metadata_compose',
    'hom_identity',
    'hom_compose',
    'hom_identity_between',
    'hom_compose_between',
    'category_refl',
    'category_sym',
    'category_trans',
    'category_ext_map',
    'category_ext_dp',
    'category_identity_left',
    'category_identity_right',
    'category_associative',
    'category_forget_identity',
    'category_forget_compose',
    'reduct_reduct',
    'reduct_interpreted',
    'reduct_map',
    'reduct_identity',
    'reduct_composition',
    'fixture_source',
    'fixture_target',
    'fixture_final',
    'fixture_collapse',
    'fixture_swap',
    'fixture_composite',
    'fixture_interpretation',
    'fixture_restricted',
    'fixture_alternative',
    'fixture_identity_not_model',
    'negativefixture_diagram',
    'negativefixture_dp',
    'negativefixture_changed_class',
    'negativefixture_changed_map',
    'negativefixture_mode_diagram',
    'negativefixture_mode_preserved',
    'negativefixture_bag_to_ordinary',
    'negativefixture_ordinary_to_inclusion',
    'negativefixture_annotated_diagram',
    'negativefixture_annotated_dp',
    'negativefixture_annotations_preserved',
    'negativefixture_changed_identifier',
    'negativefixture_missing_annotation',
    'observations',
)


# [itest->req~formalcd-morphisms~1]
# [itest->req~formalcd-examples~1]
# [itest->req~dpgraph-model-reduct~1]
def check_formalcd_morphism(command, environment, out):
    evidence = out / 'formalcd_morphism'
    evidence.mkdir()
    original = out / 'original'
    directory = original / 'FormalCD/morphisms'
    proof = directory / 'PROOF.bend'
    declared = set(re.findall(r'^law ([A-Za-z_][A-Za-z_0-9]*):',
                              (directory / 'LAWS.bend').read_text(), re.MULTILINE))
    if declared != set(LAWS):
        raise RuntimeError('Morphism law declarations differ from the checked inventory')
    verdict(command, proof, environment, evidence / 'proof.log')
    book = evidence / 'proof.bendtt'
    run([*command, str(proof), '-o', str(book)], directory, environment, evidence / 'elaboration.log')
    exported = book.read_text()
    for name in LAWS:
        if not re.search(r'^LAWS_3a_' + name.replace('_', '__') + r' :', exported, re.MULTILINE):
            raise RuntimeError(f'Morphism law absent from kernel input: {name}')
    direct = run([environment['BENDTT'], str(book)], evidence, environment, evidence / 'direct.log')
    if direct.strip() != 'ALL PROOFS CHECK':
        raise RuntimeError('Missing direct formalcd_morphism kernel verdict')

    bend = observations(command, environment, directory, evidence / 'bend.log')
    lean = json.loads(run(['lake', 'env', 'lean', '--run', 'tests/bend_formalcd_morphism_comparison.lean'],
                          ROOT, environment, evidence / 'lean.log'))
    if bend != lean or bend != [0, 0, 1, 2, 1]:
        raise RuntimeError('Bend, Lean and specified formalcd_morphism observations disagree')

    mutant = evidence / 'mutant'
    shutil.copytree(original, mutant)
    fixture = mutant / 'FormalCD/morphisms/Candidate.bend'
    source = fixture.read_text()
    before = '  True{}\n'
    if source.count(before) != 1:
        raise RuntimeError('Missing unique isolated-vertex mutation site')
    fixture.write_text(source.replace(before, '  False{}\n'))
    for path in original.rglob('*.bend'):
        relative = path.relative_to(original)
        if relative.as_posix() != 'FormalCD/morphisms/Candidate.bend' and digest(mutant / relative) != digest(path):
            raise RuntimeError(f'Morphism mutation changed {relative}')
    verdict(command, fixture.parent / 'Fixture.bend', environment, evidence / 'mutant-code.log')
    if observations(command, environment, fixture.parent, evidence / 'mutant-observations.log') != [0, 0, 1, 0, 1]:
        raise RuntimeError('Mutation did not change the actual isolated-vertex reduct action')
    failure = run([*command, str(fixture.parent / 'PROOF.bend'), '--verdict'], fixture.parent, environment,
                  evidence / 'mutation-proof.log', success=False)
    if not all(token in failure for token in
               ('SOME PROOFS FAIL', 'expected', 'observed', 'Location: Laws.reduct_isolated')):
        raise RuntimeError('Morphism mutation failed outside the fixed full reduct law')
    verdict(command, proof, environment, evidence / 'restored-proof.log')
    (evidence / 'result.json').write_text(json.dumps({
        'sources': {p.relative_to(original).as_posix(): digest(p) for p in original.rglob('*.bend')},
        'formalcd_morphism_laws_kernel_checked': True,
        'observations_agree': True,
        'isolated_vertex_mutation_rejected': True,
        'mathematical_correspondence': 'FormalCD.BendMorphism',
        'cross_language_equivalence_proved': False,
    }, indent=2) + '\n')
    print('Bend FormalCD morphism laws, Lean comparison and isolated-vertex mutation passed.', flush=True)
