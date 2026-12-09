"""Check FormalCD metadata descent with actual returned-name mutation."""

import json
import re
import shutil

from runtime import ROOT, digest
from support import run, verdict
from semantic_equality import observations


LAWS = (
    'candidate_class_labels',
    'value_realizes',
    'value_labeling',
    'value_labeling_same',
    'value_representative_independent',
    'metadata_labeling',
    'metadata_annotation_observation',
    'naming_canonical',
    'naming_user',
    'naming_inclusion',
    'naming_unique',
    'naming_descend',
    'defaults_transfer',
    'defaults_descend',
    'raw_raw',
    'raw_build',
    'fixture_vertices_valid',
    'fixture_edges_valid',
    'fixture_label_valid',
    'fixture_used_valid',
    'fixture_compatible',
    'fixture_labels',
    'fixture_source_naming',
    'fixture_target_naming',
    'fixture_bank_valid',
    'fixture_source_defaults',
    'fixture_target_defaults',
    'fixture_target_diagram',
    'fixture_actual_labels',
    'fixture_source_occurrence_unique_rejected',
    'fixture_selected_copies',
    'fixture_merged_referents',
    'fixture_parallel_distinct',
    'fixture_repeated_declarations',
    'fixture_repeated_binding',
    'fixture_authored_bag',
    'fixture_bag_no_default',
    'fixture_conflicting_names_rejected',
    'fixture_conflicting_modes_rejected',
    'fixture_different_referents_rejected',
    'fixture_missing_ordinary',
    'fixture_missing_inclusion',
    'fixture_actual_authored_bag',
    'fixture_actual_no_bag_default',
    'fixture_incidence_conflict',
    'fixture_unused_ambient_valid',
    'fixture_unused_absent',
    'fixture_infinite_identity',
    'observations',
)


# [itest->req~formalcd-referent-descent~1]
def check_referent_descent(command, environment, out):
    evidence = out / 'referent_descent'
    evidence.mkdir()
    original = out / 'original'
    directory = original / 'FormalCD/descent'
    proof = directory / 'PROOF.bend'
    declared = set(re.findall(r'^law ([A-Za-z_][A-Za-z_0-9]*):',
                              (directory / 'LAWS.bend').read_text(), re.MULTILINE))
    if declared != set(LAWS):
        raise RuntimeError('ReferentDescent law declarations differ from the checked inventory')
    verdict(command, proof, environment, evidence / 'proof.log')
    book = evidence / 'proof.bendtt'
    run([*command, str(proof), '-o', str(book)], directory, environment, evidence / 'elaboration.log')
    exported = book.read_text()
    for name in LAWS:
        if not re.search(r'^LAWS_3a_' + name.replace('_', '__') + r' :', exported, re.MULTILINE):
            raise RuntimeError(f'ReferentDescent law absent from kernel input: {name}')
    direct = run([environment['BENDTT'], str(book)], evidence, environment, evidence / 'direct.log')
    if direct.strip() != 'ALL PROOFS CHECK':
        raise RuntimeError('Missing direct referent_descent kernel verdict')

    bend = observations(command, environment, directory, evidence / 'bend.log', filename='Candidate.bend')
    lean = json.loads(run(['lake', 'env', 'lean', '--run', 'tests/bend_referent_descent_comparison.lean'],
                          ROOT, environment, evidence / 'lean.log'))
    if bend != lean or bend != [4, 4, 0, 9, 2]:
        raise RuntimeError('Bend, Lean and specified referent_descent observations disagree')

    mutant = evidence / 'mutant'
    shutil.copytree(original, mutant)
    fixture = mutant / 'FormalCD/descent/Candidate.bend'
    source = fixture.read_text()
    before = 'def flavor() -> Bool:\n  False{}\n'
    if source.count(before) != 1:
        raise RuntimeError('Missing unique metadata mutation site')
    fixture.write_text(source.replace(before, 'def flavor() -> Bool:\n  True{}\n'))
    for path in original.rglob('*.bend'):
        relative = path.relative_to(original)
        if relative.as_posix() != 'FormalCD/descent/Candidate.bend' and digest(mutant / relative) != digest(path):
            raise RuntimeError(f'ReferentDescent mutation changed {relative}')
    verdict(command, fixture, environment, evidence / 'mutant-code.log')
    if observations(command, environment, fixture.parent, evidence / 'mutant-observations.log', filename='Candidate.bend') != [5, 4, 0, 9, 2]:
        raise RuntimeError('Mutation did not change the actual returned class name')
    failure = run([*command, str(fixture.parent / 'PROOF.bend'), '--verdict'], fixture.parent, environment,
                  evidence / 'mutation-proof.log', success=False)
    if not all(token in failure for token in
               ('SOME PROOFS FAIL', 'expected', 'observed', 'Location: Laws.candidate_class_labels')):
        raise RuntimeError('ReferentDescent mutation failed outside the fixed original-name labeling law')
    verdict(command, proof, environment, evidence / 'restored-proof.log')
    (evidence / 'result.json').write_text(json.dumps({
        'sources': {p.relative_to(original).as_posix(): digest(p) for p in original.rglob('*.bend')},
        'referent_descent_laws_kernel_checked': True,
        'observations_agree': True,
        'metadata_mutation_rejected': True,
        'mathematical_correspondence': 'FormalCD.BendReferentDescent',
        'cross_language_equivalence_proved': False,
    }, indent=2) + '\n')
    print('Bend referent-descent laws, Lean comparison and metadata mutation passed.', flush=True)
