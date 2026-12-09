"""Check tagged syntax carriers, exact metamodel extents and reserved-name mutation."""

import json
import re
import shutil

from runtime import ROOT, digest
from support import run, verdict
from semantic_equality import observations


LAWS = (
    'booleanpaths_unique',
    'booleanpaths_true_unique',
    'names_same_to_equal',
    'tags_vertex_injective',
    'tags_arrow_injective',
    'tags_formula_injective',
    'tags_symbol_injective',
    'tags_text_injective',
    'tags_vertex_arrow_disjoint',
    'tags_vertex_formula_disjoint',
    'tags_vertex_symbol_disjoint',
    'tags_vertex_text_disjoint',
    'tags_arrow_formula_disjoint',
    'tags_arrow_symbol_disjoint',
    'tags_arrow_text_disjoint',
    'tags_formula_symbol_disjoint',
    'tags_formula_text_disjoint',
    'tags_symbol_text_disjoint',
    'subset_injective',
    'subset_projection_valid',
    'subset_admitted',
    'subset_make_underlying',
    'basic_classifiers_valid',
    'basic_classes_valid',
    'basic_maps_valid',
    'basic_formulas_valid',
    'basic_symbols_valid',
    'basic_strings_valid',
    'basic_subset_valid',
    'basic_classifiers_cover',
    'basic_subset_identity',
    'membership_predefined_member',
    'membership_predefined_index',
    'membership_inclusion_member',
    'membership_inclusion_exact',
    'membership_class_partition',
    'membership_subclass_carriers',
    'membership_class_disjoint',
    'reserved_valid',
    'reserved_all_names',
    'reserved_only_names',
    'reserved_duplicate_names',
    'extents_valid',
    'extents_admitted',
    'emptybank_exact',
    'fixture_reserved_complete',
    'fixture_exact_image',
    'fixture_duplicate_registry_names',
    'fixture_unrealized_name',
    'fixture_no_extra_name',
    'fixture_extents_valid',
    'fixture_same_class_names',
    'fixture_classes_distinct',
    'fixture_parallel_distinct',
    'fixture_no_predefined',
    'fixture_empty_formulas',
    'fixture_all_symbols',
    'fixture_all_strings',
    'fixture_singleton_partition',
    'fixture_primitive_partition',
    'fixture_inclusion_retained',
    'fixture_empty_bank',
    'candidate_shape_valid',
    'observations',
)


# [itest->req~formalcd-metamodel-realization~1]
# [itest->req~formalcd-realization-boundaries~1]
# [itest->req~formalcd-naming~1]
def check_tagged_extents(command, environment, out):
    evidence = out / 'tagged_extents'
    evidence.mkdir()
    original = out / 'original'
    directory = original / 'FormalCD/reification'
    proof = directory / 'PROOF.bend'
    declared = set(re.findall(r'^law ([A-Za-z_][A-Za-z_0-9]*):',
                              (directory / 'LAWS.bend').read_text(), re.MULTILINE))
    if declared != set(LAWS):
        raise RuntimeError('TaggedExtents law declarations differ from the checked inventory')
    verdict(command, proof, environment, evidence / 'proof.log')
    book = evidence / 'proof.bendtt'
    run([*command, str(proof), '-o', str(book)], directory, environment, evidence / 'elaboration.log')
    exported = book.read_text()
    for name in LAWS:
        if not re.search(r'^LAWS_3a_' + name.replace('_', '__') + r' :', exported, re.MULTILINE):
            raise RuntimeError(f'TaggedExtents law absent from kernel input: {name}')
    direct = run([environment['BENDTT'], str(book)], evidence, environment, evidence / 'direct.log')
    if direct.strip() != 'ALL PROOFS CHECK':
        raise RuntimeError('Missing direct tagged_extents kernel verdict')

    bend = observations(command, environment, directory, evidence / 'bend.log', 'Observation.bend')
    lean = json.loads(run(['lake', 'env', 'lean', '--run', 'tests/bend_tagged_extents_comparison.lean'],
                          ROOT, environment, evidence / 'lean.log'))
    if bend != lean or bend != [1, 1, 1, 0, 42, 1]:
        raise RuntimeError('Bend, Lean and specified tagged_extents observations disagree')

    mutant = evidence / 'mutant'
    shutil.copytree(original, mutant)
    fixture = mutant / 'FormalCD/reification/Candidate.bend'
    source = fixture.read_text()
    before = 'def represented(u: Unit) -> Name.Name:\n  Name.Name{"Reserved",{==}}\n'
    if source.count(before) != 1:
        raise RuntimeError('Missing unique reserved-name mutation site')
    fixture.write_text(source.replace(before, before.replace('Reserved', 'Missing')))
    for path in original.rglob('*.bend'):
        relative = path.relative_to(original)
        if relative.as_posix() != 'FormalCD/reification/Candidate.bend' and digest(mutant / relative) != digest(path):
            raise RuntimeError(f'TaggedExtents mutation changed {relative}')
    verdict(command, fixture.parent / 'Observation.bend', environment, evidence / 'mutant-code.log')
    if observations(command, environment, fixture.parent, evidence / 'mutant-observations.log', 'Observation.bend') != [0, 1, 1, 0, 42, 1]:
        raise RuntimeError('Mutation did not change the actual reserved-name extent')
    failure = run([*command, str(fixture.parent / 'PROOF.bend'), '--verdict'], fixture.parent, environment,
                  evidence / 'mutation-proof.log', success=False)
    if not all(token in failure for token in
               ('SOME PROOFS FAIL', 'expected', 'observed', 'reserved_complete')):
        raise RuntimeError('TaggedExtents mutation failed outside the fixed reserved-name completeness law')
    verdict(command, proof, environment, evidence / 'restored-proof.log')
    (evidence / 'result.json').write_text(json.dumps({
        'sources': {p.relative_to(original).as_posix(): digest(p) for p in original.rglob('*.bend')},
        'tagged_extents_laws_kernel_checked': True,
        'observations_agree': True,
        'reserved_name_mutation_rejected': True,
        'mathematical_correspondence': 'FormalCD.BendTaggedExtents',
        'cross_language_equivalence_proved': False,
    }, indent=2) + '\n')
    print('Bend tagged carriers, exact extents, Lean comparison and reserved-name mutation passed.', flush=True)
