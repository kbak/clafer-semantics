"""Check canonical builtin declarations and a typed target-renaming mutation."""

import json
import re
import shutil

from runtime import ROOT, digest
from support import run, verdict
from semantic_equality import observations


LAWS = (
    'fixturebase_arrow_valid',
    'fixturebase_vertex_valid',
    'fixturebase_admitted',
    'fixturebase_candidate_total',
    'fixturebase_candidate_single',
    'fixturebase_candidate_set',
    'identitylaw_candidate_literal',
    'identitylaw_vertex_exact',
    'identitylaw_target_exact',
    'identitylaw_candidate_inclusion',
    'fixture_singleton_exact',
    'fixture_domain_exact',
    'fixture_pred_total',
    'fixture_partitions',
    'packet_vertex_exact',
    'packet_edge_exact',
    'packet_map_valid',
    'packet_admitted',
    'packet_binding_vertex',
    'packet_binding_exact',
    'packet_vertices',
    'unary_function_total',
    'unary_function_single',
    'unary_function_set',
    'unary_total',
    'unary_single',
    'unary_set',
    'unary_total_meaning',
    'unary_single_meaning',
    'unary_set_meaning',
    'unary_total_from_inputs',
    'unary_single_from_inputs',
    'unary_set_from_inputs',
    'inclusions_literal_at',
    'inclusions_function',
    'inclusions_inclusion',
    'inclusions_meaning',
    'inclusions_inclusion_from_inputs',
    'subclass_refine_same',
    'subclass_preimages',
    'subclass_apart',
    'subclass_singles_live',
    'subclass_domains_live',
    'partitions_classifiers_preimages',
    'partitions_classifiers_cover',
    'partitions_classifiers_apart',
    'partitions_classifiers_disjoint',
    'partitions_classifiers_admitted',
    'partitions_predefined_cover',
    'partitions_predefined_disjoint',
    'partitions_predefined_admitted',
    'partitions_classifiers_vertex_exact',
    'partitions_classifiers_edge_exact',
    'partitions_classifiers_binding',
    'partitions_classifiers_cover_meaning',
    'partitions_classifiers_disjoint_meaning',
    'partitions_predefined_vertex_exact',
    'partitions_predefined_edge_exact',
    'partitions_predefined_binding',
    'partitions_predefined_cover_meaning',
    'partitions_predefined_disjoint_meaning',
    'pairin_cover',
    'pairin_disjoint',
    'pairin_admitted',
    'pairin_admitted_codes',
    'extended_inclusion',
    'extended_total',
    'extended_single',
    'extended_set',
    'extended_classifiers_cover',
    'extended_classifiers_disjoint',
    'extended_predefined_cover',
    'extended_predefined_disjoint',
    'observations',
)


# [itest->req~formalcd-metamodel-realization~1]
# [itest->req~formalcd-realization-boundaries~1]
# [itest->req~predicate-unary-maps~1]
def check_canonical_builtins(command, environment, out):
    evidence = out / 'canonical_builtins'
    evidence.mkdir()
    original = out / 'original'
    directory = original / 'FormalCD/canonical_builtins'
    proof = directory / 'PROOF.bend'
    declared = set(re.findall(r'^law ([A-Za-z_][A-Za-z_0-9]*):',
                              (directory / 'LAWS.bend').read_text(), re.MULTILINE))
    if declared != set(LAWS):
        raise RuntimeError('CanonicalBuiltins law declarations differ from the checked inventory')
    verdict(command, proof, environment, evidence / 'proof.log')
    book = evidence / 'proof.bendtt'
    run([*command, str(proof), '-o', str(book)], directory, environment, evidence / 'elaboration.log')
    exported = book.read_text()
    for name in LAWS:
        if not re.search(r'^LAWS_3a_' + name.replace('_', '__') + r' :', exported, re.MULTILINE):
            raise RuntimeError(f'CanonicalBuiltins law absent from kernel input: {name}')
    direct = run([environment['BENDTT'], str(book)], evidence, environment, evidence / 'direct.log')
    if direct.strip() != 'ALL PROOFS CHECK':
        raise RuntimeError('Missing direct canonical_builtins kernel verdict')

    bend = observations(command, environment, directory, evidence / 'bend.log', 'Comparison.bend')
    lean = json.loads(run(['lake', 'env', 'lean', '--run', 'tests/bend_canonical_builtins_comparison.lean'],
                          ROOT, environment, evidence / 'lean.log'))
    if bend != lean or bend != [0, 1, 0, 1, 1, 0, 1, 1, 1, 1]:
        raise RuntimeError('Bend, Lean and specified canonical_builtins observations disagree')

    mutant = evidence / 'mutant'
    shutil.copytree(original, mutant)
    fixture = mutant / 'FormalCD/canonical_builtins/Candidate.bend'
    source = fixture.read_text()
    before = 'def value(v: Bool) -> Bool:\n  v\n'
    if source.count(before) != 1:
        raise RuntimeError('Missing unique target-renaming mutation site')
    fixture.write_text(source.replace(before, 'def value(v: Bool) -> Bool:\n  Bool.not(v)\n'))
    for path in original.rglob('*.bend'):
        relative = path.relative_to(original)
        if relative.as_posix() != 'FormalCD/canonical_builtins/Candidate.bend' and digest(mutant / relative) != digest(path):
            raise RuntimeError(f'CanonicalBuiltins mutation changed {relative}')
    verdict(command, fixture, environment, evidence / 'mutant-context.log')
    verdict(command, fixture.parent / 'FixtureBase.bend', environment, evidence / 'mutant-admission.log')
    verdict(command, fixture.parent / 'Comparison.bend', environment, evidence / 'mutant-code.log')
    if observations(command, environment, fixture.parent, evidence / 'mutant-observations.log', 'Comparison.bend') != [0, 1, 1, 0, 1, 0, 1, 1, 1, 1]:
        raise RuntimeError('Mutation did not change the actual inclusion target values')
    failure = run([*command, str(fixture.parent / 'PROOF.bend'), '--verdict'], fixture.parent, environment,
                  evidence / 'mutation-proof.log', success=False)
    if not (all(token in failure for token in ('SOME PROOFS FAIL', 'expected', 'observed'))
            and any(name in failure for name in ('candidate_literal', 'candidate__literal'))):
        raise RuntimeError('CanonicalBuiltins mutation failed outside the fixed literal ambient identity law')
    verdict(command, proof, environment, evidence / 'restored-proof.log')
    (evidence / 'result.json').write_text(json.dumps({
        'sources': {p.relative_to(original).as_posix(): digest(p) for p in original.rglob('*.bend')},
        'canonical_builtins_laws_kernel_checked': True,
        'observations_agree': True,
        'literal_identity_mutation_rejected': True,
        'mutant_admission_and_function_properties_retained': True,
        'mathematical_correspondence': 'FormalCD.BendCanonicalBuiltins',
        'cross_language_equivalence_proved': False,
    }, indent=2) + '\n')
    print('Bend canonical builtin declarations, Lean comparison and target-renaming mutation passed.', flush=True)
