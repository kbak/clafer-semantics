"""Check the concrete predicate interpretation and semantic dispatch mutation."""

import json
import re
import shutil

from runtime import ROOT, digest
from support import run, verdict
from semantic_equality import observations


LAWS = (
    'dispatch_disjoint',
    'dispatch_inverse',
    'dispatch_commutation',
    'dispatch_key',
    'dispatch_cover',
    'dispatch_set_valued',
    'dispatch_total',
    'dispatch_single_valued',
    'dispatch_inclusion',
    'dispatch_target_multiplicity',
    'dispatch_source_multiplicity',
    'selected_repeated_rejected',
    'binding_disjoint',
    'binding_inverse',
    'binding_commutation',
    'binding_key',
    'binding_cover',
    'binding_set_valued',
    'binding_total',
    'binding_single_valued',
    'binding_inclusion',
    'binding_target_multiplicity',
    'binding_source_multiplicity',
    'witness_introduce',
    'witness_transport',
    'witness_respects',
    'witness_eliminate',
    'witness_interpretation',
    'concrete_introduce',
    'concrete_respects',
    'concrete_interpretation',
    'identity_valid',
    'repeated_admission',
    'repeated_cover',
    'repeated_rejected',
    'repeated_meaning',
    'collapse_valid',
    'collapse_not_identity',
    'source_object',
    'target_object',
    'source_declaration',
    'collapse_hom',
    'target_model',
    'restricted_model',
    'target_admitted',
    'restricted_admitted',
    'restricted_satisfies',
    'parallel_valid',
    'parallel_not_set',
    'zero_admission',
    'zero_disjoint',
    'zero_cover_rejected',
    'zero_empty_cover',
    'empty_meaning',
    'moving_valid',
    'moving_rejected',
    'translate_forward',
    'translate_backward',
    'reduct_identity',
    'reduct_composition',
    'admitted_model_actions',
    'chosen_index',
    'chosen_value',
    'restricted_center',
    'restricted_value',
    'collapsed_index',
    'zero_center',
    'zero_value',
    'observations',
)


# [itest->req~predicate-interpretation~1]
# [itest->req~predicate-examples~1]
# [itest->req~setmap-semantic-graph~1]
# [itest->req~dpgraph-interpretation~1]
# [itest->req~dpgraph-model-reduct~1]
def check_predicate_interpretation(command, environment, out):
    evidence = out / 'predicate-interpretation'
    evidence.mkdir()
    original = out / 'original/DPGraph'
    directory = original / 'interpretation'
    proof = directory / 'PROOF.bend'
    declared = set(re.findall(r'^law ([A-Za-z_][A-Za-z_0-9]*):',
                              (directory / 'LAWS.bend').read_text(), re.MULTILINE))
    if declared != set(LAWS):
        raise RuntimeError('Concrete interpretation law declarations differ from the checked inventory')
    verdict(command, proof, environment, evidence / 'proof.log')
    book = evidence / 'proof.bendtt'
    run([*command, str(proof), '-o', str(book)], directory, environment, evidence / 'elaboration.log')
    exported = book.read_text()
    for name in LAWS:
        if not re.search(r'^LAWS_3a_' + name.replace('_', '__') + r' :', exported, re.MULTILINE):
            raise RuntimeError(f'Concrete interpretation law absent from kernel input: {name}')
    direct = run([environment['BENDTT'], str(book)], evidence, environment, evidence / 'direct.log')
    if direct.strip() != 'ALL PROOFS CHECK':
        raise RuntimeError('Missing direct concrete interpretation kernel verdict')

    bend = observations(command, environment, directory, evidence / 'bend.log')
    lean = json.loads(run(['lake', 'env', 'lean', '--run', 'tests/bend_predicate_interpretation_comparison.lean'],
                          ROOT, environment, evidence / 'lean.log'))
    if bend != lean or bend != [0, 5, 0, 0, 1, 5]:
        raise RuntimeError('Bend, Lean and specified concrete interpretation observations disagree')

    mutant = evidence / 'mutant/DPGraph'
    shutil.copytree(original, mutant)
    dispatch = mutant / 'interpretation/Dispatch.bend'
    source = dispatch.read_text()
    before = 'case Vocabulary.Disjoint{n}:\n      disjoint(U,n,packet)'
    if source.count(before) != 1:
        raise RuntimeError('Missing unique concrete disjointness dispatch')
    dispatch.write_text(source.replace(before, 'case Vocabulary.Disjoint{n}:\n      cover(U,n,packet)'))
    for path in original.rglob('*.bend'):
        relative = path.relative_to(original)
        if relative.as_posix() != 'interpretation/Dispatch.bend' and digest(mutant / relative) != digest(path):
            raise RuntimeError(f'Predicate-selection mutation changed {relative}')
    verdict(command, dispatch, environment, evidence / 'mutant-code.log')
    verdict(command, dispatch.parent / 'Fixture.bend', environment, evidence / 'mutant-fixture.log')
    # Meaning is Type-valued: runtime observations alone cannot detect this error.
    if observations(command, environment, dispatch.parent, evidence / 'mutant-observations.log') != bend:
        raise RuntimeError('Predicate-selection mutation unexpectedly changed runtime observations')
    failure = run([*command, str(dispatch.parent / 'PROOF.bend'), '--verdict'], dispatch.parent, environment,
                  evidence / 'mutation-proof.log', success=False)
    if not all(token in failure for token in
               ('SOME PROOFS FAIL', 'expected', 'observed', 'Location: Laws.dispatch_disjoint')):
        raise RuntimeError('Predicate-selection mutation failed outside the fixed disjointness law')

    # The same concrete overlapping family becomes admitted only by the mutant.
    probe = '\n'.join((
        'import Base',
        'import ./Fixture.bend as Fixture',
        'import ./Concrete.bend as Concrete',
        'import ../signature/Vocabulary.bend as Vocabulary',
        '',
        'def admitted_overlap() -> Concrete.Meaning(Unit,Vocabulary.Disjoint{2n},Fixture.repeated_code(Unit)):',
        '  Concrete.introduce(Unit,Vocabulary.Disjoint{2n},Fixture.repeated(Unit),Fixture.repeated_admission(Unit),Fixture.repeated_cover(Unit))',
        '',
    ))
    mutated_probe = dispatch.parent / 'SelectionMutation.bend'
    mutated_probe.write_text(probe)
    verdict(command, mutated_probe, environment, evidence / 'mutant-overlap-admitted.log')
    probe_original = evidence / 'probe-original/DPGraph'
    shutil.copytree(original, probe_original)
    original_probe = probe_original / 'interpretation/SelectionMutation.bend'
    original_probe.write_text(probe)
    rejection = run([*command, str(original_probe), '--verdict'], original_probe.parent, environment,
                    evidence / 'original-overlap-rejected.log', success=False)
    if not all(token in rejection for token in
               ('SOME PROOFS FAIL', 'expected', 'observed', 'Location: admitted_overlap')):
        raise RuntimeError('Original interpretation did not reject the invalid overlap certificate')
    verdict(command, proof, environment, evidence / 'restored-proof.log')
    (evidence / 'result.json').write_text(json.dumps({
        'sources': {p.relative_to(original).as_posix(): digest(p) for p in original.rglob('*.bend')},
        'concrete_interpretation_laws_kernel_checked': True,
        'observations_agree': True,
        'predicate_selection_mutation_rejected': True,
        'invalid_overlap_admitted_only_by_mutant': True,
        'mathematical_correspondence': 'DPGraph.BendPredicateInterpretation',
        'cross_language_equivalence_proved': False,
    }, indent=2) + '\n')
    print('Bend concrete interpretation, Lean comparison and predicate-selection mutation passed.', flush=True)
