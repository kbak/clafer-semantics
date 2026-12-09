"""Check canonical satisfaction reflection and a typed source-collapse mutation."""

import json
import re
import shutil

from runtime import ROOT, digest
from support import run, verdict
from semantic_equality import observations


LAWS = (
    'setstatus_checked',
    'candidateadmission_arrow_valid',
    'candidateadmission_admitted',
    'identitylaw_source_witness',
    'identitylaw_candidate_total',
    'identitylaw_actual_meaning',
    'identitylaw_reflected',
    'total_arrow_transport',
    'total_packet_total',
    'total_packet_equal',
    'total_selected_equal',
    'total_primitive',
    'total_reflect',
    'arguments_introduce',
    'arguments_introduce_exact',
    'arguments_reflect',
    'arguments_empty_arity_rejected',
    'totalfixture_empty_meaning',
    'totalfixture_repeated_meaning',
    'totalfixture_recovered_exact',
    'totalfixture_zero_rejected',
    'keyfixture_collision_rejected',
    'keyfixture_empty_separated',
    'keyfixture_repeated_separated',
    'keyfixture_repeated_not_set',
    'keyfixture_occurrence_count_exact',
    'keyfixture_original_index',
    'keyfixture_empty_arguments',
    'keyfixture_empty_meaning',
    'keyfixture_repeated_meaning',
    'keyfixture_empty_key',
    'keyfixture_repeated_key',
    'keycast_image',
    'keycast_align',
    'keycast_roundtrip',
    'keycast_injective',
    'keyarrow_transport',
    'keyarrow_change_points',
    'keyarrow_aligned',
    'keyadmission_vertex_injective',
    'keyadmission_arrow_source',
    'keyadmission_vertex_transport',
    'keyadmission_arrow_transport',
    'keyadmission_vertex_at',
    'keyadmission_arrow_at',
    'keytransport_forward',
    'keyreflection_compose_equality',
    'keyreflection_primitive',
    'keyreflection_reflect',
    'keypacketadmission_admitted',
    'keysatisfaction_primitive',
    'keysatisfaction_separated',
    'keysatisfaction_introduce',
    'keysatisfaction_from_inputs',
    'observations',
)


# [itest->req~formalcd-metamodel-realization~1]
# [itest->req~formalcd-realization-boundaries~1]
# [itest->req~predicate-unary-maps~1]
def check_canonical_reflection(command, environment, out):
    evidence = out / 'canonical_reflection'
    evidence.mkdir()
    original = out / 'original'
    directory = original / 'FormalCD/canonical_reflection'
    proof = directory / 'PROOF.bend'
    declared = set(re.findall(r'^law ([A-Za-z_][A-Za-z_0-9]*):',
                              (directory / 'LAWS.bend').read_text(), re.MULTILINE))
    if declared != set(LAWS):
        raise RuntimeError('CanonicalReflection law declarations differ from the checked inventory')
    verdict(command, proof, environment, evidence / 'proof.log')
    book = evidence / 'proof.bendtt'
    run([*command, str(proof), '-o', str(book)], directory, environment, evidence / 'elaboration.log')
    exported = book.read_text()
    for name in LAWS:
        if not re.search(r'^LAWS_3a_' + name.replace('_', '__') + r' :', exported, re.MULTILINE):
            raise RuntimeError(f'CanonicalReflection law absent from kernel input: {name}')
    direct = run([environment['BENDTT'], str(book)], evidence, environment, evidence / 'direct.log')
    if direct.strip() != 'ALL PROOFS CHECK':
        raise RuntimeError('Missing direct canonical_reflection kernel verdict')

    bend = observations(command, environment, directory, evidence / 'bend.log', 'Comparison.bend')
    lean = json.loads(run(['lake', 'env', 'lean', '--run', 'tests/bend_canonical_reflection_comparison.lean'],
                          ROOT, environment, evidence / 'lean.log'))
    if bend != lean or bend != [1, 1, 1, 1, 0, 0, 0, 2, 1, 1]:
        raise RuntimeError('Bend, Lean and specified canonical_reflection observations disagree')

    mutant = evidence / 'mutant'
    shutil.copytree(original, mutant)
    fixture = mutant / 'FormalCD/canonical_reflection/Candidate.bend'
    source = fixture.read_text()
    before = 'def source(h: Bool) -> Bool:\n  h\n'
    if source.count(before) != 1:
        raise RuntimeError('Missing unique source-collapse mutation site')
    fixture.write_text(source.replace(before, 'def source(h: Bool) -> Bool:\n  False{}\n'))
    for path in original.rglob('*.bend'):
        relative = path.relative_to(original)
        if relative.as_posix() != 'FormalCD/canonical_reflection/Candidate.bend' and digest(mutant / relative) != digest(path):
            raise RuntimeError(f'CanonicalReflection mutation changed {relative}')
    verdict(command, fixture, environment, evidence / 'mutant-context.log')
    verdict(command, fixture.parent / 'CandidateAdmission.bend', environment, evidence / 'mutant-admission.log')
    verdict(command, fixture.parent / 'Comparison.bend', environment, evidence / 'mutant-code.log')
    if observations(command, environment, fixture.parent, evidence / 'mutant-observations.log', 'Comparison.bend') != [1, 1, 1, 1, 0, 0, 0, 2, 2, 0]:
        raise RuntimeError('Mutation did not change the actual source-fiber counts')
    failure = run([*command, str(fixture.parent / 'PROOF.bend'), '--verdict'], fixture.parent, environment,
                  evidence / 'mutation-proof.log', success=False)
    if not (all(token in failure for token in ('SOME PROOFS FAIL', 'expected', 'observed'))
            and any(name in failure for name in ('source_witness', 'source__witness'))):
        raise RuntimeError('CanonicalReflection mutation failed outside the fixed totality witness law')
    verdict(command, proof, environment, evidence / 'restored-proof.log')
    (evidence / 'result.json').write_text(json.dumps({
        'sources': {p.relative_to(original).as_posix(): digest(p) for p in original.rglob('*.bend')},
        'canonical_reflection_laws_kernel_checked': True,
        'observations_agree': True,
        'source_collapse_mutation_rejected': True,
        'mutant_admission_retained': True,
        'mathematical_correspondence': 'FormalCD.BendCanonicalReflection',
        'cross_language_equivalence_proved': False,
    }, indent=2) + '\n')
    print('Bend canonical satisfaction reflection, Lean comparison and source-collapse mutation passed.', flush=True)
