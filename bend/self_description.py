"""Check the bounded syntactic self-description specialization."""

import json
import re

from runtime import ROOT, digest
from support import run, verdict


LAWS = (
    'construction',
    'well_formed',
    'shape_exact',
    'metadata_exact',
    'declared',
    'indexed_member',
    'exact_bank',
    'candidate_roundtrip',
    'formula_roundtrip',
    'admitted',
    'represents',
    'node_inventory',
    'edge_inventory',
    'inventory_counts',
)


# [itest->req~formalcd-bounded-self-description~1]
def check_self_description(command, environment, out):
    evidence = out / 'self_description'
    evidence.mkdir()
    original = out / 'original'
    directory = original / 'FormalCD/selfdescription'
    proof = directory / 'PROOF.bend'
    declared = set(re.findall(r'^law ([A-Za-z_][A-Za-z_0-9]*):',
                              (directory / 'LAWS.bend').read_text(), re.MULTILINE))
    if declared != set(LAWS):
        raise RuntimeError('SelfDescription law declarations differ from the checked inventory')
    verdict(command, proof, environment, evidence / 'proof.log')
    book = evidence / 'proof.bendtt'
    run([*command, str(proof), '-o', str(book)], directory, environment, evidence / 'elaboration.log')
    exported = book.read_text()
    for name in LAWS:
        if not re.search(r'^LAWS_3a_' + name.replace('_', '__') + r' :', exported, re.MULTILINE):
            raise RuntimeError(f'SelfDescription law absent from kernel input: {name}')
    direct = run([environment['BENDTT'], str(book)], evidence, environment, evidence / 'direct.log')
    if direct.strip() != 'ALL PROOFS CHECK':
        raise RuntimeError('Missing direct self_description kernel verdict')

    # Construction and full-binding mutation regressions are checked by the
    # metamodel_shape and formula_identity runners in the same shared suite.
    (evidence / 'result.json').write_text(json.dumps({
        'sources': {p.relative_to(original).as_posix(): digest(p) for p in original.rglob('*.bend')},
        'specialized_laws_kernel_checked': True,
        'mathematical_correspondence': 'FormalCD.BendSelfDescription',
        'cross_language_equivalence_proved': False,
    }, indent=2) + '\n')
    print('Bend bounded syntactic self-description laws passed.', flush=True)
