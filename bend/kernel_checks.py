"""Exercise constructor eta and reject false equations directly in BendTT."""

from pathlib import Path
import re
import shutil

from runtime import audit_kernel
from support import run, verdict


# [itest->req~lean-validation~1]
def check_kernel(command, environment, out, cache):
    evidence = out / 'kernel'
    evidence.mkdir()
    for name in ('kernel-audit.log', 'kernel.json'):
        shutil.copyfile(Path(cache) / name, evidence / name)
    audit = (evidence / 'kernel-audit.log').read_text()
    audit_kernel(audit)
    bad_audits = {
        'missing adequacy': re.sub(r"'Revised\.adequate'[^\n]*\n", '', audit),
        'proof hole': audit + "'broken' depends on axioms: [sorryAx]\n",
        'additional axiom': audit + "'assumed' depends on axioms: [customEta]\n",
    }
    for name, bad in bad_audits.items():
        try:
            audit_kernel(bad)
        except RuntimeError as error:
            (evidence / (name.replace(' ', '-') + '.log')).write_text(str(error) + '\n')
        else:
            raise RuntimeError(f'Kernel safety audit accepted {name}')
    source = out / 'original/kernel/eta.bend'
    verdict(command, source, environment, evidence / 'eta.log')
    book = evidence / 'eta.bendtt'
    run([*command, str(source), '-o', str(book)], source.parent, environment,
        evidence / 'elaboration.log')
    accepted = run([environment['BENDTT'], str(book)], evidence, environment,
                   evidence / 'direct-eta.log')
    if accepted.strip() != 'ALL PROOFS CHECK':
        raise RuntimeError('Missing direct kernel eta verdict')

    # These well-formed books bypass the front end: failures must come from
    # equality checking, not source rejection or a parser/tool failure.
    cases = {
        'functions': (
            '∀f : ∀x : <A,B> -> <A,B> -> ∀g : ∀x : <A,B> -> <A,B> -> '
            '{(f, ()) == (g, ()) : Σh : ∀x : <A,B> -> <A,B> -> <()>}',
            'λf => λg => {==}'),
        'labels': ('{.A == .B : <A,B>}', '{==}'),
        'quantities': ('{∀-x : <A,B> -> <A,B> == ∀x : <A,B> -> <A,B> : *(.Q1)}', '{==}'),
    }
    for name, (statement, proof) in cases.items():
        book = evidence / f'{name}.bendtt'
        book.write_text(f'claim : {statement} = {proof}\n')
        failure = run([environment['BENDTT'], str(book)], evidence, environment,
                      evidence / f'{name}.log', success=False)
        if not all(token in failure for token in
                   ('SOME PROOFS FAIL', 'In claim:', 'expected:', 'observed:')):
            raise RuntimeError(f'Kernel control failed outside equality checking: {name}')
    print('BendTT constructor eta and direct false-equation controls passed.', flush=True)
    check_extensionality(command, environment, out)


def boundary_observations(command, environment, directory, log):
    source = directory / 'observations.bend'
    source.write_text('import Base\nimport ./model.bend as Model\n\n'
                      'def main() -> List<&2,Bool>:\n'
                      '  [Model.left(Model.Ordinary{}), Model.right(Model.Ordinary{})]\n')
    return run([*command, str(source)], directory, environment, log).strip()


# [itest->req~lean-validation~1]
def check_extensionality(command, environment, out):
    """Retain a proved obstruction, without counting it as a morphism port."""
    evidence = out / 'kernel/extensionality'
    evidence.mkdir()
    original = out / 'original/kernel/extensionality'
    proof = original / 'PROOF.bend'
    verdict(command, proof, environment, evidence / 'proof.log')
    book = evidence / 'proof.bendtt'
    run([*command, str(proof), '-o', str(book)], original, environment,
        evidence / 'elaboration.log')
    for law in ('inhabited', 'pointwise', 'not_equal', 'refutes_funext', 'erased_false_certificate'):
        if not re.search(r'^LAWS_3a_' + law.replace('_', '__') + r' :', book.read_text(), re.MULTILINE):
            raise RuntimeError(f'Missing extensionality boundary law: {law}')
    direct = run([environment['BENDTT'], str(book)], evidence, environment,
                 evidence / 'direct.log')
    if direct.strip() != 'ALL PROOFS CHECK':
        raise RuntimeError('Missing direct extensionality boundary verdict')
    if boundary_observations(command, environment, original, evidence / 'observations.log') != '[True{}, True{}]':
        raise RuntimeError('The inhabited-domain observation differs')

    # An erased field is not a live certificate; the source gate must reject
    # attempting to use that field as a proof of Empty.
    escape = original / 'escape.bend'
    escape.write_text('import Base\nimport ./model.bend as Model\n\n'
                      'def escape(c: Model.ErasedCertificate<Empty>) -> Empty:\n'
                      '  match c:\n    case Model.ErasedCertificate{value,proof}:\n'
                      '      proof\n')
    failure = run([*command, str(escape), '--verdict'], original, environment,
                  evidence / 'escape.log', success=False)
    if not all(token in failure for token in
               ('SOME PROOFS FAIL', 'expected : -proof', 'observed : proof', 'Location: escape')):
        raise RuntimeError('Erased-evidence control failed outside live use checking')
    escape.unlink()

    mutant = evidence / 'mutant'
    shutil.copytree(original, mutant)
    implementation = mutant / 'model.bend'
    source = implementation.read_text()
    before = 'def left(x: Domain) -> Bool:\n  True{}'
    if source.count(before) != 1:
        raise RuntimeError('Missing unique function mutation site')
    implementation.write_text(source.replace(before, 'def left(x: Domain) -> Bool:\n  False{}'))
    for name in ('LAWS.bend', 'PROOF.bend'):
        if (mutant / name).read_bytes() != (original / name).read_bytes():
            raise RuntimeError('Extensionality mutation changed the laws or proofs')
    verdict(command, implementation, environment, evidence / 'mutant-code.log')
    if boundary_observations(command, environment, mutant, evidence / 'mutant-observations.log') != '[False{}, True{}]':
        raise RuntimeError('Mutation did not change the inhabited-domain observation')
    failure = run([*command, str(mutant / 'PROOF.bend'), '--verdict'], mutant, environment,
                  evidence / 'mutation-proof.log', success=False)
    if not all(token in failure for token in
               ('SOME PROOFS FAIL', 'expected', 'observed', 'Location: Laws.pointwise')):
        raise RuntimeError('Mutation failed outside the pointwise obligation')
    verdict(command, proof, environment, evidence / 'restored-proof.log')
    print('Bend extensionality obstruction, erasure control and mutation passed.', flush=True)
