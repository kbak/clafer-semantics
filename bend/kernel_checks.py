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
