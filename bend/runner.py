"""Data-driven validation runner for Bend semantic slices."""

from dataclasses import dataclass
import json
from pathlib import Path
import re
import shutil
import stat

from parallel import run_tasks
from runtime import ROOT, digest
from support import check_only, run, verdict, verdict_bundle


_LAW_DECLARATION = re.compile(r'^law ([A-Za-z_][A-Za-z_0-9]*):', re.MULTILINE)
_OBSERVATION_LIST = re.compile(r'\[\d+n(?:, \d+n)*\]')
_IDENTIFIER = re.compile(r'[A-Za-z_][A-Za-z_0-9]*')


@dataclass(frozen=True)
class SliceSpec:
    """Declarative verification contract for a Bend semantic slice."""

    name: str
    label: str
    directory: str
    modules: tuple[str, ...]
    laws: tuple[str, ...]
    expected: list[int]
    mutated: list[int]
    mutation_file: str
    mutation_before: str
    mutation_after: str
    mutation_location: str
    lean_oracle: str
    mutant_files: tuple[str, ...]
    correspondence: str
    comparison_file: str = 'Comparison.bend'
    comparison_in_proof: bool = True


def _is_int_list(values) -> bool:
    return isinstance(values, list) and bool(values) and all(
        isinstance(item, int) and not isinstance(item, bool) for item in values
    )


def _validate_spec(spec: SliceSpec) -> None:
    if not isinstance(spec, SliceSpec):
        raise TypeError(f'Expected SliceSpec, got {type(spec).__name__}')
    if not spec.name or '/' in spec.name or '\\' in spec.name or spec.name in ('.', '..'):
        raise ValueError(f'Invalid slice evidence directory name: {spec.name!r}')
    fn_name = f"check_{spec.name.replace('-', '_')}"
    if not fn_name.isidentifier():
        raise ValueError(f'Slice name does not form a valid identifier: {spec.name!r}')
    if not spec.modules or len(set(spec.modules)) != len(spec.modules):
        raise ValueError(f'{spec.label} module inventory must be nonempty and unique')
    for required in ('LAWS.bend', 'PROOF.bend', spec.comparison_file):
        if required not in spec.modules:
            raise ValueError(f'{spec.label} module inventory missing required file: {required}')
    if not spec.laws or len(set(spec.laws)) != len(spec.laws):
        raise ValueError(f'{spec.label} law inventory must be nonempty and unique')
    if not spec.mutant_files or len(set(spec.mutant_files)) != len(spec.mutant_files):
        raise ValueError(f'{spec.label} mutant bundle inventory must be nonempty and unique')
    if not _is_int_list(spec.expected) or not _is_int_list(spec.mutated):
        raise ValueError(f'{spec.label} expected and mutated observations must be nonempty int lists')
    if spec.expected == spec.mutated:
        raise ValueError(f'{spec.label} mutation must change at least one observation')
    if not spec.mutation_before or spec.mutation_before == spec.mutation_after:
        raise ValueError(f'{spec.label} mutation site must replace nonempty text with distinct text')
    if not _IDENTIFIER.fullmatch(spec.mutation_location):
        raise ValueError(f'{spec.label} invalid mutation law name: {spec.mutation_location!r}')


def observations(command, environment, directory, log, entry='Comparison.bend') -> list[int]:
    """Run a Bend observation entry point and parse its `[0n, 1n, ...]` Nat list strictly."""
    directory = Path(directory)
    output = run([*command, str(directory / entry)], directory, environment, Path(log)).strip()
    if not _OBSERVATION_LIST.fullmatch(output):
        raise RuntimeError(f'Unexpected Bend observation representation in {Path(log).name}: {output!r}')
    return json.loads(re.sub(r'(\d+)n', r'\1', output))


def source_snapshot(directory) -> dict[str, tuple[str, int]]:
    """Pin every copied source file and mode, including immutable proof files."""
    root = Path(directory)
    return {
        path.relative_to(root).as_posix(): (digest(path), stat.S_IMODE(path.stat().st_mode))
        for path in root.rglob('*')
        if path.is_file()
    }


def assert_single_mutation(before, after, mutation_file, label) -> None:
    """Reject any mutation that adds, removes, re-modes, or alters files outside its exact site."""
    if set(before) != set(after):
        raise RuntimeError(f'{label} mutation changed the source file inventory')
    changed = {name for name in before if before[name] != after[name]}
    if changed != {mutation_file} or before[mutation_file][1] != after[mutation_file][1]:
        raise RuntimeError(
            f'{label} mutation changed files outside its exact site: {sorted(changed)}'
        )


# [impl->req~lean-validation~1]
def run_slice(spec: SliceSpec, command, environment, out) -> None:
    """Execute full kernel proof, Lean oracle comparison, and mutation gates for one slice."""
    _validate_spec(spec)
    out = Path(out)
    evidence = out / spec.name
    evidence.mkdir()
    original = out / 'original'
    directory = original / spec.directory
    proof = directory / 'PROOF.bend'

    present = {path.name for path in directory.glob('*.bend')}
    if present != set(spec.modules):
        raise RuntimeError(
            f'{spec.label} module inventory differs: expected {sorted(spec.modules)}, '
            f'got {sorted(present)}'
        )
    declared = _LAW_DECLARATION.findall((directory / 'LAWS.bend').read_text())
    if len(declared) != len(spec.laws) or set(declared) != set(spec.laws):
        raise RuntimeError(
            f'{spec.label} laws differ from the checked inventory: '
            f'declared={declared}, expected={list(spec.laws)}'
        )

    baseline = source_snapshot(original)
    mutant = evidence / 'mutant'
    shutil.copytree(original, mutant)
    mutant_dir = mutant / spec.directory
    target = mutant / spec.mutation_file
    if not target.is_file():
        raise RuntimeError(f'{spec.label} missing mutation target: {spec.mutation_file}')
    source = target.read_text()
    if source.count(spec.mutation_before) != 1:
        raise RuntimeError(f'Missing unique {spec.label} mutation site in {spec.mutation_file}')
    target.write_text(source.replace(spec.mutation_before, spec.mutation_after, 1))
    assert_single_mutation(baseline, source_snapshot(mutant), spec.mutation_file, spec.label)

    mutant_sources = [mutant_dir / name for name in spec.mutant_files]
    missing_mutants = [str(p.relative_to(mutant)) for p in mutant_sources if not p.is_file()]
    if missing_mutants:
        raise RuntimeError(f'{spec.label} missing mutant bundle files: {missing_mutants}')

    comparison_stem = Path(spec.comparison_file).stem.replace('_', '__')

    def check_direct():
        book = evidence / 'proof.bendtt'
        run([*command, str(proof), '-o', str(book)], directory, environment, evidence / 'elaboration.log')
        exported = book.read_text()
        for law in spec.laws:
            pattern = r'^LAWS_3a_' + re.escape(law.replace('_', '__')) + r' :'
            if not re.search(pattern, exported, re.MULTILINE):
                raise RuntimeError(f'{spec.label} law absent from kernel input: {law}')
        if spec.comparison_in_proof:
            main_pattern = r'^' + re.escape(comparison_stem) + r'_3a_main :'
            if not re.search(main_pattern, exported, re.MULTILINE):
                raise RuntimeError(f'{spec.label} {spec.comparison_file} main absent from kernel input')
        direct = run([environment['BENDTT'], str(book)], evidence, environment, evidence / 'direct.log')
        if direct.strip() != 'ALL PROOFS CHECK':
            raise RuntimeError(f'Missing direct {spec.label} kernel verdict')

    comparison_source = directory / spec.comparison_file
    if spec.comparison_in_proof:
        comparison_task = lambda: check_only(
            command, comparison_source, environment, evidence / 'comparison-proof.log'
        )
    else:
        comparison_task = lambda: verdict(
            command, comparison_source, environment, evidence / 'comparison-proof.log'
        )

    results = run_tasks([
        lambda: verdict(command, proof, environment, evidence / 'proof.log'),
        comparison_task,
        check_direct,
        lambda: observations(command, environment, directory, evidence / 'bend.log', spec.comparison_file),
        lambda: json.loads(run(['lake', 'env', 'lean', '--run', spec.lean_oracle],
                               ROOT, environment, evidence / 'lean.log')),
        lambda: observations(command, environment, mutant_dir,
                             evidence / 'mutant-observations.log', spec.comparison_file),
        lambda: run([*command, str(mutant_dir / 'PROOF.bend'), '--verdict'],
                    mutant_dir, environment, evidence / 'mutation-proof.log', success=False),
        lambda: verdict_bundle(
            command, mutant_sources, environment, evidence, evidence / 'mutant-bundle.log'
        ),
    ])
    bend, lean, observed, failure = results[3], results[4], results[5], results[6]
    if not _is_int_list(lean) or bend != lean or bend != spec.expected:
        raise RuntimeError(
            f'{spec.label} Bend, Lean and specified observations disagree: '
            f'bend={bend}, lean={lean}, expected={spec.expected}'
        )
    if observed != spec.mutated or observed == bend:
        raise RuntimeError(
            f'{spec.label} mutation observations did not match expected defect: '
            f'observed={observed}, expected_mutated={spec.mutated}'
        )
    location_pattern = r'Location: Laws\.' + re.escape(spec.mutation_location) + r'\b'
    if (not all(token in failure for token in ('SOME PROOFS FAIL', 'expected', 'observed'))
            or not re.search(location_pattern, failure)):
        raise RuntimeError(
            f'{spec.label} mutation failed outside Laws.{spec.mutation_location}:\n{failure}'
        )

    assert_single_mutation(baseline, source_snapshot(mutant), spec.mutation_file, spec.label)
    if source_snapshot(original) != baseline:
        raise RuntimeError(f'{spec.label} mutation altered the original source tree')
    verdict(command, proof, environment, evidence / 'restored-proof.log')
    (evidence / 'result.json').write_text(json.dumps({
        'slice': spec.name,
        'label': spec.label,
        'directory': spec.directory,
        'sources': {p.relative_to(original).as_posix(): digest(p)
                    for p in sorted(original.rglob('*.bend'))},
        'laws': list(spec.laws),
        'laws_kernel_checked': True,
        'observations_agree': True,
        'original_observations': bend,
        'mutant_observations': observed,
        'mutation_file': spec.mutation_file,
        'mutation_location': f'Laws.{spec.mutation_location}',
        'mutation_rejected': True,
        'whole_source_mutation_guard': True,
        'mathematical_correspondence': spec.correspondence,
        'cross_language_equivalence_proved': False,
    }, indent=2) + '\n')
    print(f'Bend {spec.label}, Lean comparison and mutation passed.', flush=True)


def make_slice(spec: SliceSpec, *, module: str | None = None):
    """Build a top-level-compatible slice runner function for a SliceSpec."""
    _validate_spec(spec)
    fn_name = f"check_{spec.name.replace('-', '_')}"

    def _slice(command, environment, out):
        run_slice(spec, command, environment, out)

    _slice.__name__ = fn_name
    _slice.__qualname__ = fn_name
    _slice.__doc__ = f'Check Bend slice {spec.label} ({spec.directory}).'
    if module is not None:
        _slice.__module__ = module
    return _slice
