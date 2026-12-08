"""Provision the pinned Linux x86_64 Bend tools outside source."""

import argparse
import hashlib
import json
import os
from pathlib import Path
import platform
import re
import shutil
import subprocess
import tarfile
import tempfile
from urllib.request import urlopen
import zipfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def download(url, path, expected):
    if path.is_file() and digest(path) == expected:
        return
    with urlopen(url, timeout=60) as response:
        data = response.read()
    if hashlib.sha256(data).hexdigest() != expected:
        raise RuntimeError(f"Pinned archive checksum mismatch: {url}")
    path.write_bytes(data)


def audit_kernel(output):
    """Reject missing safety guarantees and axioms beyond Lean's standard ones."""
    reports = dict(re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]", output))
    required = {
        'Candidate.accepted_text_no_empty', 'Revised.chk', 'Revised.book_check',
        'Revised.typed_sub', 'Revised.sr', 'Revised.eval_preservation',
        'Revised.progress', 'Revised.canon_data', 'Revised.checked_no_empty',
        'FullDataSafety.typed_eta_factorization',
        'TypedValueDataEquality.data_iff_same_type_join', 'halts', 'confluent',
        'Revised.adequate', 'Revised.canon_eql', 'Revised.rfl_join',
    }
    if required - reports.keys():
        raise RuntimeError(f'Missing kernel safety audit: {sorted(required - reports.keys())}')
    for name, axioms in reports.items():
        unexpected = set(axioms.split(', ')) - {'', 'propext', 'Classical.choice', 'Quot.sound'}
        if unexpected:
            raise RuntimeError(f'Unexpected kernel axioms in {name}: {sorted(unexpected)}')


# [impl->req~lean-validation~1]
def prepare(work):
    work = Path(work).resolve()
    if work.is_relative_to(ROOT):
        raise ValueError("Keep Bend tools and evidence outside the repository")
    if (platform.system(), platform.machine()) != ("Linux", "x86_64"):
        raise RuntimeError("The pinned Bend setup supports Linux x86_64")
    work.mkdir(parents=True, exist_ok=True)
    pin = json.loads((HERE / "toolchain.json").read_text())
    archive = work / "bend.tar.gz"
    download(f"https://codeload.github.com/bendlang/bend/tar.gz/{pin['bend_revision']}",
             archive, pin["bend_sha256"])
    # Extract into a fresh directory on every run: cached source cannot override
    # the pinned checker, Base library or kernel, including through extra files.
    source = work / "source"
    if source.exists():
        shutil.rmtree(source)
    source.mkdir()
    with tarfile.open(archive) as bundle:
        bundle.extractall(source, filter="data")
    checkout = source / ("bend-" + pin["bend_revision"])
    # The stock kernel lacks function eta under constructor fields (#222).
    # Use the complete proved reference, with equality adequacy restored locally.
    reference = work / 'eta-kernel.lean'
    download('https://raw.githubusercontent.com/sebastian-griego/bend/'
             f"{pin['eta_kernel_revision']}/research/kernel-eta/kernel/Consolidated.lean",
             reference, pin['eta_kernel_sha256'])
    kernel_source = source / 'kernel'
    kernel_source.mkdir()
    shutil.copyfile(reference, kernel_source / 'bendtt.lean')
    subprocess.run(['patch', '--batch', '--fuzz=0', '-p1', '-i',
                    str(HERE / 'kernel-adequacy.patch')], cwd=kernel_source, check=True,
                   capture_output=True, text=True)
    bun_archive = work / "bun.zip"
    download(f"https://github.com/oven-sh/bun/releases/download/bun-v{pin['bun_version']}/bun-linux-x64.zip",
             bun_archive, pin["bun_linux_x64_sha256"])
    with zipfile.ZipFile(bun_archive) as bundle:
        bun = work / "bun"
        bun.write_bytes(bundle.read("bun-linux-x64/bun"))
        bun.chmod(0o755)
    kernel = work / "bendtt"
    receipt = work / "kernel.json"
    audit = work / 'kernel-audit.log'
    identity = {"source": digest(kernel_source / 'bendtt.lean'), "lean": pin["kernel_lean"],
                "builder": digest(Path(__file__).resolve())}
    try:
        cached = json.loads(receipt.read_text()) == dict(identity, binary=digest(kernel),
                                                       audit=digest(audit))
    except (OSError, ValueError):
        cached = False
    if not cached:
        subprocess.run(["elan", "toolchain", "install", pin["kernel_lean"]], check=True)
        with tempfile.TemporaryDirectory(prefix="kernel-", dir=work) as build:
            build = Path(build)
            shutil.copyfile(kernel_source / 'bendtt.lean', build / 'bendtt.lean')
            with audit.open('w') as log:
                subprocess.run(['elan', 'run', pin['kernel_lean'], 'lean',
                                '-DwarningAsError=true', '-c', 'bendtt.c', 'bendtt.lean'],
                               cwd=build, stdout=log, stderr=subprocess.STDOUT,
                               check=True, timeout=600)
            audit_kernel(audit.read_text())
            subprocess.run(['elan', 'run', pin['kernel_lean'], 'leanc',
                            '-O3', '-DNDEBUG', 'bendtt.c', '-o', 'bendtt'],
                           cwd=build, check=True, timeout=600)
            shutil.copyfile(build / "bendtt", kernel)
            kernel.chmod(0o755)
        receipt.write_text(json.dumps(dict(identity, binary=digest(kernel), audit=digest(audit)),
                                      indent=2) + "\n")
    audit_kernel(audit.read_text())
    environment = dict(os.environ, BENDTT=str(kernel), BEND_NO_TELEMETRY="1")
    command = [str(bun), "--no-env-file", str(checkout / "bend2/main.ts")]
    return command, environment


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--cache", type=Path, required=True)
    prepare(parser.parse_args().cache)
