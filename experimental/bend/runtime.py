"""Provision the pinned Linux x86_64 Bend experiment tools outside source."""

import argparse
import hashlib
import json
import os
from pathlib import Path
import platform
import shutil
import subprocess
import tarfile
import tempfile
from urllib.request import urlopen
import zipfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]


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


# [impl->req~bend-local-multiplicity~1]
def prepare(work):
    work = Path(work).resolve()
    if work.is_relative_to(ROOT):
        raise ValueError("Keep Bend tools and evidence outside the repository")
    if (platform.system(), platform.machine()) != ("Linux", "x86_64"):
        raise RuntimeError("The pinned experiment setup supports Linux x86_64")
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
    bun_archive = work / "bun.zip"
    download(f"https://github.com/oven-sh/bun/releases/download/bun-v{pin['bun_version']}/bun-linux-x64.zip",
             bun_archive, pin["bun_linux_x64_sha256"])
    with zipfile.ZipFile(bun_archive) as bundle:
        bun = work / "bun"
        bun.write_bytes(bundle.read("bun-linux-x64/bun"))
        bun.chmod(0o755)
    kernel = work / "bendtt"
    receipt = work / "kernel.json"
    identity = {"source": digest(checkout / "bend2/bendtt.lean"), "lean": pin["kernel_lean"]}
    try:
        cached = json.loads(receipt.read_text()) == dict(identity, binary=digest(kernel))
    except (OSError, ValueError):
        cached = False
    if not cached:
        subprocess.run(["elan", "toolchain", "install", pin["kernel_lean"]], check=True)
        with tempfile.TemporaryDirectory(prefix="kernel-", dir=work) as build:
            build = Path(build)
            shutil.copyfile(checkout / "bend2/bendtt.lean", build / "bendtt.lean")
            for command in (["lean", "-c", "bendtt.c", "bendtt.lean"],
                            ["leanc", "-O3", "-DNDEBUG", "bendtt.c", "-o", "bendtt"]):
                subprocess.run(["elan", "run", pin["kernel_lean"], *command],
                               cwd=build, check=True, timeout=600)
            shutil.copyfile(build / "bendtt", kernel)
            kernel.chmod(0o755)
        receipt.write_text(json.dumps(dict(identity, binary=digest(kernel)), indent=2) + "\n")
    environment = dict(os.environ, BENDTT=str(kernel), BEND_NO_TELEMETRY="1")
    command = [str(bun), "--no-env-file", str(checkout / "bend2/main.ts")]
    return command, environment


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--cache", type=Path, required=True)
    prepare(parser.parse_args().cache)
