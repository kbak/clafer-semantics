"""Shared CPU proof invocation and retained diagnostics for Bend slices."""

import subprocess


def run(command, cwd, environment, log, success=True):
    result = subprocess.run(command, cwd=cwd, env=environment, text=True,
                            capture_output=True, timeout=180)
    log.write_text(result.stdout + result.stderr)
    if (result.returncode == 0) != success:
        raise RuntimeError(f"Unexpected result for {log.name}:\n{result.stdout}{result.stderr}")
    return result.stdout + result.stderr


def verdict(command, source, environment, log):
    output = run([*command, str(source), "--verdict"], source.parent, environment, log)
    if output.strip() != "ALL PROOFS CHECK":
        raise RuntimeError(f"Missing kernel proof verdict in {log.name}")
