#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."

if [[ $# != 0 && !( $# == 1 && "$1" == --preflight ) ]]; then
  echo 'Usage: bash scripts/check.sh [--preflight]' >&2
  exit 2
fi

run_step() {
  local label=$1 started=$SECONDS status=0
  shift
  printf '\n[check] %s: starting\n' "$label"
  "$@" || status=$?
  printf '[check] %s: exit %s, %ss\n' "$label" "$status" "$((SECONDS - started))"
  return "$status"
}

# [impl->req~lean-validation~1]
# [itest->req~lean-validation~1]
export PYTHONDONTWRITEBYTECODE=1
validation_mode=full
if [[ -n "${CLAFER_VALIDATION_PLAN:-}" ]]; then
  validation_mode=$(python3 scripts/validation.py select --plan "$CLAFER_VALIDATION_PLAN")
fi
printf '[check] Validation mode: %s\n' "$validation_mode"
validation_dir=.lake/validation
# Catch source/inventory mistakes before installing Lean or preparing dependencies.
run_step 'Module inventory' python3 scripts/project_modules.py --output-dir "$validation_dir"
run_step 'Module regressions' python3 -m unittest discover -s tests -p test_project_modules.py -v

if [[ "${1:-}" == --preflight ]]; then
  exit 0
fi

run_step 'Documentation links' python3 scripts/check_docs.py
if [[ "$validation_mode" == docs ]]; then
  run_step 'Documentation regressions' python3 -m unittest discover -s tests -p test_check_docs.py -v
  run_step 'Validation selection regressions' python3 -m unittest discover -s tests -p test_validation.py -v
  printf '[check] Documentation validation complete; no new Lean validation claimed.\n'
  exit 0
fi

# Caching is opt-in and keyed by Lake's source/options/import traces. Restore
# every artifact locally so the audit and leanchecker inspect this build.
export LAKE_ARTIFACT_CACHE="${LAKE_ARTIFACT_CACHE:-false}"
export LAKE_RESTORE_ARTIFACTS=true

# IntentMade supplies this trusted profile to provision the pinned Lean toolchain.
if [[ -n "${FACTORY_TESTS:-}" && -f "$FACTORY_TESTS/lean-env.sh" ]]; then
  printf '\n[check] Lean toolchain: starting\n'
  started=$SECONDS
  source "$FACTORY_TESTS/lean-env.sh"
  printf '[check] Lean toolchain: exit 0, %ss\n' "$((SECONDS - started))"
fi

# Dependency provisioning is optional; the build and kernel checks always run.
mapfile -t mathlib_imports < "$validation_dir/mathlib-imports.txt"
# An empty argument list would download all of Mathlib, not an empty set.
if (( ${#mathlib_imports[@]} )); then
  if ! run_step 'Mathlib cache' lake exe cache get "${mathlib_imports[@]}"; then
    echo 'Mathlib cache unavailable; building the pinned dependencies from source.' >&2
  fi
fi
# Use the discovered inventory at every stage, including modules not reachable
# from an entrypoint (notably examples and future internal helpers).
mapfile -t modules < "$validation_dir/modules.txt"
run_step 'Library and module build' lake build DPGraph FormalCD Clafer "${modules[@]/#/+}"
default_threads=$(nproc 2>/dev/null || getconf _NPROCESSORS_ONLN 2>/dev/null || echo 4)
default_lean_threads=4
if [[ -r /proc/meminfo ]]; then
  mem_kb=$(awk '/^MemTotal:/ {print $2}' /proc/meminfo)
  if [[ "$mem_kb" =~ ^[0-9]+$ ]]; then
    # Each leanchecker worker loads a full Mathlib environment (~2-3 GiB); scale
    # default replay threads by physical RAM (~3.5 GiB/worker, min 4, max CPU count).
    ram_threads=$((mem_kb / 3670016))
    if (( ram_threads < 4 )); then ram_threads=4; fi
    if (( ram_threads > default_threads )); then ram_threads=$default_threads; fi
    default_lean_threads=$ram_threads
  fi
fi
lean_threads="${LEAN_NUM_THREADS:-$default_lean_threads}"
lean_test_jobs="${CLAFER_LEAN_TEST_JOBS:-$default_threads}"
if ! [[ "$lean_test_jobs" =~ ^[1-9][0-9]*$ ]]; then
  echo "CLAFER_LEAN_TEST_JOBS must be a positive integer: $lean_test_jobs" >&2
  exit 2
fi

# Run the audit and regression gates before the more expensive kernel replay.
# An invalid candidate should fail before rechecking all compiled project proofs.
run_step 'Axiom audit' lake env lean -DwarningAsError=true "$validation_dir/axiom_audit.lean"
mapfile -t lean_tests < "$validation_dir/tests.txt"
if (( ${#lean_tests[@]} )); then
  lean_test_logs=$(mktemp -d)
  cleanup_lean_test_logs() { rm -rf "$lean_test_logs"; }
  trap cleanup_lean_test_logs EXIT
  lean_test_pids=()
  active_lean_tests=0
  for idx in "${!lean_tests[@]}"; do
    source="${lean_tests[$idx]}"
    (
      test_started=$SECONDS
      test_status=0
      printf '\n[check] Lean test %s: starting\n' "$source"
      lake env lean -DwarningAsError=true "$source" || test_status=$?
      printf '[check] Lean test %s: exit %s, %ss\n' "$source" "$test_status" "$((SECONDS - test_started))"
      printf '%s\n' "$test_status" >"$lean_test_logs/$idx.status"
      exit "$test_status"
    ) >"$lean_test_logs/$idx.log" 2>&1 &
    lean_test_pids[$idx]=$!
    active_lean_tests=$((active_lean_tests + 1))
    if (( active_lean_tests >= lean_test_jobs )); then
      wait -n || true
      active_lean_tests=$((active_lean_tests - 1))
    fi
  done
  first_lean_test_failure=0
  for idx in "${!lean_tests[@]}"; do
    wait "${lean_test_pids[$idx]}" 2>/dev/null || true
    cat "$lean_test_logs/$idx.log"
    job_status=1
    if [[ -f "$lean_test_logs/$idx.status" ]]; then
      job_status=$(<"$lean_test_logs/$idx.status")
    fi
    if (( first_lean_test_failure == 0 && job_status != 0 )); then
      first_lean_test_failure=$job_status
    fi
  done
  cleanup_lean_test_logs
  trap - EXIT
  if (( first_lean_test_failure != 0 )); then
    exit "$first_lean_test_failure"
  fi
fi

# [itest->req~lean-validation~1]
run_step 'Bend proofs, Lean comparison and mutation' python3 bend/check.py

default_test_jobs=$default_lean_threads
if (( default_test_jobs > default_threads )); then default_test_jobs=$default_threads; fi
test_jobs="${CLAFER_TEST_JOBS:-$default_test_jobs}"
if ! [[ "$test_jobs" =~ ^[1-9][0-9]*$ ]]; then
  echo "CLAFER_TEST_JOBS must be a positive integer: $test_jobs" >&2
  exit 2
fi
python_tests=(python3 -m unittest discover -s tests -v)
if [[ "$test_jobs" != 1 ]]; then
  python_tests=(python3 scripts/run_tests.py --jobs "$test_jobs")
fi
run_step 'Python tests (including Lean audit fixtures)' \
  python3 scripts/verification/runtime.py lake env "${python_tests[@]}"

# leanchecker recursively enumerates each public root, including unimported
# helpers/examples. Avoid rescanning every dependency directory for each leaf.
run_step 'Kernel checks (all discovered modules)' \
  lake env lean -j "$lean_threads" --run tests/leanchecker.lean --verbose DPGraph FormalCD Clafer
