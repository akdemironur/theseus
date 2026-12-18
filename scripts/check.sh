#!/usr/bin/env bash
# Build, audit, and run deterministic checks. Pass --fuzz for the differential suite.
set -euo pipefail
cd "$(dirname "$0")/.."
lake build
lake env lean tests/Audit.lean | python3 scripts/audit.py
lake env lean tests/LifetimeDependencies.lean
lake env lean tests/LifetimeChecks.lean
lake env lean tests/Choices.lean
lake env lean tests/lifetime.lean
lake env lean tests/owned.lean
lake env lean tests/memory.lean
lake env lean tests/float.lean
lake env lean tests/concurrency.lean
lake env lean --run tests/frontend.lean
python3 scripts/fixtures.py
python3 tests/fixtures.py
python3 tests/cli.py
python3 tests/explore.py
python3 tests/coverage_check.py
if [[ ${1:-} == --fuzz ]]; then
  cargo test --manifest-path fuzz/Cargo.toml --locked --test differential __ephyra_check -- --ignored --nocapture
  log=$(mktemp)
  printf 'Differential log in %s\n' "$log"
  cargo test --manifest-path fuzz/Cargo.toml --locked --test differential -- --nocapture --test-threads=1 2>&1 | tee "$log"
  python3 fuzz/coverage.py "$log"
fi
