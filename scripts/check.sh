#!/usr/bin/env bash
# Audit the product. The optional installed run creates new regression locks.
set -euo pipefail
cd "$(dirname "$0")/.."
# Regenerate with bash scripts/check.sh --manifest > docs/LogicVersion.sha256
# from a checkout after staging additions and removals.
if [[ $# == 1 && $1 == --manifest ]]; then
  git ls-files -z -- . ':(exclude)docs/LogicVersion.sha256' | xargs -0 sha256sum
  exit
fi
if [[ $# != 0 && ( $# != 3 || $1 != --sdk ) ]]; then
  echo "usage: scripts/check.sh [--sdk SDK NEW_OUTPUT_DIRECTORY]" >&2
  exit 2
fi

sha256sum --quiet -c docs/LogicVersion.sha256
if [[ -e .git ]]; then
  bash scripts/check.sh --manifest | diff -u docs/LogicVersion.sha256 -
fi
(cd core && lake build)
python3 -B tests/boundary.py core
lake build

# Clients elaborate without the dependency walker or concrete refutations.
lake env lean -DwarningAsError=true tests/Behavior.lean
lake env lean -DwarningAsError=true tests/LogicClients.lean
python3 -B tests/axiom_report.py
python3 -B scripts/test_proof_tokens.py
lake env lean -DwarningAsError=true tests/Audit.lean | python3 -B scripts/audit.py
lake env lean -DwarningAsError=true tests/LogicDependencies.lean

if [[ $# == 3 ]]; then
  python3 -B tests/boundary.py installed "$2"
  python3 -B examples/pilots/run.py all "$3" --sdk "$2"
fi
