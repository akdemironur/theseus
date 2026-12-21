#!/usr/bin/env bash
# Keep the negative program, tool objects and claims separate from the edit.
set -euo pipefail
if [[ $# != 3 ]]; then
  echo "usage: bash $0 TOOL EDIT OUTPUT" >&2
  exit 2
fi
for path in "$@"; do
  if [[ $path != /* || $path = *:* || $(realpath -m "$path") != "$path" ]]; then
    echo "expected a direct absolute path" >&2
    exit 2
  fi
done
tool=$1
out=$3
test -f "$tool/SourcePackage.olean"
test -f "$2/work/verified.json"
test -f "$2/work/reuse.json"
test -d "$2/installed/packages"
mkdir "$out"
src=verification/deterministic/edit-package
unset LEAN_SRC_PATH THESEUS_PROJECT
export EDIT_PACKAGE="$2" EDIT_REJECTION="$out/rejected"
export LEAN_PATH="$out:$tool" LEAN_NUM_THREADS=1
for unit in BadSupply BadControl; do
  lake env lean -j1 -R "$src" -o "$out/$unit.olean" "$src/$unit.lean"
done
lake env lean -j1 "$src/BadGate.lean"
test -f "$out/rejected/bad.json"
test ! -e "$out/rejected/proofs/Accumulator.olean"
