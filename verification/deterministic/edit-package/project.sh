#!/usr/bin/env bash
# Use the trusted source-package tool from the local edit preparation.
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
edit=$2
out=$3
test ! -e "$out" && test ! -L "$out" || { echo "output already exists" >&2; exit 2; }
test -f "$tool/SourcePackage.olean"
test -f "$edit/work/verified.json"
test -f "$edit/work/reuse.json"
test -f "$edit/controls/checked.sha256"
test -d "$edit/installed/packages"
(cd "$edit/controls" && sha256sum --check --quiet checked.sha256)
unset LEAN_SRC_PATH THESEUS_PROJECT
export LEAN_PATH="$tool" LEAN_NUM_THREADS=1 PROJECT_EDIT="$edit" PROJECT_OUT="$out"
lake env lean -j1 verification/deterministic/edit-package/Projection.lean
test -f "$out/projected.json"
