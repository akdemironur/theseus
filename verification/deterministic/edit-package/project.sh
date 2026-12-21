#!/usr/bin/env bash
# Use the trusted source-package tool from the local edit preparation.
set -euo pipefail
if [[ $# != 3 && $# != 4 ]]; then
  echo "usage: bash $0 TOOL [INSTALLATION BUILD | EDIT] OUTPUT" >&2
  exit 2
fi
for path in "$@"; do
  if [[ $path != /* || $path = *:* || $(realpath -m "$path") != "$path" ]]; then
    echo "expected a direct absolute path" >&2
    exit 2
  fi
done
tool=$1
out=${!#}
test ! -e "$out" && test ! -L "$out" || { echo "output already exists" >&2; exit 2; }
test -f "$tool/SourcePackage.olean"
unset LEAN_SRC_PATH THESEUS_PROJECT PROJECT_EDIT PROJECT_PAIR PROJECT_BUILD
if [[ $# == 4 ]]; then
  test -d "$2/packages"
  test -f "$3/verified.json"
  test ! -e "$3/reuse.json"
  export PROJECT_PAIR="$2" PROJECT_BUILD="$3"
else
  test -f "$2/work/verified.json"
  test -f "$2/work/reuse.json"
  test -f "$2/controls/checked.sha256"
  test -d "$2/installed/packages"
  (cd "$2/controls" && sha256sum --check --quiet checked.sha256)
  export PROJECT_EDIT="$2"
fi
export LEAN_PATH="$tool" LEAN_NUM_THREADS=1 PROJECT_OUT="$out"
lake env lean -j1 verification/deterministic/edit-package/Projection.lean
test -f "$out/projected.json"
