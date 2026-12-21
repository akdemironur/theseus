#!/usr/bin/env bash
# Use only a trusted local prior built with the same verifier installation.
set -euo pipefail
if [[ $# != 4 ]]; then
  echo "usage: bash $0 all|prepare|relink|controls PROJECT PRIOR OUTPUT" >&2
  exit 2
fi
mode=$1
project=$(realpath -e "$2")
prior=$(realpath -e "$3")
dest=$(realpath -m "$4")
repo=$(pwd -P)
src=verification/deterministic/edit-package
recipes=verification/deterministic/packages
export LEAN_NUM_THREADS=1 CXX=g++ CLANGXX=clang++-22
unset LEAN_PATH LEAN_SRC_PATH THESEUS_PROJECT
test -f "$prior/verified.json"
test -f "$project/packages/Both/bundle.json"
test -x "$repo/.lake/build/bin/theseus"

source_package() {
  lake env lean -j1 --run scripts/SourcePackage.lean "$@"
}

prepare_edit() {
  mkdir "$dest"
  mkdir "$dest/source" "$dest/tool"
  for name in A B Both; do
    cp -R "$project/packages/$name/src/." "$dest/source/"
  done
  patch --batch --fuzz=0 -d "$dest/source" -p1 < "$src/commute.patch"
  source_package create "$recipes/A.json" "$dest/A" "$dest/source"
  source_package create "$recipes/Both.json" "$dest/Both" "$dest/source"
  source_package install "$dest/A" "$dest/installed"
  source_package install "$project/packages/B" "$dest/installed"
  source_package install "$dest/Both" "$dest/installed"
  lake env lean -j1 -R scripts -o "$dest/tool/SourcePackage.olean" scripts/SourcePackage.lean
}

relink_edit() {
  RELINK_PROJECT="$dest/installed" RELINK_PRIOR="$prior" RELINK_OUT="$dest/work" \
    LEAN_PATH="$dest/tool" lake env lean -j1 "$src/Relink.lean"
  test -f "$dest/work/verified.json"
}

import_extra() {
  local root=$1 unit=$2 input=$3 name=$4
  shift 4
  local args=(import "$input" "$extra/$unit.lean" --name "Pair.$name" "$@")
  (cd "$root"
    "$repo/.lake/build/bin/theseus" "${args[@]}" --write
    "$repo/.lake/build/bin/theseus" "${args[@]}"
  )
  lake env lean -j1 -R "$extra" -o "$extra/$unit.olean" "$extra/$unit.lean"
}

control_edit() {
  local extra="$dest/controls" bad="$dest/incompatible" edit="$dest/work"
  test -f "$edit/verified.json"
  local original="$dest/original"
  mkdir "$extra" "$bad" "$original"
  for tree in "$bad" "$original"; do
    cp -R "$prior/examples" "$tree/"
    cp "$prior/lean-toolchain" "$prior/lakefile.toml" "$tree/"
  done
  patch --batch --fuzz=0 -d "$bad" -p1 < "$src/incompatible.patch"
  local libs
  libs=$(lake env printenv LEAN_PATH)
  export LEAN_PATH="$libs"
  local ex=examples/deterministic
  import_extra "$original" PriorA "$ex/accumulation.hpp" priorA \
    --library --declarations --include "$ex" --include "$ex/a"
  import_extra "$bad" BadClientAB "$ex/combined.cpp" badClientAB \
    --link "$ex/ab/both.hpp" --declarations --include "$ex/ab" --include "$ex" \
    --include "$ex/a" --include "$ex/b"
  export LEAN_PATH="$extra:$edit/proofs:$edit/native"
  local proof=tests/framework/edited
  local units=(PriorA BadClientAB Reselect Reject EditAudit EditDependency)
  for m in Reselect Reject EditAudit EditDependency; do
    lake env lean -j1 -R "$proof" -o "$extra/$m.olean" "$proof/$m.lean"
  done
  lake env leanchecker -v "${units[@]}" > "$extra/replay.log"
  printf 'replaying %s\n' "${units[@]}" | LC_ALL=C sort > "$extra/expected"
  LC_ALL=C sort "$extra/replay.log" | cmp "$extra/expected" -
  sha256sum "$extra"/*.olean "$extra/replay.log" > "$extra/checked.sha256"
}

case "$mode" in
  prepare) prepare_edit ;;
  relink) relink_edit ;;
  controls) control_edit ;;
  all) prepare_edit; relink_edit; control_edit ;;
  *) echo "unknown step $mode" >&2; exit 2 ;;
esac
