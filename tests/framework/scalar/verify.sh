#!/usr/bin/env bash
# Run from this checkout or from the accompanying source package.
set -euo pipefail
src=$(cd "$(dirname "$0")" && pwd)
repo=$(cd "${1:?usage: bash verify.sh /path/to/built/theseus}" && pwd)
cli="$repo/.lake/build/bin/theseus"
lib="$repo/.lake/build/lib/lean"
test -x "$cli"
test -f "$lib/Theseus/Framework/RangeMode.olean"
test -f "$lib/Theseus/Library/Execution.olean"
if [[ -f "$src/lean-toolchain" ]]; then cmp "$src/lean-toolchain" "$repo/lean-toolchain"; fi
cd "$repo"
export LEAN_NUM_THREADS=1 CLANGXX="${CLANGXX:-clang++-22}"
unset THESEUS_PROJECT LEAN_SRC_PATH LEAN_PATH
prefix=$(lean --print-prefix)
export PATH="$prefix/bin:$PATH"
out=$(mktemp -d)
echo "Logs and objects in $out"
mkdir -p "$out/Theseus/Framework" "$out/tests/framework"
# Resolve all the existing dependencies in place. Compile the four shared
# modules once, inside this output directory. Never write into the project.
for item in "$lib"/Theseus/*; do
  [[ ${item##*/} == Framework ]] || ln -s "$item" "$out/Theseus/"
done
for item in "$lib"/Theseus/Framework/*; do
  case "${item##*/}" in
    ScalarBind.*|ScalarOrders.*|ScalarRead.*|ScalarCall.*) continue ;;
  esac
  ln -s "$item" "$out/Theseus/Framework/"
done
packages="$repo/.lake/packages"
export LEAN_PATH="$out:$packages/Qq/.lake/build/lib/lean:$packages/batteries/.lake/build/lib/lean:$packages/iris/Iris/.lake/build/lib/lean:$lib:$prefix/lib/lean"
build() {
  lean -j1 -DElab.async=false -R "$1" -o "$out/$2.olean" "$1/$2.lean"
}
sha256sum -c "$src/framework.sha256"
for mod in ScalarBind ScalarOrders ScalarRead ScalarCall; do
  if [[ -e "$src/$mod.lean" ]]; then cmp "$src/$mod.lean" "Theseus/Framework/$mod.lean"; fi
  build . "Theseus/Framework/$mod"
done
(cd "$out" && sha256sum Theseus/Framework/Scalar{Bind,Call,Orders,Read}.olean > shared.sha256)
unchanged() {
  sha256sum -c --quiet "$src/framework.sha256"
  (cd "$out" && sha256sum -c --quiet shared.sha256)
}
if [[ -e "$src/KernelDeps.lean" ]]; then cmp "$src/KernelDeps.lean" tests/framework/KernelDeps.lean; fi
build . tests/framework/KernelDeps
(
  cd "$src"
  "$cli" import search.cpp Program.lean --name Demo.program
  "$cli" import first.cpp FirstProgram.lean --name First.program
)
for mod in Program LowerBound CountEqual Check FirstProgram First AuditScalar; do
  unchanged
  build "$src" "$mod" | tee "$out/$mod.log"
  unchanged
done
cat "$out"/{LowerBound,CountEqual,Check,First}.log > "$out/checked.txt"
cmp "$src/checked.txt" "$out/checked.txt"
leanchecker -v Program LowerBound CountEqual Check FirstProgram First AuditScalar > "$out/replay.txt"
LC_ALL=C sort "$out/replay.txt" > "$out/actual"
printf 'replaying %s\n' AuditScalar Check CountEqual First FirstProgram LowerBound Program | cmp - "$out/actual"
cat "$out/replay.txt"
bash "$src/changes.sh" "$cli" "$out/changes" | tee "$out/checks.txt"
for kind in lower count; do
  if [[ -e "$src/$kind-rejected.txt" ]]; then
    cmp "$src/$kind-rejected.txt" "$out/changes/$kind-rejected.txt"
  fi
done
if [[ -e "$src/checks.txt" ]]; then cmp "$src/checks.txt" "$out/checks.txt"; fi
unchanged
