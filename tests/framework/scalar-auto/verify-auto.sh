#!/usr/bin/env bash
# Run from this checkout or from the accompanying source package.
set -euo pipefail
src=$(cd "$(dirname "$0")" && pwd)
repo=$(cd "${1:?usage: bash verify-auto.sh /path/to/built/theseus}" && pwd)
prior="$src"
if [[ ! -e "$src/search.cpp" ]]; then prior="$src/../scalar"; fi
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
shared=(ScalarBind RangeCall RangeMode ScalarOrders ScalarRead ScalarCall
        LoopSyntax ScalarFlow ScalarLaws ScalarSearch ScalarSuffix ScalarRunLength
        ScalarExtrema ScalarSubarray ScalarExcursion ScalarWindow ScalarDistance ScalarFor ScalarStops ScalarWindowSearch ScalarInfer)
# Build fresh objects for the shared modules and link their dependencies.
for item in "$lib"/Theseus/*; do
  [[ ${item##*/} == Framework ]] || ln -s "$item" "$out/Theseus/"
done
for item in "$lib"/Theseus/Framework/*; do
  file=${item##*/}
  [[ " ${shared[*]} " == *" ${file%%.*} "* ]] || ln -s "$item" "$out/Theseus/Framework/"
done
packages="$repo/.lake/packages"
export LEAN_PATH="$out:$packages/Qq/.lake/build/lib/lean:$packages/batteries/.lake/build/lib/lean:$packages/iris/Iris/.lake/build/lib/lean:$lib:$prefix/lib/lean"
build() {
  local root=$1 mod=$2
  shift 2
  lean -j1 -DElab.async=false "$@" -R "$root" -o "$out/$mod.olean" "$root/$mod.lean"
}
sha256sum -c "$src/inference.sha256"
(cd "$src" && sha256sum -c commands.sha256)
for mod in "${shared[@]}"; do
  if [[ -e "$src/$mod.lean" ]]; then cmp "$src/$mod.lean" "Theseus/Framework/$mod.lean"; fi
  build . "Theseus/Framework/$mod"
done
(cd "$out" && for m in "${shared[@]}"; do sha256sum "Theseus/Framework/$m.olean"; done > shared.sha256)
unchanged() {
  sha256sum -c --quiet "$src/inference.sha256"
  (cd "$out" && sha256sum -c --quiet shared.sha256)
}
for mod in KernelDeps AuditModules AuditParts PackageScope; do
  if [[ -e "$src/$mod.lean" ]]; then cmp "$src/$mod.lean" "tests/framework/$mod.lean"; fi
  build . "tests/framework/$mod"
done
(
  cd "$prior"
  "$cli" import search.cpp Program.lean --name Demo.program
)
(
  cd "$src"
  "$cli" import variants.cpp Variants.lean --name Demo.Variants.program
  "$cli" import distinct.cpp Distinct.lean --name Demo.Distinct.program
)
# Keep all implementation proofs independent of the manual solutions.
for mod in Program Variants Distinct Automatic OtherLoops ThreePaths FlowControls AuditInference \
           LowerBound CountEqual Check Parity; do
  unchanged
  root="$src"
  opts=()
  case "$mod" in
    Program|LowerBound|CountEqual|Check) root="$prior" ;;
    Automatic|OtherLoops|ThreePaths) opts=(-Dtrace.Theseus.scalar.infer=true) ;;
  esac
  build "$root" "$mod" ${opts[@]+"${opts[@]}"} | tee "$out/$mod.log"
  unchanged
done
(cd "$out" && sha256sum -c "$src/emitted.sha256")
axioms='[propext, Classical.choice, Quot.sound]'
for name in Count Lower Below After Different Length; do
  echo "Demo.Auto.$name.correct checked live inferred loop, dependencies and axioms $axioms"
done | cmp - "$out/AuditInference.log"
for name in countOriginal lowerOriginal lowerQuery countQuery lowerEmpty countEmpty; do
  echo "'Demo.Auto.$name' depends on axioms: $axioms"
done | cmp - "$out/Parity.log"
mods=(Theseus.Framework.LoopSyntax Theseus.Framework.ScalarFlow Theseus.Framework.ScalarLaws
      Theseus.Framework.ScalarSearch Theseus.Framework.ScalarSuffix
      Theseus.Framework.ScalarRunLength Theseus.Framework.ScalarExtrema
      Theseus.Framework.ScalarSubarray Theseus.Framework.ScalarExcursion Theseus.Framework.ScalarWindow
      Theseus.Framework.ScalarDistance
      Theseus.Framework.ScalarFor Theseus.Framework.ScalarStops Theseus.Framework.ScalarWindowSearch
      Theseus.Framework.ScalarInfer
      Automatic Variants OtherLoops Distinct ThreePaths AuditInference FlowControls Parity)
leanchecker -v "${mods[@]}" > "$out/auto-replay.txt"
LC_ALL=C sort "$out/auto-replay.txt" > "$out/actual"
printf 'replaying %s\n' "${mods[@]}" | LC_ALL=C sort | cmp - "$out/actual"
cat "$out/auto-replay.txt"
bash "$src/controls.sh" "$cli" "$out/edits" "$prior/search.cpp" | tee "$out/auto-checks.txt"
if [[ -f "$src/auto-checks.txt" ]]; then cmp "$src/auto-checks.txt" "$out/auto-checks.txt"; fi
unchanged
