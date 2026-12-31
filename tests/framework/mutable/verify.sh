#!/usr/bin/env bash
# Focused mutable proofs from a checkout with the base library and CLI built.
set -euo pipefail
src=$(cd "$(dirname "$0")" && pwd)
cd "$src/../../.."
cli=$PWD/.lake/build/bin/theseus
lib=$PWD/.lake/build/lib/lean
packages=$PWD/.lake/packages
[[ -x $cli && -s $lib/Theseus/Framework/RangeMode.olean ]]
export LEAN_NUM_THREADS=1 CLANGXX="${CLANGXX:-clang++-22}"
unset THESEUS_PROJECT LEAN_SRC_PATH LEAN_PATH
prefix=$(lean --print-prefix)
export PATH="$prefix/bin:$PATH"
out=$(mktemp -d)
echo "Logs and objects in $out"
mkdir -p "$out/Theseus/Framework" "$out/tests/framework"
shared=(ScalarBind RangeCall RangeMode ScalarOrders ScalarRead ScalarCall ScalarLaws
        MutableCall LoopSyntax MutableFlow MutableLaws MutableVC DiscoverLoop MutableFor MutableInfer MutableBridge)
# Resolve base dependencies in place, keeping the current modules separate.
for item in "$lib"/Theseus/*; do
  [[ ${item##*/} == Framework ]] || ln -s "$item" "$out/Theseus/"
done
for item in "$lib"/Theseus/Framework/*; do
  file=${item##*/}
  [[ " ${shared[*]} " == *" ${file%%.*} "* ]] || ln -s "$item" "$out/Theseus/Framework/"
done
export LEAN_PATH="$out:$packages/Qq/.lake/build/lib/lean:$packages/batteries/.lake/build/lib/lean:$packages/iris/Iris/.lake/build/lib/lean:$lib:$prefix/lib/lean"
build() {
  local root=$1 mod=$2
  shift 2
  lean -j1 -DElab.async=false "$@" -R "$root" -o "$out/$mod.olean" "$root/$mod.lean"
}
sources() {
  sha256sum -c --quiet "$src/inference.sha256"
  (cd "$src" && sha256sum -c --quiet commands.sha256 imports.sha256)
}
sources
for m in "${shared[@]}"; do build . "Theseus/Framework/$m"; done
for m in KernelDeps AuditModules AuditParts PackageScope; do build . "tests/framework/$m"; done
(cd "$out" && for m in "${shared[@]}"; do sha256sum "Theseus/Framework/$m.olean"; done > shared.sha256)
for name in Flag Transfer Frame; do
  file=$(printf %s "$name" | tr '[:upper:]' '[:lower:]')
  (cd "$src" && "$cli" import "$file.cpp" "${name}Program.lean" --name "Demo.$name.program")
  build "$src" "${name}Program"
done
for m in Flag Reverse Partition Remove Fill Frame AuditMutable Consumer; do
  sources
  (cd "$out" && sha256sum -c --quiet shared.sha256)
  opts=()
  if [[ $m != AuditMutable && $m != Consumer ]]; then opts=(-Dtrace.Theseus.mutable.infer=true); fi
  build "$src" "$m" ${opts[@]+"${opts[@]}"} | tee "$out/$m.log"
done
(cd "$out" && sha256sum -c "$src/emitted.sha256" "$src/downstream.sha256")
modules=(Theseus.Framework.LoopSyntax Theseus.Framework.DiscoverLoop Theseus.Framework.Mutable{Call,Flow,For,Laws,VC,Infer,Bridge}
         FlagProgram TransferProgram FrameProgram Flag Reverse Partition Remove Fill Frame AuditMutable Consumer)
leanchecker -v "${modules[@]}" > "$out/replayed"
LC_ALL=C sort "$out/replayed" > "$out/sorted"
printf 'replaying %s\n' "${modules[@]}" | LC_ALL=C sort | cmp - "$out/sorted"
cat "$out/replayed"
bash "$src/controls.sh" "$cli" "$out/edits" | tee "$out/controls.log"
cmp "$src/controls.txt" "$out/controls.log"
sources
(cd "$out" && sha256sum -c --quiet shared.sha256)
