#!/usr/bin/env bash
# Focused discovery proofs from a checkout with the base library and CLI built.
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
shared=(ScalarBind ScalarOrders ScalarRead ScalarCall ScalarLaws
        MutableCall MutableFlow MutableLaws MutableVC MutableInfer
        DiscoverFM DiscoverLoop DiscoverSpace DiscoverDivision DiscoverQuery DiscoverSearch DiscoverPost DiscoverCut DiscoverOps DiscoverRender DiscoverRegion DiscoverObserve Discover)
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
  sha256sum -c --quiet "$src/frozen.sha256" "$src/commands.sha256"
}
sources
for m in "${shared[@]}"; do build . "Theseus/Framework/$m"; done
for m in KernelDeps AuditModules AuditParts PackageScope; do build . "tests/framework/$m"; done
for m in "${shared[@]}"; do
  sha256sum "$out/Theseus/Framework/$m.olean"
done > "$out/shared.sha256"
check() {
  sources
  sha256sum -c --quiet "$out/shared.sha256"
}
translate() {
  (cd "$1" && "$cli" import "$2.cpp" "$3.lean" --name "$4")
  build "$1" "$3"
}
translate "$src" development Development Examples.program
translate "$src" strength StrengthProgram Strength.program
translate "$src" coordinates Coordinates Signed.program
translate "$src/../scalar" search Program Demo.program
translate "$src/first" transfer Unseen Demo.Transfer.program
opts=(-Dtrace.Theseus.discovery.emit=true -Dtrace.Theseus.discovery.search=true
      -Dtrace.Theseus.discovery.time=true)
for m in Exploration Strength Observe Cut Signed; do
  check
  build "$src" "$m" "${opts[@]}" > "$out/$m.log" || { tail -50 "$out/$m.log"; exit 1; }
done
for m in DiscoveryAudit AuditDiscovery; do
  check
  build "$src" "$m" | tee "$out/$m.log"
done
bash "$src/transfer.sh" "$src/first" "$out" "$out/shared.sha256"
check
build "$src/first" AuditTransfer | tee "$out/AuditTransfer.log"
mods=(Theseus.Framework.{DiscoverFM,DiscoverLoop,DiscoverSpace,DiscoverDivision,DiscoverQuery,DiscoverSearch,DiscoverPost,DiscoverCut,DiscoverOps,DiscoverRender,DiscoverRegion,DiscoverObserve,Discover}
      Development StrengthProgram Coordinates Program Exploration Strength Cut Observe Signed
      Unseen Positive2 Positive4 Positive7 DiscoveryAudit AuditDiscovery AuditTransfer)
leanchecker -v "${mods[@]}" > "$out/replayed"
LC_ALL=C sort "$out/replayed" > "$out/sorted"
printf 'replaying %s\n' "${mods[@]}" | LC_ALL=C sort | cmp - "$out/sorted"
cat "$out/replayed"
check
