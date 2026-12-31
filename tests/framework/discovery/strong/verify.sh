#!/usr/bin/env bash
# Development add-on for a checkout with the ordinary base library and CLI built.
set -euo pipefail
src=$(cd "$(dirname "$0")" && pwd)
cd "$src/../../../.."
cli=$PWD/.lake/build/bin/theseus
lib=$PWD/.lake/build/lib/lean
packages=$PWD/.lake/packages
[[ -x $cli && -s $lib/Theseus/Framework/RangeMode.olean ]]
export LEAN_NUM_THREADS=1 LEAN_ABORT_ON_PANIC=1 CLANGXX="${CLANGXX:-clang++-22}"
unset THESEUS_PROJECT LEAN_SRC_PATH LEAN_PATH
prefix=$(lean --print-prefix)
export PATH="$prefix/bin:$PATH"
[[ $# == 1 && $1 = /* ]]
out=$1
mkdir -- "$out"
mkdir -p "$out/Theseus/Framework" "$out/tests/framework"
shared=(RangeFrame RangeRules ScalarBind RangeCall RangeLocals RangeReads RangeMode
        ScalarOrders ScalarRead ScalarCall ScalarPack ScalarLaws
        MutableCall LoopSyntax MutableFlow MutableLaws MutableVC DiscoverLoop MutableFor MutableInfer
        DiscoverFM DiscoverSpace DiscoverResidue DiscoverDivision DiscoverCut DiscoverQuery DiscoverSearch DiscoverPost DiscoverOps DiscoverRender DiscoverPaths DiscoverRegion DiscoverObserve Discover)
core=(StrongLoop StrongCall StrongSteps StrongRender StrongDiscover)
providers=(StrongCount StrongLower StrongBelow StrongAfter StrongLength StrongDifferent StrongGap StrongClassify StrongReload)
for item in "$lib"/Theseus/*; do
    [[ ${item##*/} == Framework ]] || ln -s "$item" "$out/Theseus/"
done
for item in "$lib"/Theseus/Framework/*; do
    file=${item##*/}
    [[ " ${shared[*]} ScalarFlow ScalarInfer " == *" ${file%%.*} "* ]] || ln -s "$item" "$out/Theseus/Framework/"
done
export LEAN_PATH="$out:$packages/Qq/.lake/build/lib/lean:$packages/batteries/.lake/build/lib/lean:$packages/iris/Iris/.lake/build/lib/lean:$lib:$prefix/lib/lean"
build() {
    local root=$1 mod=$2
    shift 2
    lean -j1 -DElab.async=false "$@" -R "$root" -o "$out/$mod.olean" "$root/$mod.lean"
}
translate() {
    (cd "$1" && "$cli" import "$2.cpp" "$3.lean" --name "$4")
    build "$1" "$3"
}
inputs() {
    sha256sum --quiet -c "$src/sources.sha256" "$src/../inference.sha256"
}
inputs
cp "$src/sources.sha256" "$src/../inference.sha256" "$out/"
for mod in "${shared[@]}"; do build . "Theseus/Framework/$mod"; done
for mod in KernelDeps AuditModules AuditParts PackageScope; do build . "tests/framework/$mod"; done
translate "$src/../../scalar" search Program Demo.program
translate "$src/../../scalar-auto" variants Variants Demo.Variants.program
translate "$src/../../scalar-auto" distinct Distinct Demo.Distinct.program
translate "$src/.." development Development Examples.program
for mod in "${core[@]}"; do build "$src" "$mod"; done
{
    for mod in "${shared[@]}"; do sha256sum "$out/Theseus/Framework/$mod.olean"; done
    for mod in "${core[@]}" Program Variants Distinct Development; do sha256sum "$out/$mod.olean"; done
} > "$out/engine.sha256"
for mod in "${providers[@]}"; do
    sha256sum --quiet -c "$out/engine.sha256"
    build "$src" "$mod" -Dtrace.Theseus.discovery.search=true -Dtrace.Theseus.discovery.emit=true \
        >"$out/$mod.log" 2>&1 || { tail -50 "$out/$mod.log"; exit 1; }
    if grep -Eq 'PANIC|sorryAx|error:' "$out/$mod.log"; then exit 1; fi
    grep -F 'depends on axioms: [propext, Classical.choice, Quot.sound]' "$out/$mod.log"
done
build "$src" StrongAudit | tee "$out/StrongAudit.log"
bash "$src/controls.sh" "$cli" "$out/controls" "$src" | tee "$out/rejections"
names=("${core[@]}" "${providers[@]}" StrongAudit)
leanchecker -v "${names[@]}" | tee "$out/replayed"
LC_ALL=C sort "$out/replayed" > "$out/sorted"
printf 'replaying %s\n' "${names[@]}" | LC_ALL=C sort | cmp - "$out/sorted"
sha256sum --quiet -c "$out/engine.sha256"
inputs
echo "Verified scalar applications in $out"
