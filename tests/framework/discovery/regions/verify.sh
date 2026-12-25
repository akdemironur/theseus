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
        ScalarOrders ScalarRead ScalarCall ScalarLaws
        MutableCall LoopSyntax MutableFlow MutableLaws MutableVC MutableInfer
        DiscoverFM DiscoverLoop DiscoverSpace DiscoverResidue DiscoverDivision DiscoverCut DiscoverQuery DiscoverSearch DiscoverPost DiscoverOps DiscoverRender DiscoverPaths DiscoverRegion DiscoverObserve Discover)
shared+=(EmptyCall EmptyMode)
core=(RegionOrigins RegionZones RegionTransfer RegionProject RegionSlices RegionNormalize RegionDiscover)
providers=(RegionFlag RegionReverse RegionPartition RegionRemove RegionFill RegionFrame RegionVariation)
mixed=(ConjunctRead ConjunctList ConjunctWrite)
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
    sha256sum --quiet -c "$src/sources.sha256" "$src/engine.sha256" "$src/../inference.sha256"
}
inputs
cp "$src/sources.sha256" "$src/engine.sha256" "$src/../inference.sha256" "$out/"
for mod in "${shared[@]}"; do build . "Theseus/Framework/$mod"; done
for mod in KernelDeps AuditModules AuditParts PackageScope; do build . "tests/framework/$mod"; done
translate "$src/../../mutable" flag FlagProgram Demo.Flag.program
translate "$src/../../mutable" transfer TransferProgram Demo.Transfer.program
translate "$src/../../mutable" frame FrameProgram Demo.Frame.program
translate "$src/../../scalar" search Program Demo.program
translate "$src" Variation Variation Demo.Variation.program
(cd "$src"; "$cli" Variation.cpp) | tee "$out/witness"
grep -Fx 'ok 337' "$out/witness"
for c in g++ clang++-22; do
    "$c" -std=c++20 -O2 "$src/Variation.cpp" -o "$out/$c.variation"
    rc=0
    "$out/$c.variation" || rc=$?
    echo "$c $rc" | tee -a "$out/outcomes"
    [[ $rc = 81 ]]
done
build "$src/.." DiscoveryAudit
build "$src/.." EmptyReview
for mod in "${core[@]}"; do build "$src" "$mod"; done
{
    for mod in "${shared[@]}"; do sha256sum "$out/Theseus/Framework/$mod.olean"; done
    for mod in "${core[@]}" FlagProgram TransferProgram FrameProgram Variation Program; do sha256sum "$out/$mod.olean"; done
} > "$out/engine.oleans"
for mod in "${providers[@]}" "${mixed[@]}"; do
    sha256sum --quiet -c "$out/engine.oleans"
    build "$src" "$mod" -Dtrace.Theseus.discovery.search=true -Dtrace.Theseus.discovery.emit=true \
        >"$out/$mod.log" 2>&1 || { tail -50 "$out/$mod.log"; exit 1; }
    if grep -Eq 'PANIC|sorryAx' "$out/$mod.log"; then exit 1; fi
    grep -F 'depends on axioms: [propext, Classical.choice, Quot.sound]' "$out/$mod.log"
done
for mod in RegionNullable RegionEmpty RegionChecks RegionAudit ConjunctAudit; do
    build "$src" "$mod" | tee "$out/$mod.log"
done
grep -Fx '    ⊢ [] ≠ []' "$out/ConjunctList.log"
bash "$src/conjuncts.sh" "$out/conjuncts" | tee "$out/conjunct-rejections"
bash "$src/controls.sh" "$cli" "$out/controls" "$src" | tee "$out/rejections"
names=(Variation "${core[@]}" "${providers[@]}" RegionNullable RegionEmpty RegionChecks RegionAudit)
names+=(Program "${mixed[@]}" ConjunctAudit)
leanchecker -v "${names[@]}" | tee "$out/replayed"
LC_ALL=C sort "$out/replayed" > "$out/sorted"
printf 'replaying %s\n' "${names[@]}" | LC_ALL=C sort | cmp - "$out/sorted"
sha256sum --quiet -c "$out/engine.oleans"
inputs
echo "Verified mutable applications in $out"
