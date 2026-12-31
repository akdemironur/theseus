#!/usr/bin/env bash
# Focused discovery proofs from a checkout with the base library and CLI built.
set -euo pipefail
src=$(cd "$(dirname "$0")" && pwd)
cd "$src/../../.."
cli=$PWD/.lake/build/bin/theseus
lib=$PWD/.lake/build/lib/lean
packages=$PWD/.lake/packages
[[ -x $cli && -s $lib/Theseus/Framework/RangeMode.olean ]]
export LEAN_NUM_THREADS=1 LEAN_ABORT_ON_PANIC=1 CLANGXX="${CLANGXX:-clang++-22}"
unset THESEUS_PROJECT LEAN_SRC_PATH LEAN_PATH
prefix=$(lean --print-prefix)
export PATH="$prefix/bin:$PATH"
if [[ $# == 0 ]]; then
  out=$(mktemp -d)
else
  [[ $# == 1 && $1 = /* ]]
  out=$1
  mkdir -- "$out"
fi
echo "Logs and objects in $out"
mkdir -p "$out/Theseus/Framework" "$out/tests/framework"
shared=(RangeFrame RangeRules ScalarBind RangeCall RangeLocals RangeReads RangeMode
        ScalarOrders ScalarRead ScalarCall ScalarLaws
        MutableCall LoopSyntax MutableFlow MutableLaws MutableVC DiscoverLoop MutableFor MutableInfer
        DiscoverFM DiscoverSpace DiscoverResidue DiscoverDivision DiscoverCut DiscoverQuery DiscoverSearch DiscoverPost DiscoverOps DiscoverRender DiscoverPaths DiscoverRegion DiscoverObserve Discover)
# Resolve base dependencies in place, keeping the current modules separate.
for item in "$lib"/Theseus/*; do
  [[ ${item##*/} == Framework ]] || ln -s "$item" "$out/Theseus/"
done
for item in "$lib"/Theseus/Framework/*; do
  file=${item##*/}
  [[ " ${shared[*]} DiscoverFailure DiscoverExplain DiscoverInspect CallRefutation CallObservation DiscoverConcrete " == *" ${file%%.*} "* ]] || ln -s "$item" "$out/Theseus/Framework/"
done
export LEAN_PATH="$out:$packages/Qq/.lake/build/lib/lean:$packages/batteries/.lake/build/lib/lean:$packages/iris/Iris/.lake/build/lib/lean:$lib:$prefix/lib/lean"
build() {
  local root=$1 mod=$2
  shift 2
  lean -j1 -DElab.async=false "$@" -R "$root" -o "$out/$mod.olean" "$root/$mod.lean"
}
sources() {
  sha256sum -c --quiet "$src/inference.sha256" "$src/commands.sha256" "$src/diagnostics.sha256"
}
sources
cp "$src/inference.sha256" "$out/inference.sha256"
for m in "${shared[@]}"; do build . "Theseus/Framework/$m"; done
for m in KernelDeps AuditModules AuditParts PackageScope; do build . "tests/framework/$m"; done
for m in "${shared[@]}"; do
  sha256sum "$out/Theseus/Framework/$m.olean"
done > "$out/shared.sha256"
check() {
  sources
  cmp "$src/inference.sha256" "$out/inference.sha256"
  sha256sum -c --quiet "$out/shared.sha256"
}
translate() {
  # Without --write the CLI checks the saved translation byte for byte.
  (cd "$1" && "$cli" import "$2.cpp" "$3.lean" --name "$4")
  build "$1" "$3"
}
translate "$src" development Development Examples.program
translate "$src" strength StrengthProgram Strength.program
translate "$src" coordinates Coordinates Signed.program
translate "$src/../scalar" search Program Demo.program
translate "$src/first" transfer Unseen Demo.Transfer.program
translate "$src/second" transfer Second Demo.Transfer.program
translate "$src/third" transfer Third Demo.Transfer.program
for m in Conserved ResidueChecks CaptureChecks Projection; do
  build "$src" "$m" 2>&1 | tee "$out/$m.log"
  if grep -Eq 'PANIC|sorryAx' "$out/$m.log"; then exit 1; fi
done
for mod in Development StrengthProgram Coordinates Program Unseen Second Third \
    tests/framework/{KernelDeps,AuditModules,AuditParts,PackageScope}; do
  sha256sum "$out/$mod.olean"
done >> "$out/shared.sha256"
opts=(-Dtrace.Theseus.discovery.emit=true -Dtrace.Theseus.discovery.search=true
      -Dtrace.Theseus.discovery.time=true)
for m in Exploration Strength Observe Cut Signed; do
  check
  build "$src" "$m" "${opts[@]}" > "$out/$m.log" || { tail -50 "$out/$m.log"; exit 1; }
  if grep -Eq 'PANIC|sorryAx' "$out/$m.log"; then exit 1; fi
done
for m in DiscoveryAudit AuditDiscovery; do
  check
  build "$src" "$m" | tee "$out/$m.log"
done
bash "$src/transfer.sh" "$src" "$out" "$out/shared.sha256"
check
build "$src/first" AuditTransfer | tee "$out/AuditTransfer.log"
build "$src/second" AuditSecond | tee "$out/AuditSecond.log"
build "$src/third" AuditThird | tee "$out/AuditThird.log"
for compiler in g++ clang++-22; do
    "$compiler" -std=c++20 -O2 -Dmain=transfer_entry -c "$src/second/transfer.cpp" -o "$out/transfer.o"
    "$compiler" -std=c++20 -O2 "$src/second/witness.cpp" "$out/transfer.o" -o "$out/witness"
    "$out/witness" > "$out/$compiler.witness"
    grep -Fx '1 1 1' "$out/$compiler.witness"
    "$compiler" -std=c++20 -O2 -Dmain=transfer_entry -c "$src/third/transfer.cpp" -o "$out/third.o"
    "$compiler" -std=c++20 -O2 "$src/third/witness.cpp" "$out/third.o" -o "$out/third"
    "$out/third" > "$out/$compiler.third"
    grep -Fx '3' "$out/$compiler.third"
done
mods=(Theseus.Framework.{DiscoverFM,DiscoverLoop,MutableFor,DiscoverSpace,DiscoverResidue,DiscoverDivision,DiscoverQuery,DiscoverSearch,DiscoverPost,DiscoverCut,DiscoverOps,DiscoverRender,DiscoverPaths,DiscoverRegion,DiscoverObserve,Discover}
      Development StrengthProgram Coordinates Program Exploration Strength Cut Observe Signed
      Conserved ResidueChecks CaptureChecks Projection Unseen Positive{1..7} DiscoveryAudit AuditDiscovery AuditTransfer)
trial=(Second TrialPositive{1..8} AuditSecond)
last=(Third FinalPositive{1..6} AuditThird)
leanchecker -v "${mods[@]}" > "$out/replayed"
leanchecker -v "${trial[@]}" >> "$out/replayed"
leanchecker -v "${last[@]}" >> "$out/replayed"
LC_ALL=C sort "$out/replayed" > "$out/sorted"
printf 'replaying %s\n' "${mods[@]}" "${trial[@]}" "${last[@]}" | LC_ALL=C sort | cmp - "$out/sorted"
cat "$out/replayed"
# Exercise the computed plan behind a named selection without executing the C++.
cp "$src/depth.cpp" "$out/depth.cpp"
(cd "$out" && "$cli" import depth.cpp Staged.lean --name Staged.program --write)
translate "$out" depth Staged Staged.program
cmp "$src/depth.cpp" "$out/depth.cpp"
build "$src" DepthCheck | tee "$out/DepthCheck.log"
grep -Fx 'checked a left spine of 16 additions and reads at versions zero and one' "$out/DepthCheck.log"
leanchecker -v Staged DepthCheck > "$out/depth.replay"
printf 'replaying %s\n' DepthCheck Staged | cmp - <(LC_ALL=C sort "$out/depth.replay")
check
# Separate the optional counterexample tests from the provider and its cost.
check
tools=(Theseus/Framework/Discover{Failure,Explain,Inspect} Theseus/Framework/{CallRefutation,CallObservation,DiscoverConcrete})
for m in "${tools[@]}"; do build . "$m"; done
examples=(FailureControls FailureChecks FailureAudit ExplainChecks ExplainAudit InspectChecks InspectAudit
          ConcreteChecks ConcreteAudit CellChecks CellAudit)
for m in "${examples[@]}"; do
  build "$src" "$m" 2>&1 | tee "$out/$m.log"
  if grep -Eq 'PANIC|sorryAx' "$out/$m.log"; then exit 1; fi
done
diagnostics=("${tools[@]//\//.}" "${examples[@]}")
leanchecker -v "${diagnostics[@]}" | tee "$out/diagnostics"
LC_ALL=C sort "$out/diagnostics" > "$out/diagnostics.sorted"
printf 'replaying %s\n' "${diagnostics[@]}" | LC_ALL=C sort | cmp - "$out/diagnostics.sorted"
python3 -IB verification/deterministic/scalar-cost/discovery.py "$out" > "$out/cost.json"
check
