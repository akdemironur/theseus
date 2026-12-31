#!/usr/bin/env bash
# Run under lake env after building Theseus.Framework.EmptyMode and the importer.
set -euo pipefail
export LEAN_NUM_THREADS=1 LEAN_ABORT_ON_PANIC=1 LC_ALL=C.UTF-8
src=$PWD/tests/framework/discovery
here=$src/witness
cli=$(realpath "${THESEUS:-.lake/build/bin/theseus}")
out=${1:?supply an unused output directory}
export PATH="$(lean --print-prefix)/bin:$PATH"
mkdir "$out"
out=$(cd "$out" && pwd -P)
export LEAN_PATH="$out:${LEAN_PATH:?use lake env bash}"
mkdir -p "$out/tests/framework"
inputs() {
  sha256sum -c --quiet "$here/sources.sha256" "$src/inference.sha256" "$src/regions/engine.sha256"
}
modules=(Theseus.Framework.{DiscoverQuery,DiscoverSearch,DiscoverPost,DiscoverRender,DiscoverPaths,DiscoverRegion,DiscoverObserve,Discover,EmptyMode})
build() {
  local root=$1 mod=$2
  shift 2
  lean -j1 -DElab.async=false -R "$root" "$@" -o "$out/$mod.olean" "$root/$mod.lean" > "$out/$mod.log" ||
    { tail -40 "$out/$mod.log" >&2; return 1; }
  if grep -Eq 'error:|warning:|PANIC|sorryAx' "$out/$mod.log"; then return 1; fi
  modules+=("${mod//\//.}")
}
inputs
lake build Theseus.Framework.RegionDiscover
(cd "$src" && "$cli" import development.cpp Development.lean --name Examples.program)
(cd "$src/../mutable" && "$cli" import transfer.cpp TransferProgram.lean --name Demo.Transfer.program)
build "$src" Development
build "$src/../mutable" TransferProgram
for mod in KernelDeps AuditModules AuditParts PackageScope; do build . "tests/framework/$mod"; done
for mod in DiscoveryAudit EmptyReview Projection; do build "$src" "$mod"; done
build "$src/cuts" CutBinding
build "$here" WitnessBinding
grep -Fx 'checked witness scope and both equation orientations' "$out/WitnessBinding.log"
modules+=(Theseus.Framework.Region{Origins,Zones,Transfer,Project,Slices,Normalize,Discover})
sha256sum .lake/build/lib/lean/Theseus/Framework/Region{Origins,Zones,Transfer,Project,Slices,Normalize,Discover}.olean "$out"/*.olean "$out"/tests/framework/*.olean > "$out/support.sha256"
for mod in WeightResult FillResult; do
  sha256sum -c --quiet "$out/support.sha256"
  build "$here" "$mod" -Dtrace.Theseus.discovery.search=true -Dtrace.Theseus.discovery.emit=true
  grep -F 'depends on axioms: [propext, Classical.choice, Quot.sound]' "$out/$mod.log"
  grep -F 'replay 1/' "$out/$mod.log" | grep -F 'reduction0 (xs.take s.2.1) key'
  test "$(grep -c 'replay [0-9]/' "$out/$mod.log")" = 1
done
build "$here" WitnessNull
build "$here" WitnessAudit
grep -Fx 'checked both exact observations, allocated calls and null extensions' "$out/WitnessAudit.log"
leanchecker -v "${modules[@]}" > "$out/replay"
printf 'replaying %s\n' "${modules[@]}" | sort | cmp - <(sort "$out/replay")

reject() {
  local source=$1 name=$2 old=$3 replacement=$4 expected=$5 detail=$6 rc=0
  sed -e '/^#print/d' -e "s/$old/$replacement/" "$here/$source.lean" > "$out/$name.lean"
  lean -j1 -DElab.async=false -R "$out" "$out/$name.lean" > "$out/$name.log" 2> "$out/$name.err" || rc=$?
  [[ $rc == 1 && ! -s $out/$name.err ]]
  if grep -Eq 'PANIC|sorryAx|error\(' "$out/$name.log"; then return 1; fi
  test "$(grep -c ': error:' "$out/$name.log")" = "$expected"
  test "$(grep -Fc "$name.lean:7:0: error: unsolved goals" "$out/$name.log")" = "$expected"
  grep -Fx "$detail" "$out/$name.log"
}
reject WeightResult OffByOne 't = xs.length + xs.countP' 't = 1 + xs.length + xs.countP' 3 '⊢ ↑0 = ↑(1 + [].length + 0)'
reject WeightResult BadSibling 'xs.length ≤ t' 'xs.length < t' 3 '⊢ xs.length < s.snd.snd'
reject FillResult OtherValue 'min xs.length k.toNat = t' 'min xs.length k.toNat + 1 = t' 2 '⊢ ↑0 = ↑(min [].length key.toNat + 1)'
sha256sum -c --quiet "$out/support.sha256"
inputs
