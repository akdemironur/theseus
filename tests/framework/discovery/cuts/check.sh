#!/usr/bin/env bash
# Run in lake env from the repository root after building the discovery library.
set -euo pipefail
export LEAN_NUM_THREADS=1 LEAN_ABORT_ON_PANIC=1 LC_ALL=C.UTF-8
src=$PWD/tests/framework/discovery
here=$src/cuts
out=${1:?supply an unused output directory}
cli=$(realpath "${THESEUS:-.lake/build/bin/theseus}")
prefix=$(lean --print-prefix)
export PATH="$prefix/bin:$PATH"
mkdir "$out"
out=$(cd "$out" && pwd -P)
export LEAN_PATH="$out:${LEAN_PATH:?use lake env bash}"
inputs() {
  sha256sum -c --quiet "$here/sources.sha256" "$src/inference.sha256" "$src/regions/engine.sha256"
}
build() {
  local root=$1 mod=$2
  shift 2
  lean -j1 -DElab.async=false -R "$root" "$@" -o "$out/$mod.olean" "$root/$mod.lean" > "$out/$mod.log" ||
    { tail -40 "$out/$mod.log" >&2; return 1; }
  if grep -Eq 'error:|warning:|PANIC|sorryAx' "$out/$mod.log"; then return 1; fi
}
inputs
lake build Theseus.Framework.RegionDiscover
cp "$here/shift.cpp" "$out"
(cd "$out"
 "$cli" import shift.cpp ShiftProgram.lean --name Shift.program --write
 "$cli" import shift.cpp ShiftProgram.lean --name Shift.program)
cmp "$out/shift.cpp" "$here/shift.cpp"
(cd "$src/../scalar" && "$cli" import search.cpp Program.lean --name Demo.program)
build "$out" ShiftProgram
build "$src/../scalar" Program
mkdir -p "$out/tests/framework"
for mod in KernelDeps AuditModules AuditParts PackageScope; do build . "tests/framework/$mod"; done
build "$src" DiscoveryAudit
build "$here" CutBinding
strong=(StrongCall StrongLoop StrongSteps StrongRender StrongDiscover)
region=(Theseus.Framework.Region{Origins,Zones,Transfer,Project,Slices,Normalize,Discover})
for mod in "${strong[@]}"; do build "$src/strong" "$mod"; done
sha256sum .lake/build/lib/lean/Theseus/Framework/Region{Origins,Zones,Transfer,Project,Slices,Normalize,Discover}.olean "$out"/*.olean "$out"/tests/framework/*.olean > "$out/support.sha256"
for mod in Threshold CutReturn RegionCut; do
  sha256sum -c --quiet "$out/support.sha256"
  build "$here" "$mod" -Dtrace.Theseus.discovery.search=true -Dtrace.Theseus.discovery.emit=true
  grep -F 'depends on axioms: [propext, Classical.choice, Quot.sound]' "$out/$mod.log"
done
for line in 'edge 0 on path 0 requires descent' 'edge 1 on path 0 inconsistent' \
            'edge 2 on path 1 requires descent' 'edge 3 on path 1 inconsistent' \
            'no strict descent on edges [0, 2] for (v0)' 'natural rank ((-1) * v0 + v1)'; do
  grep -F "$line" "$out/Threshold.log"
done
build "$here" OrderedAudit
grep -Fx 'checked three independent ordered observations' "$out/OrderedAudit.log"
modules=(Theseus.Framework.{DiscoverCut,DiscoverQuery,DiscoverSearch,DiscoverPost,DiscoverRender,DiscoverPaths,DiscoverRegion,DiscoverObserve,Discover}
         "${strong[@]}" "${region[@]}" Program ShiftProgram CutBinding CutReturn RegionCut Threshold DiscoveryAudit OrderedAudit)
leanchecker -v "${modules[@]}" > "$out/replay"
printf 'replaying %s\n' "${modules[@]}" | sort | cmp - <(sort "$out/replay")

# Each change must fail at the indicated obligation.
reject() {
  local name=$1 before=$2 after=$3 cause=$4 detail=$5
  sed -e '/^#print/d' -e "s/$before/$after/" "$here/Threshold.lean" > "$out/$name.lean"
  local rc=0
  lean -j1 -DElab.async=false -R "$out" "$out/$name.lean" > "$out/$name.log" 2> "$out/$name.err" || rc=$?
  if [[ $rc != 1 || -s "$out/$name.err" ]]; then
    echo "unexpected compiler result for $name, exit $rc" >&2
    cat "$out/$name.err" >&2
    return 1
  fi
  test "$(grep -c ': error:' "$out/$name.log")" = 1
  if grep -Eq 'PANIC|sorryAx|error\(' "$out/$name.log"; then return 1; fi
  grep -F "$name.lean:5:0: error: $cause" "$out/$name.log"
  grep -Fx "$detail" "$out/$name.log"
}
reject Overflow ' ∧ x 0 + x 1 ≤ 2147483647' '' 'unsolved goals' '⊢ Fits (key 0 + key 1)'
reject Unordered ' ∧ xs\.Pairwise (· ≤ ·)' '' 'Tactic `assumption` failed' '⊢ List.Pairwise (fun x1 x2 => x1 ≤ x2) xs'
reject Strict 'x 0 + x 1 ≤ y' 'x 0 + x 1 < y' 'omega could not prove the goal' ' b := ↑(observation xs key)'
sha256sum -c --quiet "$out/support.sha256"
inputs
