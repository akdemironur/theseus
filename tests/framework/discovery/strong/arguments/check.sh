#!/usr/bin/env bash
# From the repository root with the two public modules built.
set -euo pipefail
export LEAN_NUM_THREADS=1 LEAN_ABORT_ON_PANIC=1 LC_ALL=C.UTF-8
src=$PWD/tests/framework/discovery/strong
here=$src/arguments
out=${1:?supply an unused output directory}
cli=$(realpath "${THESEUS:-.lake/build/bin/theseus}")
base=${LEAN_PATH:?use lake env bash}
# Select the project's pinned toolchain before entering any external case.
prefix=$(lean --print-prefix)
export PATH="$prefix/bin:$PATH"
mkdir "$out"
out=$(cd "$out" && pwd -P)
export LEAN_PATH="$out:$base"

inputs() {
  sha256sum -c --quiet "$src/../inference.sha256" "$src/sources.sha256" "$here/sources.sha256"
}
build() {
  local root=$1 mod=$2
  shift 2
  lean -j1 -DElab.async=false -R "$root" "$@" -o "$out/$mod.olean" "$root/$mod.lean" > "$out/$mod.log" ||
    { tail -40 "$out/$mod.log" >&2; return 1; }
  if grep -Eq 'error:|warning:|PANIC|sorryAx' "$out/$mod.log"; then return 1; fi
}
translate() {
  "$cli" import scalars.cpp ScalarInputs.lean --name Sample.program --write
  "$cli" import scalars.cpp ScalarInputs.lean --name Sample.program
}
inputs
cp "$here/sources.sha256" "$src/../inference.sha256" "$here/scalars.cpp" "$out/"
(cd "$out" && translate)
cmp "$out/scalars.cpp" "$here/scalars.cpp"
build "$out" ScalarInputs
mkdir -p "$out/tests/framework"
for mod in KernelDeps AuditModules AuditParts PackageScope; do
  build . "tests/framework/$mod"
done
core=(StrongLoop StrongCall StrongSteps StrongRender StrongDiscover)
for mod in "${core[@]}"; do build "$src" "$mod"; done
sha256sum "$out"/{Strong*,ScalarInputs}.olean > "$out/engine.sha256"
for mod in Window Offset; do
  sha256sum -c --quiet "$out/engine.sha256"
  build "$here" "$mod" -Dtrace.Theseus.discovery.search=true -Dtrace.Theseus.discovery.emit=true
  grep -F "'Args.$mod.correct' depends on axioms: [propext, Classical.choice, Quot.sound]" "$out/$mod.log"
  grep -F '[Theseus.discovery.search] scalar replay 1/' "$out/$mod.log"
done
grep -F 'keep ((-1) * length + (-1) * argument + v0 + v1) ≤ 0' "$out/Offset.log"
for mod in WindowClient ArgumentAudit RoleChecks BoundChecks; do build "$here" "$mod"; done
grep -Fx 'checked indexed frame, all expression orders and both empty calls' "$out/ArgumentAudit.log"
modules=(Theseus.Framework.{ScalarPack,MutableFlow,MutableInfer,DiscoverSpace,DiscoverQuery,DiscoverRender,DiscoverSearch}
         "${core[@]}" ScalarInputs Window Offset WindowClient ArgumentAudit RoleChecks BoundChecks)
leanchecker -v "${modules[@]}" > "$out/replay"
printf 'replaying %s\n' "${modules[@]}" | sort | cmp - <(sort "$out/replay")

# Reject new sources and specifications at their intended obligations.
# Altered C++ is only imported and never executed.
reject() (
  local name=$1 app=$2 ext=$3 before=$4 after=$5
  shift 5
  mkdir "$out/$name"
  cd "$out/$name"
  sed '/^#print/d' "$here/$app.lean" > Original.lean
  export LEAN_PATH="$PWD:$LEAN_PATH"
  local input=Original.lean changed=Reject.lean
  if [[ $ext == cpp ]]; then
    input="$here/scalars.cpp"
    changed=scalars.cpp
    cp Original.lean Reject.lean
  fi
  test "$(grep -Fc "$before" "$input")" = 1
  awk -v a="$before" -v b="$after" '
    { i = index($0,a)
      if (i) $0=substr($0,1,i-1) b substr($0,i+length(a))
      print
    }' "$input" > "$changed"
  if [[ $ext == cpp ]]; then
    translate
    lean -j1 -DElab.async=false -R . -o ScalarInputs.olean ScalarInputs.lean
  fi
  local rc=0
  lean -j1 -DElab.async=false -R . Reject.lean > log 2> err || rc=$?
  [[ $rc == 1 && ! -s err ]]
  if grep -Eq 'PANIC|warning:|sorryAx|timed out|heartbeat' log; then return 1; fi
  grep -E 'error|^case |^⊢' log > actual
  printf '%s\n' "$@" | cmp - actual
  echo "rejected $name"
)
at='Reject.lean:5:0: error:'
unsolved="$at unsolved goals"
same='case rest.rest.exit.same'
reject swapped Window lean 'x 0 ≤ y ∧ y < x 1' 'x 1 ≤ y ∧ y < x 0' "$unsolved" "$same" \
  '⊢ ↑s.snd.snd = ↑(List.countP (fun y => decide (key 1 ≤ y ∧ y < key 0)) xs)'
reject threshold Window cpp 'items[i] < high' 'items[i] <= high' "$unsolved" "$same" \
  '⊢ ↑s.snd.snd = ↑(List.countP (fun y => decide (key 0 ≤ y ∧ y < key 1)) xs)'
bound="$at "'Tactic `cpp_discover_scalar` failed: unproved signed arithmetic bound before successor'
room=("$bound" 'case room' '⊢ Fits (s.snd.snd + 1)')
reject overflow Offset lean ' ∧ x 0 + xs.length ≤ 2147483647' '' "${room[@]}" "${room[@]}" \
  "$unsolved" "$same" '⊢ s.snd.snd = key 0 + ↑(List.countP (fun y => decide (y < key 1 ∨ key 2 ≤ y)) xs)' \
  'case rest.rest.exit.fits.right' '⊢ s.snd.snd ≤ 2147483647'
reject no-step Window cpp '    ++i;' '    i = i;' \
  "$at scalar discovery failed: no strict decrease found within 522 natural and 0² paired candidates"
reject ambiguous Window cpp 'i < length' 'i < length + high' \
  "$at scalar discovery analysis failed: expected a unique length argument in the loop comparison"
sha256sum -c --quiet "$out/engine.sha256"
inputs
echo 'two scalar providers, five rejections and nineteen named modules checked'
