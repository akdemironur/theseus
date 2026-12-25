#!/usr/bin/env bash
# Run with the public project modules built, from the repository root.
set -euo pipefail
export LEAN_NUM_THREADS=1 LEAN_ABORT_ON_PANIC=1 LC_ALL=C.UTF-8
root=$PWD
src=tests/framework/plan
here=$src/returned
out=${1:?pass an unused output directory}
mkdir "$out"
out=$(cd "$out" && pwd -P)
cli=$(realpath "${THESEUS:-.lake/build/bin/theseus}")
base=${LEAN_PATH:?use lake env bash}
header=examples/library/unique_int.hpp
engine=(Theseus.Framework.DischargePlan Theseus.Framework.Automatic.{Finish,Nested,Inside}
        Theseus.Applications.OwnerInside)

compile() {
  local dest=$1 from=$2 unit=$3
  LEAN_PATH="$4:$base" lean -j1 -DElab.async=false -R "$from" -o "$dest/$unit.olean" \
    "$from/$unit.lean" > "$dest/$unit.log"
  if grep -Eq 'warning:|sorryAx|PANIC' "$dest/$unit.log"; then
    cat "$dest/$unit.log" >&2
    return 1
  fi
}

check_modules() {
  local dest=$1 path=$2
  shift 2
  LEAN_PATH="$path:$base" leanchecker -v "$@" > "$dest"
  printf 'replaying %s\n' "$@" | sort | cmp - <(sort "$dest")
}

# Keep the displayed proof independent of the compiled caller.
copy_plan() {
  local log=$1 original=$2 file=$3 count=$4
  test "$(grep -c '^| \[0, ' "$log")" -eq "$count"
  grep -qF "| [0] $count " "$log"
  if grep -Eq '✝|by_hand' "$log"; then return 1; fi
  awk -v trace="$log" '
    /^  cpp_observe_move against/ {
      while ((getline line < trace) > 0) {
        if (line ~ /^.Campaign\./) break
        print "  " line
      }
      close(trace)
      n++
      next
    }
    {print}
    END {if (n != 1) exit 1}
  ' "$original" > "$file"
}

mkdir -p "$out/helpers/tests/framework" "$out/synthetic"
lean -j1 -DElab.async=false -R . -o "$out/helpers/tests/framework/KernelDeps.olean" \
  tests/framework/KernelDeps.lean
for m in DischargeTests DischargeBoundary; do
  compile "$out/synthetic" "$here" "$m" "$out/synthetic"
done
check_modules "$out/synthetic/replay" "$out/synthetic" DischargeTests DischargeBoundary

run_case() {
  local p="$out/$1" cpp=$2 client=$3 count=$4
  shift 4
  local fm=$p/fixture rules=$p/rules open=$p/open printed=$p/printed link=$p/link
  local control=$p/control witness=$p/witness audit=$p/audit
  local m
  mkdir -p "$fm/examples/library" "$rules" "$open" "$printed" "$link" "$control" "$witness" "$audit"
  cp "$header" "$fm/$header"
  cp "$cpp" "$fm/case.cpp"
  (
    cd "$fm"
    "$cli" import case.cpp Program.lean --name Campaign.program --link "$header" "$@" --write
    "$cli" import case.cpp Program.lean --name Campaign.program --link "$header" "$@"
    cmp case.cpp "$root/$cpp"
    cmp "$header" "$root/$header"
  )
  compile "$fm" "$fm" Program "$fm"
  local public="$fm:$rules"
  local -a modules=(Program JoinGate MixOwnerMethod MixOwnerCertificate ReturnRead GuardedPlan)
  for m in JoinGate MixOwnerMethod MixOwnerCertificate; do compile "$rules" "$src" "$m" "$public"; done
  for m in ReturnRead GuardedPlan; do compile "$rules" "$here" "$m" "$public"; done
  compile "$open" "$here" "$client" "$public"
  copy_plan "$open/$client.log" "$here/$client.lean" "$printed/${client}Printed.lean" "$count"
  compile "$printed" "$printed" "${client}Printed" "$public"
  check_modules "$printed/replay" "$printed:$public" "${client}Printed"
  local installed="$link:$open:$public"
  local joint="$audit:$control:$witness:$installed:$out/helpers"
  modules+=("$client" tests.framework.KernelDeps)
  if [[ "$client" == ReturnOpen ]]; then
    compile "$control" "$src" MixOwnerControls "$public"
    compile "$control" "$here" ReturnControl "$open:$public:$control"
    compile "$link" "$here" ReturnLink "$open:$public"
    compile "$witness" "$here" ReturnWitness "$fm"
    compile "$audit" "$here" ReturnAudit "$joint"
    modules+=(MixOwnerControls ReturnControl ReturnLink ReturnWitness ReturnAudit)
    grep -Fx 'case.cpp:7:56 starts at 14, spends 1, hands both owners to cleanup costing 2' "$audit/ReturnAudit.log"
  else
    compile "$control" "$src" MixOwnerAll "$public"
    for m in JoinOwner JoinOwnerLink JoinOwnerWitness; do compile "$link" "$src" "$m" "$public:$link"; done
    compile "$audit" "$here" LiteralAudit "$joint"
    modules+=(MixOwnerAll JoinOwner JoinOwnerLink JoinOwnerWitness LiteralAudit)
  fi
  check_modules "$audit/replay" "$joint" "${engine[@]}" "${modules[@]}"
  printf '%s passed with %s checked splits\n' "$client" "$count"
}

run_case read "$here/guarded_read.cpp" ReturnOpen 4
run_case literal tests/framework/guarded_move.cpp ReturnLiteral 3 --declarations
