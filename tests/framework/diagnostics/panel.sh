#!/usr/bin/env bash
# Focused development checks. All program and project support comes from
# the caller's pinned Lake build and named input directories.
set -euo pipefail
if [[ ${1:-} == --check && $# == 2 ]]; then
  d=$2
  app=verification/deterministic/applications
  python3 -IB "$app/test_diagnostics.py" "$d/logs"
  python3 -IB "$app/diagnostic_parents.py" "$d" --controls
  exit
fi
plan=0
if [[ ${1:-} == --plan ]]; then plan=1; shift; fi
if [[ $# != 3 ]]; then
  echo "usage: $0 [--plan] INVOKE_ROOT SUPPORT_PATH NEW_OUTPUT | --check OUTPUT" >&2
  exit 2
fi
inv=$1
support=$2
d=$3
src=tests/framework/diagnostics
tool=.lake/build/bin/theseus
[[ -x $tool && $d == /* && ! -e $d && ! -L $d && -d $(dirname "$d") ]]
[[ $(realpath -m "$d") == "$d" && "$d/" != "$PWD/"* && "$d" != *:* ]]
[[ $inv == /* && -d $inv/tests/framework/invoke ]]
[[ $support != *::* && $support != :* && $support != *: ]]
IFS=: read -ra roots <<< "$support"
for root in "${roots[@]}"; do [[ $root == /* && -d $root ]]; done
for name in TreeLibrary EraseInput CombinedBindings; do
  found=0
  for root in "${roots[@]}"; do
    if [[ -f $root/$name.olean ]]; then found=1; break; fi
  done
  if [[ $found == 0 ]]; then echo "missing $name.olean" >&2; exit 1; fi
done
models=(Award Erase CircularView Queue PointerView Unique)
for model in "${models[@]}"; do [[ -f $inv/tests/framework/invoke/$model.olean ]]; done
modules=(AwardSite EraseSite ReverseSite QueueSite GrowthSite UniqueSite TreeSite
         FailedBody Search Fifo CombinedSite MovedSite)
for m in Probe Site "${modules[@]}" DiagnosticAudit; do [[ -f $src/$m.lean ]]; done
args=(tests.framework.diagnostics.Probe tests.framework.diagnostics.Site Moved
      "${modules[@]}" DiagnosticAudit)
if ((plan)); then printf '%s\n' "${args[@]}"; exit; fi
export LEAN_NUM_THREADS=1 LEAN_PATH="$d:$support"
mkdir "$d"
mkdir -p "$d/tests/framework/diagnostics" "$d/tests/framework/invoke" "$d/logs"
for model in "${models[@]}"; do
  cp "$inv/tests/framework/invoke/$model.olean" "$d/tests/framework/invoke/"
done
sha256sum "$src"/*.lean "$src/moved.hpp" "$tool" "$d"/tests/framework/invoke/*.olean > "$d/inputs.sha256"
lake env printenv LEAN_PATH > "$d/search"
lean=(lake env lean -j1)
for step in --write ""; do
  "$tool" import "$src/moved.hpp" "$d/Moved.lean" --name Theseus.Tests.Diagnostics.shifted \
    --library --declarations ${step:+"$step"}
done
"${lean[@]}" -R "$d" -o "$d/Moved.olean" "$d/Moved.lean" > "$d/Moved.log"
"${lean[@]}" -R . -o "$d/tests/framework/KernelDeps.olean" tests/framework/KernelDeps.lean
for m in Probe Site; do
  "${lean[@]}" -R . -o "$d/$src/$m.olean" "$src/$m.lean" > "$d/$m.log"
done
for m in "${modules[@]}"; do
  "${lean[@]}" -R "$src" -o "$d/$m.olean" "$src/$m.lean" > "$d/logs/$m.log"
done
"${lean[@]}" -R "$src" -o "$d/DiagnosticAudit.olean" "$src/DiagnosticAudit.lean" > "$d/parents.log"
lake env leanchecker -v "${args[@]}" > "$d/focus.log" 2>&1
sha256sum --quiet -c "$d/inputs.sha256"
bash "$0" --check "$d" > "$d/review.log"
