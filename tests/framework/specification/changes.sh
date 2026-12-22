#!/usr/bin/env bash
# Extend a project with the shared ownership derivations already on LEAN_PATH.
set -euo pipefail
suite=tests/framework/specification
cli=.lake/build/bin/theseus
out=$1
[[ "$out" = /* && "$out" != *:* ]]
mkdir "$out"
export LEAN_NUM_THREADS=1
export LEAN_PATH="$out:${LEAN_PATH:?provide OwnedCorrect, OwnedTotal and KernelDeps}"

compile_spec_module() {
  local source=$1 name=$2
  lean -j1 -DElab.async=false -R "$source" -o "$out/$name.olean" "$source/$name.lean" |
    tee "$out/$name.log"
}

import_spec_client() {
  local input=$1 name=$2 decl=$3
  local args=(import "$suite/$input.cpp" "$out/$name.lean" --name "$decl"
              --link examples/library/unique_int.hpp --include examples/library)
  "$cli" "${args[@]}" --write
  "$cli" "${args[@]}"
  compile_spec_module "$out" "$name"
}

compile_spec_module "$suite" UniqueBehavior
import_spec_client drop DropProgram TransferCheck.Dropped.program
compile_spec_module "$suite" UniqueBodyEdit
import_spec_client take TakeProgram TransferCheck.Readopted.program
compile_spec_module "$suite" UniqueEquivalent
cat "$out/UniqueBodyEdit.log" "$out/UniqueEquivalent.log" > "$out/changes.jsonl"
cmp "$suite/changes.expected" "$out/changes.jsonl"
compile_spec_module "$suite" UniqueChangesAudit
names=(DropProgram TakeProgram UniqueBehavior UniqueBodyEdit UniqueEquivalent UniqueChangesAudit)
leanchecker -v "${names[@]}" > "$out/replay" 2>&1
printf 'replaying %s\n' "${names[@]}" | LC_ALL=C sort > "$out/expected"
LC_ALL=C sort "$out/replay" | cmp - "$out/expected"
