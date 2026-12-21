#!/usr/bin/env bash
# Use the installed Theseus CLI, Lean and prebuilt framework dependencies.
set -euo pipefail
export LEAN_NUM_THREADS=1
src=tests/framework/finite
tool=.lake/build/bin/theseus
dest=${1:?supply a new absolute output directory}
[[ "$dest" == /* ]] || exit 2
mkdir "$dest"
mkdir -p "$dest/tests/framework"
export LEAN_PATH="$dest${LEAN_PATH:+:$LEAN_PATH}"

for pass in --write ''; do
  "$tool" import "$src/stack.hpp" "$dest/StackHeader.lean" --name BitStack.header --library --declarations $pass
  "$tool" import "$src/client.cpp" "$dest/StackProgram.lean" --name BitStack.program --link "$src/stack.hpp" --declarations $pass
done
engine=(Finite FiniteAPI FiniteSequence FiniteClient FiniteMode FiniteLink FiniteWitness)
names=()
for m in "${engine[@]}"; do
  f="Theseus/Framework/$m"
  lake env lean -j1 -R . -o ".lake/build/lib/lean/$f.olean" "$f.lean"
  names+=("Theseus.Framework.$m")
done
for m in KernelDeps AuditModules AuditParts; do
  f="tests/framework/$m"
  lake env lean -j1 -R . -o "$dest/$f.olean" "$f.lean"
done
for m in StackHeader StackProgram StackModel StackClient StackProvider StackWitness StackLink StackControls StackAudit; do
  root="$src"
  case "$m" in StackHeader|StackProgram) root="$dest" ;; esac
  lake env lean -j1 -R "$root" -o "$dest/$m.olean" "$root/$m.lean" | tee "$dest/$m.log"
  names+=("$m")
done
test "$(grep -cE "^'[^']+' (depends on axioms|does not depend on any axioms)" "$dest/StackAudit.log")" = 12
printf 'replaying %s\n' "${names[@]}" | LC_ALL=C sort > "$dest/expected"
lake env leanchecker -v "${names[@]}" > "$dest/replay.log" 2>&1
LC_ALL=C sort "$dest/replay.log" | diff -u "$dest/expected" -
