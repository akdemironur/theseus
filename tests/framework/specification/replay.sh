#!/usr/bin/env bash
# From the project root with the local dependencies in LEAN_PATH.
set -euo pipefail
suite=tests/framework/specification
cli=.lake/build/bin/theseus
root=$(mktemp -d "${TMPDIR:-/tmp}/theseus-spec.XXXXXXXX")
printf 'Specification evidence in %s\n' "$root"
common="$root/common"
mkdir -p "$common/tests/framework"
export TMPDIR="$common"
shared="$common:${LEAN_PATH:?run through lake env}"
LEAN_PATH="$shared" lean -j1 -R . -o "$common/tests/framework/KernelDeps.olean" tests/framework/KernelDeps.lean
LEAN_PATH="$shared" lean -j1 -R "$suite" -o "$common/DebitContract.olean" "$suite/DebitContract.lean"

compile_examples() {
  local module
  for module in "$@"; do
    lean -j1 -R "$suite" -o "$work/$module.olean" "$suite/$module.lean" |
      tee "$work/$module.log" | tee -a "$root/status.jsonl"
  done
}

# Each program has the same Lean module and declaration names. Only one
# such module is visible in each process. Rebuild each caller in that arm.
debit_arm() (
  local work="$root/$1" input="$suite/$2.cpp"
  shift 2
  mkdir "$work"
  export TMPDIR="$work" LEAN_PATH="$work:$shared"
  local args=(import "$input" "$work/DebitProgram.lean" --name Debit.program)
  "$cli" "${args[@]}" --write
  "$cli" "${args[@]}"
  lean -j1 -R "$work" -o "$work/DebitProgram.olean" "$work/DebitProgram.lean"
  compile_examples DebitSource "$@"
)

debit_arm original debit DebitBody DebitQuestions DebitOne DebitGood DebitControls DebitAudit
debit_arm contract debit DebitOne DebitContractEdit
cmp "$root/original/DebitProgram.lean" "$root/contract/DebitProgram.lean"
debit_arm body three DebitBodyEdit
debit_arm equivalent equal DebitEquivalent DebitOne DebitSurvival EquivalentAudit

work="$root/ownership"
mkdir "$work"
export TMPDIR="$work" LEAN_PATH="$work:$shared"
"$cli" import examples/library/unique_a.cpp Theseus/Library/Unique/ProgramA.lean \
  --name Theseus.Library.Unique.programA --link examples/library/unique_int.hpp
compile_examples UniqueContract UniqueWitness UniqueAudit
diff -u "$suite/status.expected" "$root/status.jsonl"
