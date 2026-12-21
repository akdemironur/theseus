#!/usr/bin/env bash
# Inspect the five independent groups produced by replay.sh.
set -euo pipefail
root=${1:?expected specification output directory}
: "${LEAN_PATH:?run through lake env}"
export LEAN_NUM_THREADS=1
cmp tests/framework/specification/status.expected "$root/status.jsonl"
cmp "$root/original/DebitProgram.lean" "$root/contract/DebitProgram.lean"
audit=$(mktemp -d "$root/inspection.XXXXXXXX")
echo "$audit"
mkdir -p "$audit/tests/framework"
cp "$root/common/tests/framework/KernelDeps.olean" "$audit/tests/framework/"
export LEAN_PATH="$audit:$root/common:$LEAN_PATH"
for m in AuditModules AuditParts; do
  mod="tests/framework/$m"
  lean -j1 -R . -o "$audit/$mod.olean" "$mod.lean"
done
inspect() (
  local arm=$1 need=$2 extra=$3 name sep=
  shift 3
  local work="$audit/$arm"
  mkdir "$work"
  export LEAN_PATH="$work:$root/$arm:$LEAN_PATH"
  {
    echo 'import tests.framework.AuditParts'
    for name in "$@" $extra; do echo "import $name"; done
    echo 'open Lean Theseus.Tests'
    echo 'set_option maxHeartbeats 10000000 in'
    echo 'run_cmd Lean.Elab.Command.liftCoreM do'
    printf '  checkParts (← getEnv) ['
    for name in "$@"; do
      printf '%s`%s' "$sep" "$name"
      sep=,
    done
    printf '] [] [%s]\n' "$need"
  } > "$work/Payload.lean"
  lean -j1 -R "$work" -o "$work/Payload.olean" "$work/Payload.lean" > "$work/coverage.log"
  for name in "$@" $extra Payload; do
    echo "replaying $name"
  done | LC_ALL=C sort > "$work/expected"
  leanchecker -v "$@" $extra Payload > "$work/actual" 2>&1
  LC_ALL=C sort "$work/actual" | diff -u "$work/expected" -
)
debit=(DebitContract DebitProgram DebitSource)
inspect original '``Debit.fixed,``Debit.positive,``Debit.deadBranch,``Debit.tooWeak,``Debit.excludedFive,``Debit.contradiction' \
  DebitAudit Theseus.Framework.SpecCheck Theseus.Framework.SpecCheckMode Theseus.Framework.SpecCheckBranch \
  "${debit[@]}" DebitOne DebitBody DebitQuestions DebitGood DebitControls
inspect contract '``Debit.changedPost,``Debit.badSpecification,``Debit.distinguished' '' \
  "${debit[@]}" DebitOne DebitContractEdit
inspect body '``Debit.changedCode,``Debit.badImplementation,``Debit.violatesIntent' '' \
  "${debit[@]}" DebitBodyEdit
inspect equivalent '``Debit.sameObservations,``Debit.survived,``Debit.main' \
  EquivalentAudit "${debit[@]}" DebitEquivalent DebitOne DebitSurvival
inspect ownership '``TransferCheck.missesLeak,``TransferCheck.released,``TransferCheck.wrongInventory' \
  UniqueAudit UniqueContract UniqueWitness
