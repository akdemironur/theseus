#!/usr/bin/env bash
# Reproduce the published Dart walkthrough with an installed SDK.
set -euo pipefail
sdk=$(realpath "${1:?pass the installed SDK directory}")
test -x "$sdk/bin/theseus"
work=$(mktemp -d)
trap 'rm -rf -- "$work"' EXIT
python3 tests/terminal/dart_example.py --extract "$work/steps"
steps="$work/steps"
unzip -q site/dart.zip -d "$work/app"
cd "$work/app"

run_step() {
  env -i HOME="$HOME" PATH="$sdk/bin:$PATH" bash -euo pipefail "$steps/$1"
}

# The executable displays the same seven inputs before and after the edit.
check_examples() {
  printf '%s\n' "0 -> $1" '1 -> true' '2 -> true' '3 -> false' '4 -> true' \
    '2147483648 -> true' '4294967295 -> false' > "$work/expected"
  grep -E '^[0-9]+ -> ' "$work/log" | diff -u "$work/expected" -
}

run_step build | tee "$work/log"
check_examples true
run_step select
target=verification/power
header=platform/utils.h
jq -e --arg app "$PWD" '
  .file == ($app + "/platform/utils.h") and .line == 32 and
  .signature == "dart::Utils::IsPowerOfTwo<unsigned int>(unsigned int)" and
  .build.entry.file == ($app + "/main.cpp") and
  .build.entry.database == ($app + "/build/compile_commands.json")
' "$target/source.json"

grep -q THESEUS_DRAFT "$target/Spec.lean"
cat "$steps/spec" > "$target/Spec.lean"
run_step lock
jq -e --rawfile spec "$steps/spec" '.spec == $spec' "$target/contract.lock.json"
sha256sum "$target/Proof.lean" > "$work/draft.sha256"
run_step session < "$steps/questions" > "$work/session.jsonl"
jq -se '
  map(.status) == ["open","open","proved","proved","refuted","closed"] and
  (.[0].goals | map(.target)) == ["∀ (x : Nat), x < 2 ^ 32 → observed program x = some (expected x)"] and
  (.[1].steps[0].step | endswith("intro x bound")) and
  (.[1].goals | map(.target)) == ["observed program x = some (expected x)"] and
  (.[1].goals[0].locals | map(.name) | .[-2:]) == ["x","bound"] and
  (.[2:5] | map(.question)) == ["expected 0 = false", "observed program 0 = some true",
    "observed program 0 = some (expected 0)"]
' "$work/session.jsonl"
sha256sum -c "$work/draft.sha256"

# Request structured output from the same verify and replay commands.
diff -u <(printf '%s\n' 'theseus verify --target power' 'theseus replay --target power') "$steps/after"
for stage in before after; do
  sed 's/$/ --json/' "$steps/$stage" > "$steps/$stage-json"
done
cat "$steps/proof" > "$target/Proof.lean"
sha256sum "$target"/{Spec,Proof}.lean > "$work/unchanged.sha256"
status=0
run_step before-json > "$work/before" || status=$?
if [[ $status != 2 ]] || ! jq -e '
    .status == "open" and (.diagnostics | length) == 1 and
    (.diagnostics[0] | .fileName == "Proof.lean" and .kind == "Tactic.unsolvedGoals" and
      .data == "unsolved goals\ncase pos\nbound : 0 < 2 ^ 32\n⊢ observed program 0 = some (expected 0)")
  ' "$work/before"; then
  cat "$work/before" >&2
  exit 1
fi

# Replace exactly line 33 and check the full header against Dart's fixed revision.
sed -i -e "33r $steps/fix" -e '33d' "$header"
echo "1c5b53ba87a32470ea189aed12dfc481fafe13ba879442236c5452c0a7a9b1b3  $header" | sha256sum -c -
run_step refresh | tee "$work/log"
check_examples false
sha256sum -c "$work/unchanged.sha256"
run_step after-json | jq -se '
  length == 2 and all(.[];
    .status == "verified" and .theorem == "App.result : App.Claim App.program" and
    .replayed == ["Imported","Spec","Proof","TerminalAudit"])
'
