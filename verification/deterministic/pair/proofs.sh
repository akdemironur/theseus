#!/usr/bin/env bash
# Focused development checks. The native inputs and engine are already built.
set -euo pipefail
if [[ $# != 2 || $1 != /* || $2 != /* || -e $2 ]]; then
  echo "usage: bash verification/deterministic/pair/proofs.sh /abs/pair /abs/new-proof-output" >&2
  exit 2
fi
pair=$1
out=$2
python3 -I -B verification/deterministic/pair/generate.py check "$pair"
mkdir "$out"
mkdir -p "$out/objects/tests/framework" "$out/logs"
export LEAN_NUM_THREADS=1
export LEAN_PATH="$out/objects:$pair/oleans"
engine=(Binding Transport TransportMemory Shift TransportRegion TransportBody ShiftLink)
cases=(AccumulatorPublic Accumulator OwnerDestroy Binding Shift Transport
  TransportSource TransportWitness AdvanceRegion DestroyRegion Transported LinkedShift TransportDeps)
modules=()
for source in "${engine[@]}"; do
  modules+=("Theseus.Framework.$source")
  sha256sum "Theseus/Framework/$source.lean" ".lake/build/lib/lean/Theseus/Framework/$source.olean"
done >"$out/engine.sha256"

function lean_consumer {
  local module=$1
  local path=$2
  local obj=$3
  shift 3
  sha256sum "$path" >> "$out/consumers.sha256"
  /usr/bin/time -v -o "$out/logs/$module.time" lake env lean -j1 "$@" \
    -o "$out/objects/$obj.olean" "$path" >"$out/logs/$module.log" 2>&1 || {
      cat "$out/logs/$module.log" >&2
      return 1
    }
  sha256sum "$out/objects/$obj.olean" >> "$out/objects.sha256"
  modules+=("$module")
}

lean_consumer tests.framework.KernelDeps tests/framework/KernelDeps.lean tests/framework/KernelDeps
for source in "${cases[@]}"; do
  lean_consumer "$source" "tests/framework/$source.lean" "$source" -R tests/framework
done
if grep -hE 'sorry|warning:|error:' "$out"/logs/*.log; then exit 1; fi
grep -h 'depends on axioms:' "$out"/logs/*.log > "$out/axioms"
if grep -vF 'depends on axioms: [propext, Classical.choice, Quot.sound]' "$out/axioms"; then
  exit 1
fi

for input in "$pair"/oleans/*.olean; do
  modules+=("$(basename "$input" .olean)")
done
printf 'replaying %s\n' "${modules[@]}" | LC_ALL=C sort > "$out/expected"
test "$(uniq "$out/expected" | wc -l)" = "${#modules[@]}"
/usr/bin/time -v -o "$out/kernel.time" lake env leanchecker -v "${modules[@]}" \
  > "$out/kernel.log" 2>&1 || { tail -20 "$out/kernel.log" >&2; exit 1; }
LC_ALL=C sort "$out/kernel.log" | cmp "$out/expected" -
sha256sum --quiet -c "$out/engine.sha256" "$out/consumers.sha256" "$out/objects.sha256"
python3 -I -B verification/deterministic/pair/generate.py check "$pair"
wc -l "$out/axioms" "$out/kernel.log"
