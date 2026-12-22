#!/usr/bin/env bash
# From the repository root with the prepared public AB and standalone B directories.
set -euo pipefail
unset LEAN_SRC_PATH LEAN_PATH THESEUS_INVOKE_EXPORT
export LEAN_NUM_THREADS=1 LEAN_ABORT_ON_PANIC=1 LC_ALL=C.UTF-8
out=$1
pair=$(realpath -e "$2")
owner=$(realpath -e "$3")
lib=$(realpath -e "${4:-.lake/build/lib/lean}")
[[ $# -le 4 && $out == /* && "$PWD$out$pair$owner$lib" != *:* ]]
iv=tests/framework/invoke
src=$iv/search
base=Theseus/Framework/ClientSearch
client=$iv/ScopeCombined
link=$iv/InstallScopeCombined
deps="$PWD/.lake/packages"
ext="$deps/Qq/.lake/build/lib/lean:$deps/batteries/.lake/build/lib/lean:$deps/iris/Iris/.lake/build/lib/lean:$(lean --print-prefix)/lib/lean"
mkdir "$out"
log=$out/log
open=$out/open
late=$out/linked
stage=$out/src
mkdir -p "$log" "$stage/$iv" "$open/$iv" "$late/$iv/isolated"
sha256sum -c --quiet --strict "$iv/active/combined-sdk.sha256"
(cd "$pair/open"; sha256sum -c --quiet --strict "$pair/objects")
echo "fa3870dc7d149d82178f18f767e2e6fe7b16fe12c1111b462d15bf19a8e07e1c  $pair/open-names" | sha256sum -c --quiet -
echo "debabae5f845002a6d78e2b0094bfdc9a895ad062711c9560bd1da4a919bc330  $pair/linked-names" | sha256sum -c --quiet -

run() {
  local f=$log/$1
  shift
  printf 'LEAN_PATH=%q ' "$LEAN_PATH" > "$f.cmd"
  printf '%q ' "$@" >> "$f.cmd"
  printf '\n' >> "$f.cmd"
  /usr/bin/time -o "$f.time" -f 'elapsed=%e user=%U system=%S peakKiB=%M exit=%x' \
    timeout 235 "$@" > "$f.out" 2> "$f.err" || { cat "$f.err" "$f.out" >&2; return 1; }
  [[ ! -s $f.err ]]
  ! grep -E 'error:|warning:|sorryAx|PANIC|native_decide' "$f.out" || return 1
}
build() {
  local from=$1 name=$2
  shift 2
  run "${name##*/}" lean -j1 -DElab.async=false "$@" -R "$from" -o "$obj/$name.olean" "$from/$name.lean"
  names+=("${name//\//.}")
}
replay() {
  run "$1" leanchecker -v "${names[@]}"
  printf 'replaying %s\n' "${names[@]}" | sort > "$log/$1.expected"
  sort "$log/$1.out" | cmp - "$log/$1.expected"
  echo "$1 ${#names[@]} named modules"
  names=()
}
inventory() {
  local root=$1 list=$2 file
  lean -j1 --run scripts/ReplayInventory.lean --closure "${root//\//.}" > "$log/$list.raw"
  grep -vE '^(Lean|Init|Iris|Qq|Batteries|Std)(\.|[[:space:]])' "$log/$list.raw" | sort > "$log/$list"
  { grep -vx 'tests.framework.invoke.Compose' "$pair/$list"
    printf '%s\n' SequenceLaws Theseus.Framework.ClientSearch
  } | sort > "$log/$list.expected"
  cut -f1 "$log/$list" | cmp - "$log/$list.expected"
  while IFS=$'\t' read -r name path; do
    file=${name//.//}.olean
    [[ $path == "$obj/$file" ]]
    if [[ -f $open/$file ]]; then cmp "$path" "$open/$file"; fi
  done < "$log/$list"
}

# Retain provider-free objects only. The old tactic and all its descendants
# are absent. Change one import in the shape file. Keep the worker identical.
while read -r name; do
  case $name in tests.framework.invoke.Compose|DerivedShape|OpenContract|tests.framework.invoke.ScopeCombined) continue;; esac
  f=${name//.//}.olean
  install -Dm644 "$pair/open/$f" "$open/$f"
done < "$pair/open-names"
sed '1s/^import tests.framework.invoke.Compose$/import SequenceLaws/' \
  tests/framework/derived/DerivedShape.lean > "$stage/DerivedShape.lean"
owners=tests/framework/derived/owners
sed '/^def reverse :=/d; s/^import CombinedBindings$/import OpenBindings/' \
  "$owners/PairedPublic.lean" > "$stage/OpenContract.lean"
cmp "$pair/src/OpenContract.lean" "$stage/OpenContract.lean"
sed '1s/^import PairedPublic$/import OpenContract/' "$client.lean" > "$stage/$client.lean"
cmp "$pair/src/$client.lean" "$stage/$client.lean"
obj=$open
names=()
export LEAN_PATH="$obj:$ext"
build . "$base"
build "$src" SequenceLaws
build "$stage" DerivedShape
build "$stage" OpenContract
build "$stage" "$client" -Dtrace.Theseus.client.search=true
inventory "$client" open-names
replay public

# Rebuild the contract-dependent providers. No fallback to the project
# library, no access to the historical comparison or the original solver.
while read -r name; do
  f=${name//.//}.olean
  if [[ -f $open/$f ]]; then
    origin=$open
  else
    case $name in
      tests.framework.invoke.Compose|tests.framework.invoke.InstallScopeCombined|PairedPublic|Outer*|Paired*) continue ;;
      Theseus.*) origin=$lib ;;
      *) origin=$pair/provider ;;
    esac
  fi
  install -Dm644 "$origin/$f" "$late/$f"
done < "$pair/linked-names"
for m in SequenceLaws "$base"; do cp "$open/$m.olean" "$late/$m.olean"; done
obj=$late
export LEAN_PATH="$obj:$ext"
build "$pair/src" PairedPublic
for m in OuterMap OuterRetire OuterLife OuterBinding PairedStart PairedFacts PairedIssue PairedProvider PairedBinding; do
  build "$owners" "$m"
done
build . "$link"
inventory "$link" linked-names
for m in tests/framework/KernelDeps tests/framework/AuditModules "$iv/Check" "$iv/isolated/ScopeVisibility"; do
  build . "$m"
done
[[ $(grep -c '^matched ' "$log/ScopeVisibility.out") == 8 ]]
replay installation

# No caller or provider imports for the rejection tests and actual trace.
obj=$out/controls
mkdir -p "$obj/$iv"
while read -r name; do
  [[ $name != tests.framework.invoke.ScopeCombined ]] || continue
  f=${name//.//}.olean
  install -Dm644 "$open/$f" "$obj/$f"
done < "$log/open-names.expected"
export LEAN_PATH="$obj:$ext"
build "$src" RuleControls
build "$src" RuleData
install -m644 "$lib/Theseus/RunTrace.olean" "$obj/Theseus/"
build . "$iv/Reach"
build "$src" RuleRefutation
grep -F 'checked open caller and six rejections' "$log/RuleControls.out"
grep -F 'refuted reversed completion by actual trace' "$log/RuleRefutation.out"
grep -F 'proved by DataSearch.check using choice 3/3' "$log/RuleData.out"
replay controls

# Different public contracts for B. Hide all actual callers and providers
# until the two open proofs are complete. Use the very same search object.
obj=$out/owner
mkdir -p "$obj/Theseus/Framework" "$obj/tests/framework"
for f in "$lib"/Theseus/*; do
  [[ ${f##*/} == Framework ]] || ln -s "$f" "$obj/Theseus/"
done
for f in "$lib"/Theseus/Framework/*; do
  [[ ${f##*/} == ClientSearch.* ]] || ln -s "$f" "$obj/Theseus/Framework/"
done
cp "$open/$base.olean" "$obj/$base.olean"
for m in OwnerPublic OwnerClient OwnerLifetime OwnerRecovery; do
  install -m644 "$owner/proofs/$m.olean" "$obj/"
done
export LEAN_PATH="$obj:$ext"
build "$src" OwnerLaws
build "$src" OpenUses
replay owner
cp "$late/tests/framework/KernelDeps.olean" "$obj/tests/framework/"
export LEAN_PATH="$obj:$owner/proofs:$owner/native:$ext"
build "$src" OwnerExpect
build "$src" LinkUses
build "$src" LinkControls
grep -F 'checked two public rules, starts, installations and independent entry proofs' "$log/LinkUses.out"
replay bindings
cmp "$open/$base.olean" "$obj/$base.olean"
(cd "$pair/open"; sha256sum -c --quiet --strict "$pair/objects")
