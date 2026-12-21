#!/usr/bin/env bash
# Inspect a PublicEntry installation with prepared open-stack dependencies.
set -euo pipefail
if (( $# != 3 )); then
  echo "usage: bash $0 OPEN_STACK PUBLIC_ENTRY NEW_OUTPUT" >&2
  exit 2
fi
for path in "$@"; do
  [[ "$path" = /* && "$path" != *:* && "$(realpath -m "$path")" = "$path" ]] || exit 2
done
stack=$1
entry=$2
out=$3
[[ "$out" != "$PWD" && "$out" != "$PWD/"* ]]
unset LEAN_PATH LEAN_SRC_PATH THESEUS_PROJECT
export LEAN_NUM_THREADS=1
base=$(lake env printenv LEAN_PATH)
pub="$entry/visible"
for dep in Qq batteries iris/Iris; do
  pub="$pub:$PWD/.lake/packages/$dep/.lake/build/lib/lean"
done
pub="$pub:$(lean --print-prefix)/lib/lean"
common=tests/framework/finite-rows
src=tests/framework/stack-entry
mkdir "$out"
mkdir "$out"/{calls,provider,install}
build() {
  LEAN_PATH="$1" lean -j1 -DElab.async=false -R "$2" -o "$out/$3/$4.olean" "$2/$4.lean" > "$out/$4.log" 2>&1 ||
    { cat "$out/$4.log"; exit 1; }
  cat "$out/$4.log"
}
build "$pub" "$common" calls LiveCalls
build "$out/calls:$entry/stack:$entry/sources:$pub" "$src" calls PublicCalls
build "$stack/provider:$stack/header:$stack/model:$base" "$common" provider ProviderRows
proof="$entry/installed:$entry/stack:$entry/sources"
proof="$proof:$stack/model:$stack/header:$stack/program:$stack/provider:$stack/witness:$base"
build "$proof" "$src" install StackFinal
paths="$out/calls:$out/provider:$out/install:$entry/helpers:$proof"
build "$paths" "$common" install LiveInstall
build "$paths" "$src" install PublicInstall
build "$paths" "$src" install StackResultAudit
for name in LiveCalls LiveInstall StackFinal; do [[ ! -s "$out/$name.log" ]]; done
mods=(LiveCalls PublicCalls LiveInstall ProviderRows StackFinal PublicInstall StackResultAudit)
LEAN_PATH="$paths" leanchecker -v "${mods[@]}" > "$out/replay"
printf 'replaying %s\n' "${mods[@]}" | LC_ALL=C sort > "$out/expected"
LC_ALL=C sort "$out/replay" | cmp "$out/expected" -
