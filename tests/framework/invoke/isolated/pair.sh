#!/usr/bin/env bash
# Check the AB consumer against a restricted view of the installed SDK.
# Run from the Theseus root. All input directories are read-only.
set -euo pipefail
export LC_ALL=C LEAN_NUM_THREADS=1 LEAN_ABORT_ON_PANIC=1 THESEUS_INVOKE_EXPORT=0
[[ $# == 3 || $# == 4 ]]
out=$1
sdk=$(realpath -e "$2")
pair=$(realpath -e "$3")
lib=$(realpath -e "${4:-.lake/build/lib/lean}")
[[ $out == /* && "$out$sdk$pair$lib$PWD" != *:* ]]
mkdir "$out"
public=$out/open
late=$out/provider
src=$out/src
iv=tests/framework/invoke
client=$iv/ScopeCombined
link=$iv/InstallScopeCombined
audit=$iv/AuditScopeCombined
impl=tests/framework/clients
owners=tests/framework/derived/owners
deps=$PWD/.lake/packages
external="$deps/Qq/.lake/build/lib/lean:$deps/batteries/.lake/build/lib/lean:$deps/iris/Iris/.lake/build/lib/lean:$(lean --print-prefix)/lib/lean"
mkdir -p "$public/$iv" "$src/$iv" "$out/log"
sha256sum --quiet --strict -c "$iv/active/combined-sdk.sha256"
compile() {
  local root=$1 obj=$2 file=$3
  lean -j1 -DElab.async=false -R "$root" -o "$obj/$file.olean" "$root/$file.lean"
}
build() {
  local log=$out/log/${3##*/}
  compile "$@" > "$log" 2>&1 || { cat "$log" >&2; return 1; }
  if grep -E 'sorry|warning:|error:|native_decide' "$log"; then return 1; fi
}
replay() {
  local log=$1
  shift
  local names=("$@")
  leanchecker -v "${names[@]//\//.}" > "$log"
  printf 'replaying %s\n' "${names[@]//\//.}" | sort > "$log.expected"
  sort "$log" | cmp - "$log.expected"
}
reject() {
  local file=$1 reason=$2 code=0
  compile "$out/negative" "$out/negative" "$file" > "$out/log/$file" 2>&1 || code=$?
  [[ $code == 1 ]]
  grep -F "$reason" "$out/log/$file"
  if grep -Ei 'panic|out of memory|timeout|maximum heartbeats' "$out/log/$file"; then return 1; fi
}

# Partition pinned declarations without rewriting their types or values.
# The only changed line of the invoking worker is its first import.
{
  sed -n '1,2p' "$impl/CombinedClient.lean"
  sed -n '/^import Theseus\./p; /^import AB$/p; /^import ClientAB$/p' "$impl/CombinedBindings.lean"
  sed -n '/^namespace Combined$/,/^open Theseus/p; /^def Stable /,$p' "$impl/CombinedClient.lean"
  echo 'end Combined'
  sed -n '/^namespace Combined.Native$/,/^structure Checked /{ /^structure Checked /!p; }; /^def ab :=/p' \
    "$impl/CombinedBindings.lean"
} > "$src/OpenBindings.lean"
sed '/^def reverse :=/d; s/^import CombinedBindings$/import OpenBindings/' \
  "$owners/PairedPublic.lean" > "$src/OpenContract.lean"
sed '1s/^import PairedPublic$/import OpenContract/' "$client.lean" > "$src/$client.lean"
cmp <(tail -n +2 "$client.lean") <(tail -n +2 "$src/$client.lean")

# Read back both translations and elaborate them from their checked bytes.
cpp=examples/deterministic
args=(--declarations --include "$cpp/ab" --include "$cpp" --include "$cpp/a" --include "$cpp/b")
cli=.lake/build/bin/theseus
"$cli" import "$cpp/ab/both.hpp" "$pair/AB.lean" --name Pair.ab --library "${args[@]}"
"$cli" import "$cpp/combined.cpp" "$pair/ClientAB.lean" --name Pair.clientAB --link "$cpp/ab/both.hpp" "${args[@]}"
printf '%s  %s\n' 37b9e6bdb5a27d08ef2cf475a172d66d3f1831b1f59152612cca745b88d14f4b "$pair/AB.lean" \
  f57a81a6b27fc5cbeb6c579af3502a94ac3f72b2f5bd06b48cb9b42ae6b2479c "$pair/ClientAB.lean" > "$out/native"
sha256sum --quiet --strict -c "$out/native"

# Discard single-client conclusions as well as the old composite client.
sed '/^\/-- In the two-call boundary/,/^def Reclaimed /{ /^def Reclaimed /!d; }
     /^def Complete /,/^end Accumulator.Client/{ /^end Accumulator.Client/!d; }' \
  "$impl/AccumulatorClient.lean" > "$src/AccumulatorClient.lean"
sed '/^private theorem queued /,/^end Owner.Client/{ /^end Owner.Client/!d; }' \
  "$impl/OwnerLifetime.lean" > "$src/OwnerLifetime.lean"
# Derive the support closure independently of the consumer.
export LEAN_PATH="$sdk:$lib:$external"
roots=(AccumulatorPublic OwnerClient Theseus.Logic.ReturnRules Theseus.Framework.InvokeCompose
       Theseus.Framework.Client Theseus.Framework.SelectionMode Theseus.Framework.InvokeClient
       Theseus.Framework.Occurrence Theseus.Declarations)
for name in "${roots[@]}"; do
  lean -j1 --run scripts/ReplayInventory.lean --closure "$name" > "$out/$name"
done
filter() { grep -vE '^(Lean|Init|Iris|Qq|Batteries|Std)(\.|[[:space:]])' | sort -u; }
cat "$out"/{AccumulatorPublic,OwnerClient,Theseus.*} | filter > "$out/input"
while IFS=$'\t' read -r name path; do
  file=${name//.//}.olean
  case $name in
    AccumulatorPublic|OwnerPublic|OwnerClient) base=$sdk ;;
    Theseus.*) base=$lib ;;
    *) echo "unexpected dependency $name" >&2; exit 1 ;;
  esac
  [[ $path == "$base/$file" ]]
  install -D -m 644 "$path" "$public/$file"
  printf '%s\t%s\n' "$name" "$public/$file"
done < "$out/input" > "$out/support"
export LEAN_PATH="$public:$external"
for name in AB ClientAB; do build "$pair" "$public" "$name"; done
for name in AccumulatorClient OwnerLifetime; do build "$src" "$public" "$name"; done
rules=("$iv"/{Region,PairScope,Cursor,Compose})
for name in "${rules[@]}"; do build . "$public" "$name"; done
build tests/framework/derived "$public" DerivedShape
for name in OpenBindings OpenContract "$client"; do build "$src" "$public" "$name"; done
names=(AB ClientAB AccumulatorClient OwnerLifetime "${rules[@]}" DerivedShape OpenBindings OpenContract "$client")
{
  cat "$out/support"
  for file in "${names[@]}"; do printf '%s\t%s\n' "${file//\//.}" "$public/$file.olean"; done
} | sort > "$out/expected"
lean -j1 --run scripts/ReplayInventory.lean --closure "${client//\//.}" | filter > "$out/actual"
cmp "$out/expected" "$out/actual"
cut -f1 "$out/actual" > "$out/open-names"
[[ $(sha256sum < "$out/open-names") == 'fa3870dc7d149d82178f18f767e2e6fe7b16fe12c1111b462d15bf19a8e07e1c  -' ]]
replay "$out/log/open" "${names[@]}"
(cd "$public" && find . -name '*.olean' -print0 | sort -z | xargs -0 sha256sum) > "$out/objects"
echo "checked open caller, $(wc -l < "$out/actual") objects"

# The dual-order providers require BA declarations. Make these available
# now, without moving the historical client into the linking environment.
{
  echo 'import OpenBindings'
  sed -n '/^import BA$/p; /^import ClientBA$/p; /^namespace Combined.Native$/p; /^open Theseus /p; /^def ba :=/p' \
    "$impl/CombinedBindings.lean"
} > "$src/CombinedBindings.lean"
{
  echo 'import OpenContract'
  echo 'import CombinedBindings'
  sed -n '/^namespace ProjectedScope$/,$ { /^def forward :=/!p; }' "$owners/PairedPublic.lean"
} > "$src/PairedPublic.lean"
mkdir "$late"
cp -R "$public/tests" "$public"/*.olean "$late/"
bash "$iv/active/combined-sdk.sh" --list > "$out/sdk"
while IFS=$'\t' read -r kind name _; do
  case $name in
    CombinedClient|CombinedBindings|PairedPublic|CombinedMethods|OwnerInstall|AccumulatorLifetime|\
    OuterMap|OuterRetire|OuterLife|OuterBinding|PairedStart|PairedFacts|PairedIssue|PairedProvider|PairedBinding) continue ;;
  esac
  if [[ $kind != private && ! -f $late/$name.olean ]]; then
    cp "$sdk/$name.olean" "$late/"
  fi
done < "$out/sdk"
export LEAN_PATH="$late:$lib:$external"
for name in CombinedBindings PairedPublic; do build "$src" "$late" "$name"; done
build "$impl" "$late" AccumulatorLifetime
sed '/^import OwnerInstall$/d' "$impl/CombinedMethods.lean" > "$src/CombinedMethods.lean"
build "$src" "$late" CombinedMethods
affected=(OuterMap OuterRetire OuterLife OuterBinding PairedStart PairedFacts PairedIssue PairedProvider PairedBinding)
for name in "${affected[@]}"; do build "$owners" "$late" "$name"; done
build . "$late" "$link"
cmp "$late/$client.olean" "$public/$client.olean"
lean -j1 --run scripts/ReplayInventory.lean --closure "${link//\//.}" | filter > "$out/installed"
while IFS=$'\t' read -r name path; do
  file=${name//.//}.olean
  if [[ $name == Theseus.* ]]; then
    [[ $path == "$lib/$file" ]]
  else
    [[ $path == "$late/$file" ]]
  fi
  if [[ -f $public/$file ]]; then cmp "$public/$file" "$path"; fi
done < "$out/installed"
cut -f1 "$out/installed" > "$out/linked-names"
[[ $(sha256sum < "$out/linked-names") == 'debabae5f845002a6d78e2b0094bfdc9a895ad062711c9560bd1da4a919bc330  -' ]]
comm -23 "$out/open-names" "$out/linked-names" > "$out/missing"
[[ ! -s $out/missing ]]
replay "$out/log/link" "$client" CombinedBindings PairedPublic AccumulatorLifetime CombinedMethods \
  "${affected[@]}" "$link"
echo "linked unchanged caller, $(wc -l < "$out/installed") objects"

# Check both physical absence and failed proof attempts. The provider
# list is perturbed independently of the import graph.
mkdir "$out/negative"
export LEAN_PATH="$public:$external"
echo 'import CombinedClient' > "$out/negative/Old.lean"
reject Old "unknown module prefix 'CombinedClient'"
echo 'import PairedBinding' > "$out/negative/Provider.lean"
reject Provider "unknown module prefix 'PairedBinding'"
export LEAN_PATH="$late:$lib:$external"
sed 's/, PairedBinding]/]/' "$link.lean" > "$out/negative/Missing.lean"
reject Missing 'expected one provider for forward.Provision'
grep -F 'found 0' "$out/log/Missing"

visibility=$iv/isolated/ScopeVisibility
mkdir -p "$late/$iv/isolated"
checks=(tests/framework/KernelDeps tests/framework/AuditModules "$iv/Check" "$visibility")
for name in "${checks[@]}"; do build . "$late" "$name"; done
replay "$out/log/visibility" "${checks[@]}"
sed 's/Pair.clientAB,7,"main"/Pair.clientAB,8,"main"/' "$visibility.lean" > "$out/negative/Wrong.lean"
reject Wrong 'changed endpoint InvokeCases.CombinedAB.outcome'

# Only the independent comparison sees the literal declarations.
sed '/^def Stable /,$d' "$impl/CombinedClient.lean" > "$src/Comparison.lean"
build "$src" "$late" Comparison
{ echo 'import Comparison'; cat "$visibility.lean"; } > "$out/negative/Exposed.lean"
reject Exposed 'visible prior declaration Combined.main'
{ echo 'import Comparison'; cat "$audit.lean"; } > "$src/$audit.lean"
build "$src" "$late" "$audit"
replay "$out/log/comparison" Comparison "$audit"
sha256sum --quiet --strict -c "$out/native" "$iv/active/combined-sdk.sha256"
(cd "$public" && sha256sum --quiet --strict -c "$out/objects")
echo 'checked endpoint, availability, historical contract, proof dependencies and five rejections'
