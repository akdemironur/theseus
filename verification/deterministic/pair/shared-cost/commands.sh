#!/usr/bin/env bash
# Invoke from the project root with the same support path as the shared
# dependency tests. The output and support paths are absolute and unquoted
# in the evidence receipts, so reject whitespace and shell metacharacters.
set -euo pipefail
out=${1:?expected unused absolute directory}
support=${LEAN_PATH:?expected compiled support modules}
[[ $out =~ ^/[a-zA-Z0-9_./+-]+$ && $support =~ ^/[a-zA-Z0-9_./+:-]+$ ]]
[[ $(realpath -m "$out") == "$out" && $out != "$PWD"/* ]]
mkdir "$out"
mkdir "$out"/{tool,src,objects,logs}
cp tests/framework/edits/{BindingPrice,FactPrice,PriceAudit}.lean "$out/src/"
export LEAN_NUM_THREADS=1
lean -j1 -DElab.async=false -R tests/framework/choice -o "$out/tool/CommandCost.olean" \
  tests/framework/choice/CommandCost.lean
reader="$PWD/verification/deterministic/pair/shared-cost/commands.py"
cd "$out"
export LEAN_PATH="$out/objects:$out/tool:$support"
echo "$LEAN_PATH" > path
record() {
  local dir="$out/logs/$1"
  shift
  mkdir "$dir"
  cp path "$dir/path"
  printf 'cd %s\nLEAN_NUM_THREADS=1 LEAN_PATH=%s %s\n' "$out" "$LEAN_PATH" "$*" > "$dir/cmd"
  local status=0
  /usr/bin/time -f 'elapsed=%e user=%U sys=%S maxRSSKiB=%M' -o "$dir/time" \
    "$@" > "$dir/stdout" 2> "$dir/stderr" || status=$?
  echo "$status" > "$dir/status"
  (( status == 0 )) && [[ ! -s "$dir/stderr" ]]
}
compile() {
  local dir="$out/logs/$1" file="$out/src/$2.lean" obj="$out/objects/$2.olean"
  record "$1" lean -j1 -DElab.async=false -R "$out/src" -o "$obj" "$file"
  cp "$file" "$dir/source.lean"
  sha256sum "$file" "$obj" "$dir/stdout" "$dir/stderr" > "$dir/inputs"
}
compile 01 BindingPrice
compile 02 FactPrice
compile 04 PriceAudit
record 05 leanchecker -v BindingPrice FactPrice PriceAudit
sha256sum "$out"/objects/{BindingPrice,FactPrice,PriceAudit}.olean \
  "$out"/logs/05/{stdout,stderr} > logs/05/inputs
python3 -IB -W error "$reader" --evidence "$out" --new
