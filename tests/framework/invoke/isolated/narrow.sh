#!/usr/bin/env bash
# Run from the project root, after the separate public installations.
set -euo pipefail
export LEAN_NUM_THREADS=1 LEAN_ABORT_ON_PANIC=1 LC_ALL=C.UTF-8
unset LEAN_PATH LEAN_SRC_PATH THESEUS_INVOKE_EXPORT
out=$1
prepared=$(realpath -e "$2")
lib=$(realpath -e "${3:-.lake/build/lib/lean}")
here=$(dirname "$(realpath -e "$0")")
[[ $out == /* && $out != *:* && $# -le 3 && -d $lib/Theseus ]]
mkdir "$out"
deps="$PWD/.lake/packages"
external="$deps/Qq/.lake/build/lib/lean:$deps/batteries/.lake/build/lib/lean:$deps/iris/Iris/.lake/build/lib/lean:$(lean --print-prefix)/lib/lean"
a=Theseus/Applications
s=tests/framework/invoke/isolated

# Source import closure for precisely these ordinary modules. Bind the sorted
# paths AND bytes before choosing a single line or accepting a prepared object.
inputs() {
  awk -v start="$1" '
    function visit(p,  l,d) {
      if (seen[p]++) return
      print p
      while ((getline l < p)>0) {
        if(l !~ /^(public )?import (Theseus|tests)\./) continue
        sub(/^(public )?import /,"",l)
        sub(/[^A-Za-z0-9_.].*$/,"",l)
        gsub(/\./,"/",l)
        visit(l ".lean")
      }
      close(p)
    }
    BEGIN { visit(start) }
  ' | LC_ALL=C sort
}

# Each projected file contains only the listed ranges. No replacement
# definitions, imports, tactic branches or extra hints are inserted.
sibling() {
  case $1 in
    QueueActions) sed -n '1,7p;9,32p;36,38p;49,58p;76,100p' ;;
    QueueTransitions) sed -n '1,41p;78,115p' ;;
    QueueAPI) sed -n '1,37p;44p' ;;
    OwnerBasic) sed -n '1,37p;54,69p' ;;
    *) cat ;;
  esac < "$a/$1.lean"
}

run() {
  local label=$1 expected=$2 code=0
  shift 2
  printf 'LEAN_PATH=%q ' "$LEAN_PATH" > "$logs/$label.cmd"
  printf '%q ' "$@" >> "$logs/$label.cmd"
  printf '\n' >> "$logs/$label.cmd"
  /usr/bin/time -o "$logs/$label.time" -f 'elapsed=%e user=%U system=%S peakKiB=%M exit=%x' \
    timeout 235 "$@" > "$logs/$label.out" 2> "$logs/$label.err" || code=$?
  [[ $code == "$expected" && ! -s $logs/$label.err ]]
  if [[ $expected == 0 ]]; then
    ! grep -E 'warning:|error:|sorryAx|PANIC' "$logs/$label.out" || return 1
  fi
}

compile() {
  run "${1##*/}" 0 lean -j1 -DElab.async=false -R "$src" -o "$obj/$1.olean" "$src/$1.lean"
  names+=("${1//\//.}")
}

example() {
  local kind=$1 queue=$2 pin=$3 prior=$4 blocked=$5
  shift 5
  local base=$out/$kind link=$s/Link$kind endpoint=$s/${kind}InstallAudit
  local src=$base/src obj=$base/objects logs=$base/logs
  local names=() m p f origin count=4
  if [[ $kind == Unique ]]; then count=8; fi
  mkdir -p "$src/$a" "$src/$s" "$obj/$a" "$obj/$s" "$logs"
  inputs "$endpoint.lean" > "$base/paths"
  xargs -d '\n' sha256sum < "$base/paths" > "$base/sources"
  echo "$pin  $base/sources" | sha256sum -c --quiet -
  for m in "$@"; do sibling "$m" > "$src/$a/$m.lean"; done
  cp "$link.lean" "$src/$link.lean"
  cp "$here/Narrow.lean" "$src/$s/Narrow.lean"
  {
    echo 'import tests.framework.invoke.isolated.Narrow'
    cat "$endpoint.lean"
    echo 'set_option maxHeartbeats 12000000 in'
    echo "run_meta do InvokeCases.Narrow.installation $queue"
  } > "$src/$endpoint.lean"
  while read -r f; do
    p=${f%.lean}
    [[ ! -f $src/$f ]] || continue
    case $p in
      tests/*) origin=$prepared/$kind/provider ;;
      Theseus/*) origin=$lib ;;
      *) return 1 ;;
    esac
    install -Dm644 "$origin/$p.olean" "$obj/$p.olean"
    cmp "$origin/$p.olean" "$obj/$p.olean"
  done < "$base/paths"
  (cd "$obj"; find . -name '*.olean' -print0 | LC_ALL=C sort -z | xargs -0 sha256sum) > "$base/prepared"
  export LEAN_PATH="$obj:$external"
  for m in "$@"; do compile "$a/$m"; done
  compile "$link"
  compile "$s/Narrow"
  compile "$endpoint"
  grep -Fx "checked narrow InvokeCases.Isolated.$kind, generated body and $count providers" "$logs/${kind}InstallAudit.out"
  [[ $(grep -c '^matched ' "$logs/${kind}InstallAudit.out") == 8 ]]
  [[ $(grep -c 'depends on axioms:' "$logs/${kind}InstallAudit.out") == 5 ]]
  run replay 0 leanchecker -v "${names[@]}"
  printf 'replaying %s\n' "${names[@]}" | sort > "$logs/expected"
  sort "$logs/replay.out" | cmp - "$logs/expected"
  (cd "$obj"; sha256sum -c --quiet "$base/prepared")

  # A separate negative context imports the untrimmed provider. No normal
  # installation object is reused by or returned from this control.
  mkdir -p "$base/negative/$s"
  cp "$obj/$s/Narrow.olean" "$base/negative/$s/"
  cp "$obj/tests/framework/KernelDeps.olean" "$base/negative/tests/framework/"
  printf 'import tests.framework.invoke.isolated.Narrow\nimport Theseus.Applications.%s\nrun_meta do InvokeCases.Narrow.absent %s\n' \
    "$prior" "$queue" > "$base/negative/Leak.lean"
  export LEAN_PATH="$base/negative:$lib:$external"
  run Leak 1 lean -j1 -DElab.async=false -R "$base/negative" "$base/negative/Leak.lean"
  grep -F "error: exposed predecessor $blocked" "$logs/Leak.out"
}

example Queue true 9f86b0e07130f0940799b265c98b2bc983047cd871402785d2284faaf9cd748f \
  QueueAPI Theseus.Applications.Bounded.push QueueActions QueueTransitions QueueAPI
example Unique false 29783492049612ff9ff916aa637c340c1d8e9bdff982bf1ef380ae8f86d3d049 \
  OwnerBasic Theseus.Applications.Owner.giveUp OwnerBasic OwnerNested OwnerCreate OwnerMove OwnerEnd
