#!/usr/bin/env bash
# Invoke after building the frozen engine, Unseen, Second and Third.
set -euo pipefail
src=$1
out=$2
pins=$3
[[ $src = /* && $out = /* && $pins = /* && -n $LEAN_PATH ]]
cd "$src/../../.."
check() {
  sha256sum -c --quiet "$pins" "$src/frozen.sha256" "$src/commands.sha256"
}
mkdir "$out/attempts"
prove() {
  local group=$1 syntax=$2 stem=$3 name=$4 rc=0
  local module="$out/attempts/$name.lean" log="$out/$name.log"
  check
  {
    printf 'import Theseus.Framework.Discover\nimport %s\n\n' "$syntax"
    printf 'open Theseus Framework Framework.Buffer Framework.Buffer.Mutable Logic\n\nnamespace Demo.Transfer.%s\n' "$stem"
    cat "$src/$group/$stem.txt"
    printf '\nend Demo.Transfer.%s\n' "$stem"
  } > "$module"
  timeout 180 lean -Dtrace.Theseus.discovery.time=true -Dtrace.Theseus.discovery.emit=true \
    -Dtrace.Theseus.discovery.search=true -j1 -DElab.async=false -R "$out/attempts" \
    -o "$out/$name.olean" "$module" > "$log" 2> "$out/$name.stderr" || rc=$?
  echo "$rc" > "$out/$name.status"
  [[ ! -s $out/$name.stderr ]]
  outcome "$name" "$module" "$log" "$rc"
  check
}
outcome() {
  local name=$1 module=$2 log=$3 rc=$4 goal
  case "$name" in
    Positive[1-7]|TrialPositive[1-8]|FinalPositive1|FinalPositive3|FinalPositive6)
      [[ $rc = 0 && -s $out/$name.olean ]]
      grep -Fq 'theorem correct : spec := by' "$log"
      echo "$name  proved"
      return ;;
    Negative1|TrialNegative1|FinalNegative1) goal='discovery failed: no strict decrease found within' ;;
    Negative2) goal='⊢ Each s.fst fun j v => ↑j < -1 * ↑xs.length + 2 * ↑(s.snd + 1) ∨ ↑xs.length ≤ ↑j → v = 0' ;;
    Negative3) goal='⊢ s.snd + 1 < s.fst.length' ;;
    TrialNegative2) goal='⊢ Each (s.fst.set s.snd (cell s.fst (s.snd - 1))) fun j v =>' ;;
    TrialNegative3) goal='⊢ s.snd.fst < s.fst.length' ;;
    FinalPositive2) goal='⊢ ↑s.snd.fst = ↑(List.findIdx (fun x => x == key) xs.reverse)' ;;
    FinalPositive4) goal='⊢ ↑s.snd.fst = ↑(List.count key xs)' ;;
    FinalPositive5) goal='⊢ Each (s.fst.set s.snd.snd s.snd.fst)' ;;
    FinalNegative2) goal='⊢ s.snd.fst = List.foldl max key xs' ;;
    FinalNegative3) goal='⊢ Fits (cell s.fst (s.snd - 1) + 1)' ;;
    *) return 1 ;;
  esac
  [[ $rc = 1 && ! -e $out/$name.olean ]]
  # Earlier candidates also report errors inside traces. Check the final
  # command diagnostic, anchored at the generated module's full path.
  awk -v head="$module:7:0: error:" -v goal="$goal" '
    index($0, head) == 1 { seen=1 }
    seen && index($0, goal) { hit=1 }
    END { exit !hit }
  ' "$log"
  case "$name" in
    FinalPositive*) echo "$name  unresolved" ;;
    *) echo "$name  rejected" ;;
  esac
}
for stem in Positive{1..7} Negative{1..3}; do prove first Unseen "$stem" "$stem"; done
for stem in Positive{1..8} Negative{1..3}; do prove second Second "$stem" "Trial$stem"; done
for stem in Positive{1..6} Negative{1..3}; do prove third Third "$stem" "Final$stem"; done
