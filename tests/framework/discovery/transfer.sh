#!/usr/bin/env bash
# Run after building the frozen engine and Unseen. Provide absolute paths.
set -euo pipefail
src=$1
out=$2
pins=$3
[[ $src = /* && $out = /* && $pins = /* && -n $LEAN_PATH ]]
mkdir "$out/attempts"
for name in Positive{1..7} Negative{1..3}; do
  sha256sum -c --quiet "$pins" "$src/../frozen.sha256"
  module="$out/attempts/$name.lean"
  log="$out/$name.log"
  {
    printf 'import Theseus.Framework.Discover\nimport Unseen\n\nopen Theseus Framework Framework.Buffer Framework.Buffer.Mutable Logic\n\nnamespace Demo.Transfer.%s\n' "$name"
    cat "$src/$name.txt"
    printf '\nend Demo.Transfer.%s\n' "$name"
  } > "$module"
  rc=0
  timeout 180 lean -Dtrace.Theseus.discovery.time=true -Dtrace.Theseus.discovery.emit=true \
    -Dtrace.Theseus.discovery.search=true -j1 -DElab.async=false -R "$out/attempts" \
    -o "$out/$name.olean" "$module" > "$log" 2> "$out/$name.stderr" || rc=$?
  echo "$rc" > "$out/$name.status"
  [[ ! -s $out/$name.stderr ]]
  case "$name" in
    Positive2|Positive4|Positive7)
      [[ $rc = 0 && -s $out/$name.olean ]]
      grep -Fq 'theorem correct : spec := by' "$log"
      echo "$name  proved"
      continue ;;
    Positive1) goal='⊢ ↑s.snd.snd = ↑(xs.length / 2)' ;;
    Positive3) goal='⊢ Each s.fst fun j x => (j < s.snd.snd → x = key) ∧ (j = s.snd.snd → x ≠ key)' ;;
    Positive5) goal='⊢ Each (s.fst.set s.snd.fst 0)' ;;
    Positive6) goal='⊢ ↑s.snd.fst - ↑s.snd.snd.fst = 2 * ↑(List.count key xs) - ↑xs.length' ;;
    Negative1) goal='error: discovery failed: no strict decrease found within 78 natural and 5² paired candidates' ;;
    Negative2) goal='⊢ Each s.fst fun j v => ↑j < ↑(s.snd + 1) ∨ ↑xs.length ≤ ↑j → v = 0' ;;
    Negative3) goal='⊢ s.snd + 1 < s.fst.length' ;;
    *) exit 1 ;;
  esac
  [[ $rc = 1 && ! -e $out/$name.olean ]]
  grep -Fq "$goal" "$log"
  grep -Fq "$name.lean:7:0: error:" "$log"
  if [[ $name == Positive* ]]; then echo "$name  unresolved"; else echo "$name  rejected"; fi
done
sha256sum -c --quiet "$pins" "$src/../frozen.sha256"
