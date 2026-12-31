#!/usr/bin/env bash
# From a built checkout, with Theseus.Framework.RegionDiscover, FlagProgram and FrameProgram on LEAN_PATH.
# Only translate the changed C++ sources. Never run the mutants.
set -euo pipefail
cli=$1 out=$2 src=$3
[[ $cli = /* && -x $cli && $out = /* && $src = /* && -n ${LEAN_PATH:-} ]]
mkdir "$out"
export LEAN_NUM_THREADS=1 LEAN_ABORT_ON_PANIC=1
mutable="$src/../../mutable"
sha256sum "$cli" "$mutable"/{flag,transfer,frame}.cpp \
    "$src"/Region{Flag,Reverse,Remove,Frame}.lean > "$out/inputs"
printf '%s\n' "$LEAN_PATH" > "$out/path"

# Preserve all error headers, case labels, branch conditions and entire
# goals in order. In particular Frame's later residual is insufficient.
expected() {
    local at='Reject.lean:7:0: error:'
    local open="$at unsolved goals"
    case $1 in
        wrong-order)
            printf '%s\n' "$open" 'case rest.rest.rest.rest.exit.ok.right.right' \
                '⊢ List.Pairwise (fun x1 x2 => x1 ≥ x2) s.fst' ;;
        stalled)
            echo "$at region discovery failed: no strict decrease found within 840 natural and 66² paired candidates" ;;
        lost-swap)
            local path='case rest.rest.rest.body.rest.rest.rest.rest.refine_1.right.right.right.right.right'
            local each='⊢ Each (s.fst.set s.snd.fst (cell s.fst (s.snd.snd.fst - 1))) fun j v =>'
            printf '%s\n' "$open" "$path.left" "$each" \
                '    0 ≤ ↑j → ↑j < -1 * ↑xs.length + 2 * ↑(s.snd.snd.fst - 1) → v = cell xs j' \
                "$path.right" "$each" \
                '    ↑j < 0 ∨ -1 * ↑xs.length + 2 * ↑(s.snd.snd.fst - 1) ≤ ↑j → v = cell xs.reverse j' ;;
        wrong-filter)
            local path='rest.refine_1.right.right.right.right'
            local take='a✝ : cell s.fst s.snd.fst = key' skip='a✝ : ¬cell s.fst s.snd.fst = key'
            local rhs='    List.filter (fun x => decide (x ≠ key)) (List.take s.snd.fst xs) ++
      if cell xs s.snd.fst ≠ key then cell xs s.snd.fst :: List.filter (fun x => decide (x ≠ key)) []
      else List.filter (fun x => decide (x ≠ key)) []'
            printf '%s\n' "$open" "case rest.rest.$path.left" "$take" \
                '⊢ List.take (s.snd.snd + 1) (s.fst.set s.snd.snd (cell s.fst s.snd.fst)) =' "$rhs" \
                "case rest.rest.$path.right" "$take" \
                '⊢ Each (s.fst.set s.snd.snd (cell s.fst s.snd.fst)) fun j v => j < s.snd.fst + 1 → s.snd.snd + 1 ≤ j → v = cell xs j' \
                "$open" "case $path.left" "$skip" '⊢ List.take s.snd.snd s.fst =' "$rhs" \
                "case $path.right" "$skip" '⊢ Each s.fst fun j v => j < s.snd.fst + 1 → s.snd.snd ≤ j → v = cell xs j' ;;
        wrong-frame)
            printf '%s\n' "$at "'Tactic `cpp_mutable` failed: unproved write outside modifies before successor' \
                'case _permission' 'a✝ : ↑s.snd < key' '⊢ Within (writes xs key) s.snd' \
                "$open" 'case rest.refine_1.right.right.right.right' 'a✝ : ¬↑s.snd < key' \
                '⊢ Each s.fst fun j v => ↑j < -1 * ↑xs.length + 2 * ↑(s.snd + 1) ∨ ↑xs.length ≤ ↑j → ↑j < key → v = ↑j' ;;
        *) exit 1 ;;
    esac
}

probe() (
    local name=$1 part=$2 spec=$3 edit=$4 rc=0
    local file=transfer.cpp module=TransferProgram program=Demo.Transfer.program
    if [[ $part = Flag ]]; then
        file=flag.cpp module=FlagProgram program=Demo.Flag.program
    fi
    local source="$mutable/$file"
    mkdir "$out/$name"
    cd "$out/$name"
    sed '/^#print axioms correct$/d' "$src/Region$part.lean" > original
    [[ $(grep -c '^cpp_discover_regions ' original) = 1 ]]
    sed "$spec" original > Reject.lean
    if [[ -n $edit ]]; then
        sed "$edit" "$source" > "$file"
        if cmp -s "$source" "$file"; then echo "unchanged $name" >&2; exit 1; fi
        timeout 60 "$cli" import "$file" "$module.lean" --name "$program" --write >import.log 2>&1
        timeout 60 lean -j1 -DElab.async=false -R . -o "$module.olean" "$module.lean" >module.log 2>&1
        [[ $(cat import.log) = "Checked $file as $program in $module.lean" && -s "$module.olean" && ! -s module.log ]]
        sha256sum "$file" "$module.lean" "$module.olean" > inputs
        export LEAN_PATH="$PWD:$LEAN_PATH"
    elif cmp -s original Reject.lean; then
        echo "unchanged $name" >&2
        exit 1
    fi
    timeout 90 lean -j1 -DElab.async=false -R . -o Reject.olean Reject.lean >diagnostic.txt 2>stderr || rc=$?
    echo "$rc" > status
    sha256sum Reject.lean diagnostic.txt stderr status >> inputs
    [[ $rc = 1 && ! -e Reject.olean && ! -s stderr ]] || {
        echo "$name: unexpected result, exit $rc" >&2
        cat diagnostic.txt stderr >&2
        exit 1
    }
    if grep -Eqi 'panic|timeout|heartbeats|kernel exception|stack overflow|recursion depth|out of memory|declaration uses .sorry.' diagnostic.txt; then
        cat diagnostic.txt >&2
        exit 1
    fi
    expected "$name" > expected.txt
    awk '
        /^⊢ / { target=1; print; next }
        target && /^  / { print; next }
        { target=0 }
        /^[^ ]+:[0-9]+:[0-9]+: |^case |^a✝ : |error: |warning: |^fatal:/ { print }
    ' diagnostic.txt > reported.txt
    diff -u expected.txt reported.txt
    printf '%s  ' "$name"
    awk 'NR == 1 {print} /^⊢ / { print; exit }' reported.txt
)

probe wrong-order Flag 's/Pairwise (· ≤ ·)/Pairwise (· ≥ ·)/' ''
probe stalled Flag '' '/else if (a\[mid\] < 2)/{n; /++mid;/d;}'
probe lost-swap Reverse '' '/^void reverse(/,/^}/ { /a\[hi\] = tmp;/d; }'
probe wrong-filter Remove '' 's/a\[i\] != key/a[i] == key/'
probe wrong-frame Frame '/^  modifies /s/(j : Int) < limit/(j : Int) > limit/' ''
