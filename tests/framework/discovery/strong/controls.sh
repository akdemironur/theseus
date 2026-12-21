#!/usr/bin/env bash
# From a built checkout, with StrongDiscover and Program on LEAN_PATH.
# Only translate the changed C++ sources. Never run the mutants.
set -euo pipefail
cli=$1 out=$2 src=$3
[[ $cli = /* && -x $cli && $out = /* && $src = /* && -n ${LEAN_PATH:-} ]]
mkdir "$out"
export LEAN_NUM_THREADS=1 LEAN_ABORT_ON_PANIC=1
search="$src/../../scalar/search.cpp"
general="$src/../development.cpp"
sha256sum "$cli" "$search" "$general" "$src"/Strong{Count,Lower,Classify}.lean > "$out/inputs"
printf '%s\n' "$LEAN_PATH" > "$out/path"

for part in Count Lower Classify; do
    sed '/^$/d; /^#print/d' "$src/Strong$part.lean" > "$out/$part"
    [[ $(grep -c '^cpp_discover_scalar ' "$out/$part") = 1 ]]
done

# Match the command location and the ordered errors, case names and goals.
# An exit residual alone cannot stand for the one-past read or overflow.
expected() {
    local at='Reject.lean:4:0: error:'
    local unsolved="$at unsolved goals" equal='case rest.rest.exit.same'
    local count='⊢ ↑s.snd.snd = ↑(List.count key xs)'
    local bound="$at "'Tactic `cpp_discover_scalar` failed: unproved signed arithmetic bound before successor'
    case $1 in
        wrong-count) printf '%s\n' "$unsolved" "$equal" '⊢ ↑s.snd.snd = ↑(List.countP (fun x => decide (x < key)) xs)' ;;
        wrong-cut)
            # No named cut diagnostic yet. Pin the full arithmetic residual on
            # this toolchain, including the observed cut and midpoint.
            grep -Fxq ' b := ↑(observation xs key)' diagnostic.txt
            grep -Fxq ' g := ↑(s.snd.snd.fst - s.snd.fst) / 2' diagnostic.txt
            echo '7a5d1c108345555cbcf2dfea5ed7507aba3730b5a380e4b8c98da5ee4450a4a1  diagnostic.txt' | sha256sum --quiet -c -
            echo "$at omega could not prove the goal:" ;;
        no-order) printf '%s\n' "$at "'Tactic `assumption` failed' '⊢ List.Pairwise (fun x1 x2 => x1 ≤ x2) xs' ;;
        flipped) printf '%s\n' "$unsolved" "$equal" "$count" ;;
        stalled) echo "$at scalar discovery failed: no strict decrease found within 228 natural and 0² paired candidates" ;;
        one-past) printf '%s\n' "$unsolved" 'case lhs.read' '⊢ s.snd.fst + 1 < xs.length' \
            "$unsolved" "$equal" "$count" ;;
        overflow)
            grep -Fxq 'dom : xs.length ≤ 2147483648' diagnostic.txt
            printf '%s\n' "$bound" 'case room' '⊢ Fits (↑s.snd.snd + 1)' \
                "$bound" 'case room' '⊢ Fits (↑s.snd.fst + 1)' "$unsolved" "$equal" "$count" \
                'case rest.rest.exit.fits.right' '⊢ ↑s.snd.snd ≤ 2147483647' ;;
        writes) echo "$at array write in read-only body" ;;
        *) exit 1 ;;
    esac
}

probe() (
    local name=$1 part=$2 spec=$3 edit=$4 rc=0
    local source=$search file=search.cpp module=Program program=Demo.program
    if [[ $part = Classify ]]; then
        source=$general file=development.cpp module=Development program=Examples.program
    fi
    mkdir "$out/$name"
    cd "$out/$name"
    sed "$spec" "$out/$part" > Reject.lean
    if [[ -n $edit ]]; then
        sed "$edit" "$source" > "$file"
        if cmp -s "$source" "$file"; then echo "unchanged $name" >&2; exit 1; fi
        timeout 60 "$cli" import "$file" "$module.lean" --name "$program" --write >import.log 2>&1
        timeout 60 lean -j1 -DElab.async=false -R . -o "$module.olean" "$module.lean" >module.log 2>&1
        [[ $(cat import.log) = "Checked $file as $program in $module.lean" && ! -s module.log ]]
        sha256sum "$file" "$module.lean" "$module.olean" > inputs
        export LEAN_PATH="$PWD:$LEAN_PATH"
    elif cmp -s "$out/$part" Reject.lean; then
        echo "unchanged $name" >&2
        exit 1
    fi
    timeout 90 lean -j1 -DElab.async=false -R . Reject.lean >diagnostic.txt 2>&1 || rc=$?
    echo "$rc" > status
    sha256sum Reject.lean diagnostic.txt status >> inputs
    [[ $rc = 1 ]] || { echo "$name: unexpected exit $rc" >&2; exit 1; }
    if grep -Eqi 'panic|timeout|heartbeats|kernel exception|stack overflow|recursion depth|out of memory|declaration uses .sorry.' diagnostic.txt; then
        cat diagnostic.txt >&2
        exit 1
    fi
    expected "$name" > expected.txt
    grep -E '(^[^ ]+:[0-9]+:[0-9]+: |^case |^⊢ |error: |warning: |^fatal:)' diagnostic.txt > reported.txt
    diff -u expected.txt reported.txt
    printf '%s  ' "$name"
    head -n1 reported.txt
)

probe wrong-count Count 's/xs.count k/xs.countP (fun x => decide (x < k))/' ''
probe wrong-cut Lower 's/k ≤ x/k < x/' ''
probe no-order Lower 's/ ∧ xs.Pairwise (· ≤ ·)//' ''
probe flipped Count '' 's/data\[i\] == key/data[i] != key/'
probe stalled Count '' 's/++i;/i = i;/'
probe one-past Count '' 's/data\[i\]/data[i + 1]/'
probe overflow Count 's/2147483647/2147483648/' ''
probe writes Classify '' '/^int classify(/,/^}/s/--i;/--i; p[i] = k;/'
