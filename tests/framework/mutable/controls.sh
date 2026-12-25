#!/usr/bin/env bash
# Run from the built checkout with the mutable framework and the positive
# translations on LEAN_PATH. Import C++ mutations without executing them.
set -euo pipefail
cli=$1
out=$2
src=${3:-$(cd "$(dirname "$0")" && pwd)}
[[ $cli = /* && $out = /* && $src = /* && -n $LEAN_PATH ]]
prefix=$(lean --print-prefix)
export PATH="$prefix/bin:$PATH" LEAN_NUM_THREADS=1
mkdir "$out"

# Keep the first error and its first goal only. In particular, a later
# unsolved goal from Lean's error recovery cannot satisfy the control.
primary() {
    awk '
        NR == 1 { print; next }
        /^Reject[.]lean:/ { exit }
        /^case / { if (seen++) exit; print }
        /^⊢ / { goal=1 }
        goal && NF { $1=$1; printf "%s%s", sep, $0; sep=" " }
        END { if (goal) print "" }
    ' diagnostic.txt
}

reject() (
    local name=$1 target=$2 spec=$3 edit=$4 why=$5 path=$6 goal=$7 rc=0
    mkdir "$out/$name"
    cd "$out/$name"
    sed '/^#print/d' "$src/$target.lean" > Original
    sed "$spec" Original > Reject.lean
    [[ $(grep -c '^cpp_mutable program ' Reject.lean) = 1 ]]
    if [[ -n $spec ]]; then
        ! cmp -s Original Reject.lean || exit 1
    fi
    if [[ -n $edit ]]; then
        local cpp=transfer.cpp mod=TransferProgram key=Demo.Transfer.program
        if [[ $target = Frame ]]; then cpp=frame.cpp; mod=FrameProgram; key=Demo.Frame.program; fi
        sed "$edit" "$src/$cpp" > "$cpp"
        ! cmp -s "$src/$cpp" "$cpp" || exit 1
        local args=(import "$cpp" "$mod.lean" --name "$key")
        "$cli" "${args[@]}" --write > import.log
        "$cli" "${args[@]}" > freshness.log
        lean -j1 -DElab.async=false -R . -o "$mod.olean" "$mod.lean" > compile.log
        [[ -s "$mod.olean" ]]
        export LEAN_PATH="$PWD:$LEAN_PATH"
    fi
    lean -j1 -DElab.async=false -R . -o Reject.olean Reject.lean > diagnostic.txt 2> stderr || rc=$?
    echo "$rc" > status
    [[ $rc = 1 && ! -e Reject.olean && ! -s stderr ]] ||
        { cat diagnostic.txt stderr >&2; exit 1; }
    echo "Reject.lean:7:0: error: $why" > expected
    if [[ -n $path ]]; then
        printf 'case %s\n⊢ %s\n' "$path" "$goal" >> expected
    fi
    primary > actual
    diff -u expected actual
    printf '%s  %s\n' "$name" "${goal:-$why}"
)

open='unsolved goals'
bounds='Tactic `cpp_mutable` failed: unproved index or allocation bound before successor'
body='rest.rest.rest.body.«transfer.cpp:5:12»'
reject false-post Flag 's/v = .unit/v = .num 0/' '' "$open" \
    'rest.rest.rest.rest.exit.«flag.cpp:7:12».ok.right.left' 'Value.unit = Value.num 0'
reject wrong-invariant Reverse 's/lo + hi = xs.length/0 < lo ∧ lo + hi = xs.length/' '' "$open" \
    'rest.rest.rest.initial.«transfer.cpp:5:12».right.left' '0 < 0'
reject constant-rank Reverse 's/lo hi _ => hi - lo/_ _ _ => 0/' '' "$open" \
    'rest.rest.rest.guard.«transfer.cpp:5:12».safe' '↑s.snd.snd.fst > ↑s.snd.fst ↔ 0 < 0'
reject bad-read Reverse '' 's/tmp = a\[lo\];/tmp = a[n];/' "$bounds" \
    "$body.rest.rhs.read" 'xs.length < s.fst.length'
reject bad-write Reverse '' 's/a\[hi\] = tmp;/a[n] = tmp;/' "$bounds" \
    "$body.rest.rest.rest.index" 'xs.length < s.fst.length'
reject lost-store Reverse '' 's/a\[hi\] = tmp;/a[hi] = a[lo];/' "$open" \
    "$body.rest.rest.rest.rest.rest.refine_1.right.right.right.left" \
    '((s.fst.set s.snd.fst (cell s.fst (s.snd.snd.fst - 1))).set (s.snd.snd.fst - 1) (cell (s.fst.set s.snd.fst (cell s.fst (s.snd.snd.fst - 1))) s.snd.fst)).Perm xs'
reject overflow Reverse '' 's/tmp = a\[lo\];/tmp = 2147483647; ++tmp; tmp = a[lo];/' \
    'Tactic `cpp_mutable` failed: unproved signed arithmetic bound before successor' \
    "$body.rest.rest.room" 'Fits (2147483647 + 1)'
reject wrong-filter Remove '' 's/a\[i\] != key/a[i] == key/' "$open" \
    'rest.rest.rest.refine_1.right.right.right.right.left' \
    'List.take (s.snd.snd + 1) (s.fst.set s.snd.snd (cell s.fst s.snd.fst)) = List.filter (fun x => decide (x ≠ key)) (List.take (s.snd.fst + 1) xs)'
reject outside Frame '' '/data\[cursor\] = cursor;/a\
        else data[cursor] = data[cursor];' \
    'Tactic `cpp_mutable` failed: unproved write outside modifies before successor' \
    '_permission' 'Within (writes xs key) s.snd'
reject stalled Fill '' '/^int fill_count/,/^}/ { s/++i;/i = i;/; s/++hits;/hits = hits;/; }' \
    'strict decrease' 'rest.rest.refine_2' 'xs.length - s.snd.fst < xs.length - s.snd.fst'
# Select the new ABI key so the unsupported signature reaches the analyzer.
reject signature Reverse 's/_Z7reversePii"/_Z7reversePiiii"/' \
    's/void reverse(int\* a, int n)/void reverse(int* a, int n, int x, int y)/;s/reverse(values, 5);/reverse(values, 5, 0, 0);/' \
    'mutable analysis failed: expected one or two integer arguments alongside the pointer' '' ''
