#!/usr/bin/env bash
# Run from a built checkout with Program and the shared inference modules on LEAN_PATH.
set -euo pipefail
cli=$1
out=$2
input=$3
specs=$(cd "$(dirname "$0")" && pwd)/Automatic.lean
[[ $cli = /* && $out = /* && $input = /* && -n $LEAN_PATH ]]
mkdir "$out"
export LEAN_NUM_THREADS=1
sed -e '/namespace Demo.Auto.Lower/,$d' -e '/^#print/d' "$specs" > "$out/count"
sed -e '/namespace Demo.Auto.Count/,/end Demo.Auto.Count/d' -e '/^#print/d' "$specs" > "$out/lower"

reject() (
    local name=$1 fn=$2 why=$3 spec=$4 edit=$5 rc=0
    mkdir "$out/$name"
    cd "$out/$name"
    sed "$spec" "$out/$fn" > Reject.lean
    if [[ -n "$edit" ]]; then
        sed "$edit" "$input" > search.cpp
        ! cmp -s "$input" search.cpp || exit 1
        "$cli" import search.cpp Program.lean --name Demo.program --write > import.log
        lean -j1 -DElab.async=false -R . -o Program.olean Program.lean
        export LEAN_PATH="$PWD:$LEAN_PATH"
    else
        ! cmp -s "$out/$fn" Reject.lean || exit 1
    fi
    lean -j1 -DElab.async=false -R . Reject.lean > diagnostic.txt 2>&1 || rc=$?
    echo "$rc" > status
    [[ $rc = 1 ]] && grep -Fq "error: $why" diagnostic.txt ||
        { cat diagnostic.txt >&2; exit 1; }
    printf '%s  ' "$name"
    grep -m1 -F "error: $why" diagnostic.txt
)
reject wrong-count count 'prefix update disagrees with the path' \
    's/xs.count k/xs.countP (fun x => decide (x < k))/' ''
reject wrong-cut lower 'the result predicate must partition' 's/k ≤ x/k < x/' ''
reject no-order lower 'monotonicity requires a sorted view' 's/ ∧ xs.Pairwise (· ≤ ·)//' ''
reject flipped count 'prefix update disagrees with the path' '' 's/data\[i\] == key/data[i] != key/'
reject lost-index lower 'invariant preservation' '' 's/hi = mid;/hi = mid - 1;/'
reject stalled count 'strict decrease' '' 's/++i;/i = i;/'
reject one-past count 'array index bound' '' 's/data\[i\]/data[i + 1]/'
