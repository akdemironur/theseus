#!/usr/bin/env bash
# From the project root with Program, TransferProgram and both discovery commands on LEAN_PATH.
set -euo pipefail
src=$(cd "$(dirname "$0")" && pwd)
out=${1:?provide a new control directory}
test -n "${LEAN_PATH:-}"
mkdir "$out"
export LEAN_ABORT_ON_PANIC=1 LEAN_NUM_THREADS=1
printf '%s\n' "$LEAN_PATH" > "$out/path"

reject() {
    local test=$1 provider=$2 change=$3 first=$4 rc=0
    local work="$out/$test"
    mkdir "$work"
    sed -e '/^#print axioms/d' "$src/$provider.lean" > "$work/positive"
    sed "$change" "$work/positive" > "$work/Reject.lean"
    if cmp -s "$work/positive" "$work/Reject.lean"; then exit 1; fi
    (cd "$work" && lean -j1 -DElab.async=false -Dtrace.Theseus.discovery.search=true Reject.lean) \
        > "$work/log" 2> "$work/stderr" || rc=$?
    echo "$rc" > "$work/status"
    [[ "$rc" = 1 && ! -s "$work/stderr" ]]
    if grep -Eiq 'panic|heartbeats|timeout|kernel exception|stack overflow|recursion depth|out of memory|sorry' "$work/log"; then
        exit 1
    fi
    # Require both the first failed candidate and every final residual.
    awk '/^\[Theseus.discovery.search\]/ { inside=($0 ~ / rejected 1 Reject\.lean:/) }
         inside { print }' "$work/log" > "$work/first"
    grep -Fx "    ⊢ $first" "$work/first"
    awk '/^Reject\.lean:.*: error:/ { final=1 }
         final && (/^(Reject\.lean:|case |⊢ )/ || more) { print; more=/=>$/ }' \
        "$work/log" > "$work/errors"
    diff -u - "$work/errors"
}

reject length ConjunctRead 's/0 < a.length/1 < a.length/' '1 < s.fst.length' <<'END'
Reject.lean:7:0: error: unsolved goals
case rest.rest.exit.ok.right.right.left
⊢ 1 < s.fst.length
case rest.rest.exit.ok.right.right.right
⊢ ↑s.snd.snd = ↑(List.count key xs)
END
reject count ConjunctRead 's/xs.count k/xs.count k + 1/' '↑0 = ↑0 + 1' <<'END'
Reject.lean:7:0: error: unsolved goals
case rest.rest.exit.ok.right.right.right
⊢ ↑s.snd.snd = ↑(List.count key xs) + 1
END
reject cells ConjunctWrite 's/x = j/x = j + 1/' \
    'Each (s.fst.set s.snd.fst ↑s.snd.fst) fun j v => ↑j < ↑(s.snd.fst + 1) ∨ ↑xs.length ≤ ↑j → v = ↑j + 1' <<'END'
Reject.lean:7:0: error: unsolved goals
case rest.rest.refine_1.right.right.right.right.right.left
⊢ Each (s.fst.set s.snd.fst ↑s.snd.fst) fun j v => 0 ≤ ↑j → ↑j < ↑xs.length + -2 * ↑(s.snd.fst + 1) → v = cell xs j
case rest.rest.refine_1.right.right.right.right.right.right
⊢ Each (s.fst.set s.snd.fst ↑s.snd.fst) fun j v => ↑j < 0 ∨ ↑xs.length + -2 * ↑(s.snd.fst + 1) ≤ ↑j → v = ↑j + 1
Reject.lean:7:0: error: unsolved goals
case rest.refine_1.right.right.right.right.right.left
⊢ Each (s.fst.set s.snd.fst ↑s.snd.fst) fun j v => 0 ≤ ↑j → ↑j < ↑xs.length + -2 * ↑(s.snd.fst + 1) → v = cell xs j
case rest.refine_1.right.right.right.right.right.right
⊢ Each (s.fst.set s.snd.fst ↑s.snd.fst) fun j v => ↑j < 0 ∨ ↑xs.length + -2 * ↑(s.snd.fst + 1) ≤ ↑j → v = ↑j + 1
END
