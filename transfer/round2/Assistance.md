# Second selection after the return repair

The [first pass](InitialResults.md) completed ten cases. Keep that
measurement intact. The [return regressions](Returns.md) exercise the
open caller only. A second independent problem in the initial provider
proofs affected 29 applications.

## Provider corrections

At the pinned Lean version `if_pos` and `if_neg` raise deprecation
warnings. The measurement profile treats warnings as errors. Both
[ArrayObserve](providers/array/ArrayObserve.lean) and
[DynamicBranch](providers/dynamic/DynamicBranch.lean) reproduced this
failure independently of the caller. Use `ite_eq_left` and
`ite_eq_right` at those six rewrite sites. This unblocked a further
[DynamicRecord](providers/dynamic/DynamicRecord.lean) obligation. Its
rewrite with `rfl` left the condition ambiguous. Giving the equality
the explicit type `(none : Model).isNone = true` fixes that elaboration.
The reduced rewrites and both complete provider chains passed in
isolation under the original engine.

[The helper edits](assist.py) check their occurrence counts and apply
to the original bytes. The [precommitted receipts](assisted.json)
have unchanged source and group hashes. The helper corpus, including
the methods themselves, still costs 587 files expanded over callers,
52,726 lines and 740,371 tokens. The explicit equality adds 130 tokens
over ten copies. The cost includes unchanged helpers and blocked proofs.

## Replaying the full selection

Both runs used the [third engine](../../docs/FrameworkSnapshots.md#third-snapshot).
The [unchanged plans](recheck-results.json) now pass all 39 open
callers and 39 controls. The three nested returns and the related
negative claims closed. With 29 unchanged helper failures and 146
blocked dependencies, only ten cases completed. Of 908 groups, 694
passed positively. The [assisted plans](assisted-results.json)
completed all 39 cases with 869 positive groups and 39 matched controls.

| Family | Cases | Original plan complete | Assisted complete | Recheck s | Assisted s | Assisted median s | Assisted max s |
|---|---:|---:|---:|---:|---:|---:|---:|
| BandLatch | 10 | 0 | 10 | 583.62 | 900.22 | 89.00 | 98.91 |
| Echo | 10 | 0 | 10 | 738.64 | 1,291.71 | 128.69 | 140.32 |
| Deposit | 10 | 10 | 10 | 1,250.82 | 1,159.33 | 115.82 | 123.30 |
| Pricing | 9 | 0 | 9 | 1,268.84 | 1,524.64 | 169.17 | 177.37 |
| Total | 39 | 10 | 39 | 3,841.92 | 4,875.90 | | |

Times sum measured proof commands. The jobs overlapped other development
runs and completed different amounts of work. Use the serial
[reproduction](../../docs/FrameworkAcceptance.md) for comparisons.
The 35 distinct provider inputs cost 42,467 tokens on the recheck and
42,480 with assistance. The 39 completed cases include the ten that
already passed. Neither new run earned automatic credit.

Each run independently checked 429 observation stages including 39
complete coalesced searches, 39 final inventories and 156 native
observations. All passed. No new semantic disagreement occurred.

## Reproduction

Use the original [first-pass](FirstPass.md) directory as `old`. Run from
the current repository root, with Clang 22, GCC 15 and one Lean worker.
The recheck keeps the original proof plan and must still reproduce
all 29 deprecation diagnostics. The assisted trial must complete all
908 groups including 39 negative controls. Neither earns any new
first-attempt credit.

```bash
set -euo pipefail
export LEAN_NUM_THREADS=1 CXX=g++ CLANGXX=clang++-22
export THESEUS="$PWD/.lake/build/bin/theseus"
meter=scripts/framework_evaluate.py
for mode in recheck assisted; do
  d=$(mktemp -d)
  cp -R "$old"/{frozen,attempt,first} "$d/"
  mkdir "$d/observed"
  python3 -B "$meter" freeze "$d/frozen/sources" "$d/observed/frozen"
  plan="$d/attempt"
  flags=(--recheck "$d/first")
  if [[ "$mode" == assisted ]]; then
    python3 -B transfer/round2/assist.py "$d"
    plan="$d/assisted-attempt"
    flags=(--complete)
  fi
  for op in run check; do
    python3 -B "$meter" "$op" "$plan" "$d/$mode" "${flags[@]}"
  done
  for op in run check; do
    python3 -B transfer/round1/observations.py "$op" "$d/observed/frozen" "$d/observed/observations"
  done
  check=(python3 -B scripts/framework_transfer_repair.py "$mode" "$d" "$d/result.json")
  "${check[@]}"
  "${check[@]}" --check --compare "transfer/round2/$mode-results.json"
done
```

Run `python3 -B tests/framework_transfer_repair.py` to check rejection of
unrelated diagnostics, missing groups and double application of a correction.
