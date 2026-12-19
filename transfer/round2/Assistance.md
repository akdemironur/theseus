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

## Proposed full remeasurements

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
  "${check[@]}" --check
done
```

Run `python3 -B tests/framework_transfer_repair.py` to check rejection of
unrelated diagnostics, missing groups and double application of a correction.
