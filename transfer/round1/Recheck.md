# Rechecking the same proof files

These developer measurements keep the [original trials](InitialResults.md)
and all their source, model, proof and control bytes. Neither follow-up
earns first-pass credit. Both rechecks used one Lean worker, the original
25 million heartbeat limit per command and 240 seconds per stage. Other
development jobs ran concurrently. The table gives measured elapsed time
summed over stages, including failed attempts and excluding project builds.

| Engine | Open callers | Controls matched | Provider outcomes | Linked | All stage seconds | Median caller seconds | Largest caller RSS (KiB) |
| --- | ---: | ---: | --- | ---: | ---: | ---: | ---: |
| [Initial](InitialResults.md) | 17/39 | 20/39 | 48 syntax failures | 0/39 | 889.10 | 4.77 | 1,822,328 |
| Return repair `0021821` | 36/39 | 39/39 | 48 syntax failures | 0/39 | 1,153.76 | 9.11 | 1,835,648 |
| [Second freeze](../../docs/FrameworkSnapshots.md#second-snapshot) | 36/39 | 39/39 | 48 open implementations | 0/39 | 1,016.20 | 8.26 | 1,840,668 |

The repairs cover a terminal literal and a return of an initialized scalar
outside the current object scope. All ten Lag callers and the nine
previously unresolved Ticket callers now pass. All ten RecordPair callers
and six combined callers still pass. The three remaining combined programs
fail because their unchanged named binders are unused on the selected path.
The compiler warning policy is unchanged. The negative controls do not
have those binders. Each now reaches the intended false equality. A
successful caller incurs audit and replay work absent from an early
elaboration failure. Treat the timing change accordingly.

The second engine exposes a realization, cleanup, constructor, mutation
and observation obligation at each provider. The 240 remaining premises
are genuine mathematical and implementation work. The resulting ledger
has 201 passing groups, 39 matched controls, 48 unresolved providers,
three unused-binder failures and 78 blocked link and safety groups. The
39 witnesses are independent of implementation success.

## Reproduce

Preserve `work` from the [v1 run](FirstPass.md). In a built export of
the [second engine](../../docs/FrameworkSnapshots.md#second-snapshot), point `THESEUS`
at that build, then run the following. The clean acceptance stage
`v2-recheck` verifies the result and the precise missing premises.
Use the engine at `0021821dc907302fece0d4bb2a13ea97fa5a5b50` and a distinct
destination for the intermediate recheck. Only the final repair is a
required fresh acceptance stage.

```sh
set -eu
export LEAN_NUM_THREADS=1 THESEUS="$PWD/.lake/build/bin/theseus"
for op in run check
do
  python3 -B scripts/framework_evaluate.py "$op" "$work/attempt" "$work/repaired" --recheck "$work/first"
done
for op in run check
do
  python3 -B transfer/round1/regression.py "$op" "$work/repaired-mini" --repaired
done
```

The three reduced replays all pass with the targeted false-result
controls. The repaired minima also use the explicit unused-binder
convention. They are separate from the 39 unchanged attempts.
The [assisted plan](Assistance.md) charges the representation and
implementation proofs in full.

## Replaying both plans on the third engine

An isolated build of the [third freeze](../../docs/FrameworkSnapshots.md#third-snapshot)
replayed the original and assisted proofs without regenerating either.
The [reader](../../scripts/framework_accept_round1.py) matched all group
outcomes against the earlier recheck and assisted ledger respectively.
It checked proof bytes, parent receipts and diagnostics as well as totals.

| Round-one plan | Groups | Pass | Controls matched | Unsolved providers | Other failures | Blocked | Complete cases | Proof seconds |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| Original | 369 | 201 | 39 | 48 | 3 | 78 | 0 | 1,087.32 |
| Assisted | 906 | 867 | 39 | 0 | 0 | 0 | 39 | 4,862.36 |

The three original caller failures still report unused binders. Each
provider attempt still leaves five mathematical obligations. The
assisted plan includes 537 helper groups. Both rows earn zero new
automatic credit. Times sum measured group commands in development.
Other trials ran concurrently, so use the serial
[acceptance run](../../docs/FrameworkAcceptance.md) for comparison.
