# Two compiled edit histories

The [fixed edit comparison](../choice/observer.md) rebuilds a changed
hit and a saved pointer. This diagnostic adds two small edit sequences
on the same public headers. The generator applies each change to the
preceding version in its own sequence and compiles each translation.
The [independent client](../../../tests/framework/maintenance/MaintenanceClient.lean)
reads the selected object twice under its caller's frame. Both reads
together consume two slots. Its ownership, support and result are
preserved at all five versions.

| Import | Actual change from the previous version | Local proof decision |
|---|---|---|
| HistBind | Rename `key` to `needle` in the included `hit_count` header. The local IDs stay fixed. | Reopen the original miss proof and rebuild the increment at columns 24 and 26. |
| HistMove | Move the function down one line. Leave the materializing calls in place. | The comparison moves from 22:9 to 23:9. The old trace fails even though the signature is stable. |
| HistCompare | Replace `!=` with `==` in the body of `Position::operator!=`. | The selected object specialization still calls the same key. Only recording the caller would miss this edit. The lookup rejects the old body. |
| HistLayout | Starting from B, move `get` above the destructor. | Reselect `get` at 1 and the destructor at 2. Reprove the observer with the current expression. The original reset trace fails. |
| HistDrop | Empty the destructor. Keep its name and exception specification. | The getter still links. The original reset trace and the new layout's candidate both fail. |

## Checked scope

[HistoryCount](../../../tests/framework/history/HistoryCount.lean)
uses the actual lowered signed-pointer body at position 9. Both
branches establish the indexed cursor, counter, bounds and zero extra
slots. The [audit](../../../tests/framework/history/HistoryAudit.lean)
checks the stored proof bytes and follows `Plan.Checked.use` through
both conjunction eliminations into the miss branch. A negative control
inlines the proof at the call site and leaves the original binding unused.
The modified term typechecks but fails the dependency check.
The input has one element and an arbitrary key so either branch can run.
The move test stops at conservative invalidation.

[HistoryOperator](../../../tests/framework/history/HistoryOperator.lean)
selects the signed record specialization at position 11. Both whole
caller functions agree. The trace adds the lookup from the guard at
`[1,0]`. Applying each selected binary operator to positions zero and
one past a live one-element array gives 1 and 0 respectively. This
distinguishes the primitive operations. No full execution of the
changed loop is needed or claimed.

[HistoryDestructor](../../../tests/framework/history/HistoryDestructor.lean)
uses the reset plan. After relocation the deletion is at 13:27. The
next edit leaves the entire reset function and every other plan read
fixed, while removing the deletion. The layout candidate records reads
only. It carries no proof that the relocated destructor cleans up.
[HistoryInstall](../../../tests/framework/history/HistoryInstall.lean)
and [HistoryReads](../../../tests/framework/history/HistoryReads.lean)
separately link the getters. A uses the abstract proof under current
bindings. B's new read proof is reused after the deletion disappears.
The observer makes no claim about subsequent destruction.

## Reproduction

Use the [pair reference](../pair/README.md) as `ref`, and the same
pinned installation and public [reuse inputs](../pair/reuse.md).
Keep `current`, `reuse`, `receipts` and `proofs` from the
[probes](../choice/probes.md), `p` with `OldGetter.olean` from the
[observer comparison](../choice/observer.md) and `nodes` from the
[node export](../../../tests/framework/proofdata-export/README.md).
Use new absolute external paths `versions` and `links`.

```bash
set -eu
tools=verification/deterministic/maintenance
python3 -IB "$tools/history.py" "$ref" "$versions"
python3 -IB "$tools/history_check.py" "$ref" "$versions"
python3 -IB "$tools/history_test.py" "$ref" "$versions"
mkdir "$links"
cp "$nodes/count.dag.json" "$links/"
export LEAN_NUM_THREADS=1
export LEAN_PATH="$links:$versions/oleans:$p:$current/objects:$reuse/objects:$receipts:$proofs/objects"
set -- HistoryReads HistoryCount HistoryOperator HistoryInstall HistoryDestructor HistoryAudit
for m
do
  cp "tests/framework/history/$m.lean" "$links/"
  lake env lean -j1 -DElab.async=false -R "$links" -o "$links/$m.olean" "$links/$m.lean"
done
lake env leanchecker -v HistBind HistMove HistCompare HistLayout HistDrop "$@"
```

The [reader](history_check.py) checks the retained source versions,
translation differences and command records. Three stale reads of
successive versions failed and [eleven mutations](history_test.py)
of the records were rejected. The Lean modules cover 14 named
assumption reports and 11 distinct replay acknowledgements. The
strengthened audit was checked separately after the initial group. The compiler,
importer, recorded inputs and local installation are trusted here.
These are additional semantic controls. The sequence does not measure
Lake cache hits, paired savings or the cost of a full rebuild.
