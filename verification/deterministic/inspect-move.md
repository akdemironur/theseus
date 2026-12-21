# Inspect one moved return expression

[MovedRead](../../tests/framework/inspection/MovedRead.lean) selects
`_Z5awardRi` at native function position 0 in the two public translations.
Both take `int&` and return `score * 2`. The selected operand is the whole
multiplication at `[1,0]` from the function body. The first child index
selects the return after the assignment.

[MovedReplay](../../tests/framework/inspection/MovedReplay.lean) puts both
expressions under the single proof `Theseus.Tests.MovedRead.pair`. Both
required children have the user label `award.return`.

| Source root | Recorded source points | Proof child | Local site evidence |
|---|---|---|---|
| `original` | [award.hpp](../../examples/library/award.hpp) 5:10 to 5:18 | `[0]` | `atPrior` under `[0,0]` |
| `relocated` | [moved.hpp](../../tests/framework/diagnostics/moved.hpp) 7:10 to 7:18 | `[1]` | `atMoved` under `[1,0]` |

The [inspection](inspect.md) report separates source paths from proof paths.
The typed `Occurrence.At` local carries the program, selected key, signature,
position, source root and path. The generic `declaration` field is null for
this indexed rule. `rejectExchange` proves that swapping the two operands
cannot produce either required native binding. The first failed trial
(index 1) tries to apply the original binding to the moved expression.

## Read the missing obligation

Let `x` be the current score after the assignment. The caller supplies
lookup of the reference, `Fits (x*2)`, and ownership of a live signed cell
at the given address and generation alongside an arbitrary frame `F`.
The proof uses heap agreement and both operand orders. It returns the
doubled value, unchanged memory, empty event word, the same cell and
the entire frame. This cut starts after the store and ends before the
return jump. The earlier [paired diagnosis](applications/paired.md)
covers the reference contract.

* Three `#cpp_probe_vc` reports at 7:10 leave one, one and zero residuals,
  respectively, with zero extraneous goals. With just the original rule
  registered, the entire moved expression remains. With the moved rule
  restored and only the frame available, the first obligation is
  `Take F (integer γ a g x) F`. Neither open result refutes the program.
* The 11 inspection trials include disabling the actual registration with
  permission available (index 6), omitting the extraction proof (7), and
  weakening away just the ticket before resource search (9). Trial 10
  closes the original extraction at `[1,0,0]` with `cpp_reserve`.
* The only remaining snapshot equals the original `[0,0]` snapshot,
  including its telescope. An explicit `cpp_replay "award.return"` then
  finishes the parent. The standalone `one` uses the same indexed goal
  and parent telescope for the right conjunct.
* [MovedAudit](../../tests/framework/inspection/MovedAudit.lean) checks
  that type comparison, counts two direct site selections and resolutions
  and one use of each rule in the parent. Its dependency checks exclude
  the standalone proof from the parent, both previous diagnostic proofs
  and the weakening from either repaired result.

## Focused reproduction

Use a built project and the existing public support objects from the
[panel script](../../tests/framework/diagnostics/panel.sh). Set `support`
to the absolute directory containing `Moved.olean` and the common
`tests/framework` tree with `KernelDeps`, `diagnostics/Probe` and
`diagnostics/Site`. The translated name is `Theseus.Tests.Diagnostics.shifted`.
Choose an empty absolute directory `out` and run from the repository root.

```sh
set -eu
export LEAN_NUM_THREADS=1
export LEAN_PATH="$out:$support:$(lake env printenv LEAN_PATH)"
src=tests/framework/inspection
set -- MovedRead MovedReplay MovedAudit
for mod in "$@"
do
  lean -j1 -DElab.async=false -R "$src" -o "$out/$mod.olean" \
    "$src/$mod.lean" > "$out/$mod.log"
done
leanchecker -v "$@"
```

The three new modules received named replay acknowledgements. The ten
printed assumption inventories used only `propext`, `Classical.choice`
and `Quot.sound`. The following smoke check reads the diagnostic reports.

```sh
python3 -IB - "$out/MovedReplay.log" <<'PY'
import json, sys
with open(sys.argv[1]) as data:
    a, b, c, trace = [json.loads(row) for row in data if row.startswith("{")]
assert [r["cause"] for r in (a,b,c)] == ["no-applicable-rule","missing-precondition","none"]
assert all(r["site"] == "tests/framework/diagnostics/moved.hpp:7:10" for r in (a,b,c))
assert b["first"].startswith("Take ") and "integer" in b["first"]
t = trace["trials"]
assert len(t) == 11 and trace["firstFailure"] == 1
assert [r["before"]["path"] for r in t[1:3]] == [[1],[0]]
assert t[1]["before"]["parent"] == t[2]["before"]["parent"]
assert all(r["before"]["label"] == "award.return" for r in t[1:])
assert "no-applicable-rule" in t[6]["failure"] and "missing-precondition" in t[7]["failure"]
assert t[6]["before"] == t[7]["before"] == t[8]["before"]
assert "cannot extract" in t[9]["failure"] and t[9]["before"] == t[10]["before"]
assert t[10]["committed"] and trace["remaining"] == [t[5]["before"]]
PY
```

This is an authored public development comparison. It reuses installed
translations and support objects. It provides no blinded score or automatic
proof transfer across edits.
