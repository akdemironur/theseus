# Numeric progress and ownership during partial list deletion

Use `Theseus.Tests.OwnedProgress.generated` for the selected
[`drain_until`](../../tests/framework/partial/list.hpp#L47) method.
It proves the same open indexed invocation as `JointPartial.drainUntil`
and `JointPartial.inferred`. Given a live list, an ordinary continuation
and a borrowed key outside the list footprint, supply room for `2*d + 2`
slots, where `d` is the length of the prefix before the first match.
The result returns unit silently, restores the key ticket and the caller
frame, retires the prefix and returns the identified suffix unchanged.

## Combining the two inferences

* [OwnedProgress](../../tests/framework/synthesis/OwnedProgress.lean)
  locates the loop at `[0,0]` under the selected method. The supplied
  profile advances by one node, spends two slots per back edge and
  permits early exit. The `constrained` method of
  [Propagation](../../Theseus/Framework/Propagation.lean) searches
  triples of relative upper bound, stride and payment. It selects
  `[cap 0, stride 1, slots 2]`. The universal checker establishes
  initiation, preservation and decreasing distance for every legal move.
  The distance coordinate is paid slots divided by two. Its independent
  tick is input length minus remaining length.
* `balance` threads any valid numeric prefix through the actual guarded
  cost rows. At a match or end the payment equation accounts for the
  earlier steps. At a miss the generated step advances both coordinates.
  `live` uses the resulting table cost to fit the initial activation.
* [OwnedProgressWalk](../../tests/framework/synthesis/OwnedProgressWalk.lean)
  runs one `While.account` induction on the imported loop. It uses that
  distance rank, the remaining table bill, ownership of the current list,
  the history of transfers and the accumulated physical edit script.
  `LocalPrimitive.verified` combines the [edit rows](../../tests/framework/PhysicalPartial.lean)
  with test and body executions justified by the local room equations below. The final
  `more()` test spends one slot even when short-circuiting. The activation
  takes the other slot outside the back-edge total.
* [OwnedProgressInvoke](../../tests/framework/synthesis/OwnedProgressInvoke.lean)
  derives the return count from the payment projection, the actual last
  bill and the identified suffix. `impact` projects the receiver writes
  and the ordered root, data and link releases of every consumed node.
  `Frame.gone` proves their absence in the terminal activation. The
  prior-block laws carry this through retirement. `Summary.protect`
  supplies the outside frame. Execution and ownership use one endpoint.

The [search comparison](physical-synthesis.md) pays two or three on its
last test. Those terminal constants in `Propagation.charge` are incorrect
for deletion. This application uses only the numeric back-edge laws and
takes terminal payment from the guarded physical row.

## Checks

The [cases](../../tests/framework/synthesis/OwnedProgressCases.lean)
keep a second caller integer at generation two, including its ticket,
for every permitted argument order. These are open-call witnesses.

| Input values | Key | Remaining values | Total slots |
| --- | ---: | --- | ---: |
| 1, 3, 7 | 1 | 1, 3, 7 | 2 |
| 1, 3, 7 | 7 | 7 | 6 |
| 1, 3, 7 | 9 | empty | 8 |
| empty | 7 | empty | 2 |

The immediate match has positive rank. Adding an odd slot to a valid
prefix leaves the rounded distance unchanged but violates payment.
Changing the pace or fee invalidates the numeric proposal. Charging
zero at a hit contradicts the table. Releasing a survivor's root
contradicts its header at the terminal store.

The [audit](../../tests/framework/synthesis/OwnedProgressAudit.lean)
checks the invocation and witness types by kernel conversion. Each root
must reach numeric inference, physical projection, the local ownership
exchange and cleanup. Prior complete walks and calls, inherited suffix
descent, old start and endpoint conversions and scan terminal charges
are excluded. The old primitive package reaches `JointPartial.cost`
and has the same type as the new one. The audit excludes that package,
its closed cost proof and the earlier combined script theorem from
the entire new invocation and both witnesses. It also rejects the
consumed-prefix definition itself in the new primitive package. A
compiler-shared list matcher named under that definition is permitted.
The profile, projection, local semantics and ownership laws, entry and
exit remain supplied. The public allowance still names the length of
the consumed prefix.

## How the local budget reaches the machine

[PhysicalWalk](../../Theseus/Framework/PhysicalWalk.lean) proves these
equations for any joint cursor. Write `g` for the selected test fee,
`b` for the body fee and `R` for the slots still owed. A stop has
`R = g` with no body, including a stop at positive rank. A move from
`z` to `t` satisfies `R(z) = g + b + R(t)`. Testing spends exactly
`g` slots. The tested size plus `b + R(t)` equals the original size
plus `R(z)`. From the starting live bound, `guardRoom` and `moveRoom`
give the two allocation bounds required by the actual C++ paths.

The row still reads local `spent` to form its decision. `Table.Matches.fold`
uses the selected stop or the selected successor to project facts from
the scheduled edits. `impact` needs no recursive cost, prefix balance
or initial capacity theorem. `Summary.outside` takes an unaffected old
block through the final test and local retirement. The indexed exchange
and the checked edits remain necessary for the actual heap claims.

## Focused reproduction

Use [physical prerequisites](physical.md), including
`tests.framework.PhysicalPrefix`, `tests.framework.PhysicalCalls` and
`tests.framework.KernelDeps` in the first `tests` tree on `LEAN_PATH`.
Keep `Theseus.Framework.PropagationProof` and `PhysicalWalk` installed.
Choose an unused absolute `out` directory and run in Bash at the project root.

```bash
set -eu
mkdir "$out"
export LEAN_NUM_THREADS=1 LEAN_PATH="$out:$LEAN_PATH"
src=tests/framework/synthesis
mods=(OwnedProgress{,Walk,Invoke,Cases,Audit})
for m in "${mods[@]}"; do
  lean -j1 -DElab.async=false -R "$src" -o "$out/$m.olean" "$src/$m.lean"
done
leanchecker -v "${mods[@]}"
```

All five names and `Theseus.Framework.PhysicalWalk` replayed together in
7.83 seconds. The audit reported six matching types. All 29 axiom
reports used only `propext`, `Classical.choice` and `Quot.sound`.

The [project lexer](../../scripts/framework_measure.py) counts 1,615,
3,298, 2,251, 1,294 and 1,671 tokens in module order. The five sources
including controls and audit grew from 7,459 to 10,129 tokens. The
shared module grew separately from 2,091 to 3,206. These totals include
the alternative local laws kept beside the original comparison route.
They exclude earlier imported proofs and provide no paired cost estimate.
