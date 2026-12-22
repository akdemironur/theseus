# Generated arithmetic, loop and algorithm proofs

The [resolver](b1_resolver.md) assigns three proof profiles five
separate serial commands each. The other thirteen profiles remain
unbound. A full plan needs the generator controls, revision and build
seal, all fixed checks, a separately authenticated opening and the
aggregate. No child selects its seed or decides acceptance.

| Profile | Input and proposition | Handwritten basis |
|---|---|---|
| [pure](b1_mode_pure.py) | A reference operation, the returned value and resulting cell. Both must fit the target bounds. | The public linear certificate, its symbolic application and caller. |
| [loops](b1_mode_search.py) | A cursor query on a four-element signed array with an exterior frame. The actual invocation pays for the last guard. | The public joint loop laws, loan and client rules. |
| [algorithms](b1_mode_search.py) | Cursor queries varying signedness, capacity and raw or object iteration. The link checks the selected declaration, iterator operations, result and slot charge. | The public seek schema, instances, operational runs and client rules. |

All three count as assisted. The generator reuses public Lean source,
including mathematical proofs. It emits the query, instantiation,
caller, link, independent outcome witness and checks. The caller cannot
import the implementation. Search checks the single application of
`caller` to `implementation` after eta reduction of the argument.
This accommodates Lean exposing implicit arguments. The audit checks
the provider name even if a second theorem proves the same proposition.

[The controller](b1_modes.py) pins predictions before any observations,
imports and reads back the actual translation, builds each proof with
only the specified earlier modules visible, then requires interpreter,
bounded exploration and native observations. The latter are comparisons.
The correctness argument comes from the linked proof. The reader also
reconstructs generated text, command order, assumptions, artifact digests
and replay inventory. A failed prefix cannot open the next stage.
A verified prefix always returns zero acceptance credits.

## Development checks

From the project root run

```sh
python3 -IB -W error verification/deterministic/test_b1_modes.py -v
```

The 17 tests use synthetic events and cover 12,000 public oracle checks.
Changing flags, proof inputs, logs, observations, receipts or redraws
exercises the reader without launching a campaign.

A separate targeted elaboration used `PROFILES[mode].generate(EDGES[i])`,
`translate` and `compile_roles` on four public coordinates. Each source
was written by the importer and read back. Each role was compiled with
`lean -j1 -DElab.async=false -DmaxHeartbeats=4000000 -DmaxRecDepth=32768`.
The named module set in `ORDER` was checked by `leanchecker -v` and
`scripts/ReplayInventory.lean`. All 25 import sets matched the projection.

| Mode and edge | Input | Modules | Axiom reports | Rejected translation edits |
|---|---|---:|---:|---:|
| pure 0 | Post-increment through a reference | 7 | 16 | 2 |
| loops 8 | Repeated key in a nonempty interior range | 6 | 23 | 4 |
| loops 9 | Empty interior range | 6 | 23 | 4 |
| algorithms 7 | Unsigned object iterator | 6 | 20 | 4 |

The first loops 8 audit incorrectly rejected an eta-expanded implementation.
After correction only Audit and Final needed elaboration for that case.
A separate link applying a theorem named `alternate` of exactly the right
type elaborated. Its unchanged audit failed with `different caller or provider`.
The table covers the proof side only. Sampling, native comparison, full
campaign receipts, and the opening and aggregate gates remain unmeasured.
