# Generated proofs on public development inputs

The [resolver](b1_resolver.md) assigns five proof profiles five
separate serial commands each. The other eleven profiles remain
unbound. A full plan needs the generator controls, revision and build
seal, all fixed checks, a separately authenticated opening and the
aggregate. No child selects its seed or decides acceptance.

| Profile | Input and proposition | Handwritten basis |
|---|---|---|
| [pure](b1_mode_pure.py) | A reference operation, the returned value and resulting cell. Both must fit the target bounds. | The public linear certificate, its symbolic application and caller. |
| [loops](b1_mode_search.py) | A cursor query on a four-element signed array with an exterior frame. The actual invocation pays for the last guard. | The public joint loop laws, loan and client rules. |
| [algorithms](b1_mode_search.py) | Cursor queries varying signedness, capacity and raw or object iteration. The link checks the selected declaration, iterator operations, result and slot charge. | The public seek schema, instances, operational runs and client rules. |
| [refinement](b1_mode_refinement.py) | Move-only integer owners, including self-assignment and equal payloads at distinct allocations. | Getter synthesis under the checked view, assignment rules, loan closure and owner implementation. |
| [protocol](b1_mode_protocol.py) | Two FIFO workers, reachable sizes and their exact return events. | Queue method laws, indexed histories, protected calls and scheduler witnesses. |

All five count as assisted. The generator reuses public Lean source,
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
python3 -IB -W error verification/deterministic/test_b1_mode_protocol.py -v
```

The original 17 tests use synthetic events and cover 12,000 public oracle checks.
Four more tests cover 192 ownership and 2,016 FIFO inputs.
Changing flags, proof inputs, logs, observations, receipts or redraws
exercises the reader without launching a campaign.

A separate targeted elaboration used `PROFILES[mode].generate(EDGES[i])`,
`translate` and `compile_roles` on nine public coordinates. Each source
was written by the importer and read back. Each role was compiled with
`lean -j1 -DElab.async=false -DmaxHeartbeats=4000000 -DmaxRecDepth=32768`.
The named module set in `ORDER` was checked by `leanchecker -v` and
`scripts/ReplayInventory.lean`. All 56 import sets matched the projection.

| Mode and edge | Input | Modules | Axiom reports | Rejected translation edits |
|---|---|---:|---:|---:|
| pure 0 | Post-increment through a reference | 7 | 16 | 2 |
| loops 8 | Repeated key in a nonempty interior range | 6 | 23 | 4 |
| loops 9 | Empty interior range | 6 | 23 | 4 |
| algorithms 7 | Unsigned object iterator | 6 | 20 | 4 |
| refinement 0 | Zero payload | 5 | 22 | 3 |
| refinement 2 | Three equal payloads, caught exception | 5 | 22 | 3 |
| protocol 0 | Two failed pops | 7 | 30 | 3 |
| protocol 2 | One push and one pop | 7 | 30 | 3 |
| protocol 5 | Six calls with four attainable final sizes | 7 | 30 | 3 |

The first loops 8 audit incorrectly rejected an eta-expanded implementation.
After correction only Audit and Final needed elaboration for that case.
A separate link applying a theorem named `alternate` of exactly the right
type elaborated. Its unchanged audit failed with `different caller or provider`.
## Two new observation models

The owner model tracks acquisition and release by identity. Its audit
checks that the selected getter and both assignment laws are used by
the implementation. A witness checks the actual execution on the stated
allocation domain. Equal integer payloads alone cannot distinguish these
owners.

For FIFO the generator predicts the set of queue sizes by interleaving
the two scripts without changing each worker's order. The linked law
covers safety and indexed history for all supported paths and checks
the bill and final events conditional on a finishing path. Witnesses
show attainability. A separate scheduler runner imports the witness
with its dependencies, excluding the link. Exhaustive exploration of
the two-call cases at coordinates 0 and 2 produced exactly 6 and 10
distinct visible traces as predicted. The tested fixed schedules
appeared in those sets. The six-call case has four size witnesses and
no exhaustive trace claim.

The table covers the proof side only. Sampling, native comparison, full
campaign receipts, and the opening and aggregate gates remain unmeasured.
