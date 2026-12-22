# Public Series calibration

Use this local diagnostic to check the [two-call script](../client.md) on [SeriesClient.cpp](../../../../tests/framework/transfer/SeriesClient.cpp). It makes a single pass over the chosen proof scope. The two calls use one known library. Every record is public development evidence with class `legacy`, zero blind and transfer credit, and no acceptance verdict.

| Scope | What must hold on success | Roles | Role commands | Package probes | Data controls |
|---|---|---:|---:|---:|---:|
| `query` | The client applies two assumed contracts, binds the actual call with literal 3 and excludes literal 4 | 5 | 22 | 6 | 6 |
| `full` | The provider proves both uses, the link establishes normal 40 with a six-slot bill, and an independent walk and dependency audit characterize the outcome and empty history and exclude 8 | 14 | 58 | 9 | 17 |

The query sees the imported syntax without any provider proof modules. The full scope reuses the open proof inside that same collection. The witness sees the translation and framework only. The link has no witness dependency. The audit is last. A full collection cannot extend an earlier query.

The [component reader](../../b1_components.py) consumes the same
[target requests and event ledger](../../b1_first.md) as the selection
controller. Only the orders, source roles and command graph in this
public example are admitted. No live selection route consumes these
records. For two different operations see the
[separate nested calls](../../../../tests/framework/transfer/composed/README.md).

## Run from the project root

Use Python 3.11 or later on Linux with the repository's pinned Lean installation, native importer and existing project and package objects. This command does no build. Prepare the required SDK separately, including `Theseus.Framework.Recurrence` for the full scope. The installed importer uses Lake internally for its stdin check. The role checks use a private object root and package paths. Each role command has a 240 second cap and a single Lean worker.

The explicit revision must be a full lowercase Git commit ID containing the portal, controllers and reviewed inputs. The working files used by the collection must match its blobs. Use a new absolute output path in a direct directory outside the checkout, without spaces, colons or backslashes. The checker needs the original paths and installed tools and objects.

~~~sh
script=verification/deterministic/transfer/calibrate/portal.py
mode=query
commit=$(git rev-parse --verify HEAD)
out=/absolute/external/series-query
ulimit -v 12500000
python3 -IB -W error "$script" collect "$mode" "$commit" "$out"
~~~

Retain the two keys printed by the collector independently. Give the checker the same scope, commit and output directory plus those keys. The checker reads files and starts no commands.

~~~sh
python3 -IB -W error "$script" check "$mode" "$commit" "$out" "$opening" "$closing"
~~~

A failed role has no usable object. Its dependents get distinct blocked requests with no launches. Independent roles continue. Either action exits unsuccessfully if a role was missed. Invalid telemetry, timeouts, input drift and malformed records stop verification. Keep the directory and diagnostics. Collection refuses an existing directory.

## Interpret the files

* `origin.json` identifies the selected checkout sources, commit and tree, tools, SDK, package contents and preparation. `plan.json` binds exact commands and the approved visibility for each role. The keys identify canonical JSON values. They differ from hashes of the newline-terminated files.
* `external/` contains closure readbacks for the actual direct package roots. Each role's recorded closure must equal the union of those applicable package maps and its exact private object set, including resolved file paths. A role receives physical copies of approved prerequisites only.
* `raw/` records each request, original output and error bytes, statuses and artifacts. `work/` retains the staged trees. The role JSON files bind these observations. `result.json` contains replay, dependency, event and charge records. The checker reconstructs the plan and validates the raw evidence against the two supplied keys.
* The extra data controls remove one real external dependency per role and a client report. Full mode also removes the final rejection report and changes the checksum intercept to zero. The updated count contributes one to the sum relative to its previous value, so [Pair.intercept](../../../../Theseus/Framework/Recurrence.lean) must be one. These mutations affect only copies in memory.
* `costs.processNs` sums role commands. `costs.envelopeNs` includes staging and processing through the last role seal. The package probes in `preparationIncluded` are already inside `costs.preparationNs`. Postprocessing and independent reading are outside the measured windows. Source prices are gross lexical exposures. Extra loaded project Python files appear separately under `additionalPython`. Neither system package sources nor tools are counted as authored proof text.

This collector trusts the local installation, source review, object inventory reader and process monitor. It provides file and module visibility checks for reviewed inputs. It does not authenticate how SDK objects were built, isolate hostile code at the OS level or provide externally signed custody. A digest identifies a record and cannot prove its provenance.

## Inert tests

~~~sh
python3 -IB -W error verification/deterministic/test_b1_components.py -v
~~~

The tests use synthetic events, temporary files, mock Git responses and an inert launcher. A Python audit hook rejects process launches. No actual command outputs or proof objects are distributed with the source.

## Development evidence

The prototype observed revision `9cfbb598247af635ad54e7f1f8162aac63c467ba`
before publication. The corresponding source revision in this history is
`eb3ae84856c4e7b736757cbb7e107d794babab5e`.
The open query used 74 project modules, checked seven assumption lists
and replayed five named modules. All 22 commands passed. A separate
reader reconstructed the same receipt. Twelve mutations failed.

The linked observation used 117 project modules. The first 26 role
commands passed, then the old reader rejected the recurrence trace.
It expected the raw constant 0 after a counter increment. In the
updated-read case the substitution contributes the product of the
slope and increment. Both are one here. The corrected reader checks
the adjusted intercept, selected slots, assignment positions and
rank source. A second context used the exact six earlier objects as
inputs for the remaining 32 commands. No earlier command was repeated.
The original rejection stands. There is no single authorization
covering the 58 commands.

| Observation | Successful commands | Sum of child seconds | Peak child KiB |
|---|---:|---:|---:|
| Through the rejected trace | 26 | 16.903 | 1,528,456 |
| From the series proof through the audit | 32 | 21.997 | 1,872,364 |

The nine package probes took 5.201 seconds inside preparation,
outside these two sums. The repair interval, supervision and analysis
are separate. The checked source exposure of the prototype was
258,155 tokens across 136 originals including 234,066 SDK tokens.
The native translation added 13,119 generated Lean tokens.
The operational proof establishes 3 to 8 and 8 to 40 with three
slots per call. Sixteen assumption reports and fourteen named replays
passed. The original split reader rejected 37 mutations.

The portable reader subsequently checked all 14 recorded role outputs
against those two contexts without launching any commands. The closure
checks rejected one missing external transitive per role. Restoring
the old intercept also failed. The portable collector's single-opening
path has synthetic test coverage. The measured observations above
belong to the prototype.
