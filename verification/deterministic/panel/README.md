# Matched comparison v1

[The direct plan](direct-v1.json) fixes the common denominator before any
new automation. It uses the complete launch checkout at
`3ad4f147fc360b54f6ecb357b85a3d14c4752df7` for B0. The previous comparison
paired `8772193` with the proof sources at `527c565`. Only continuation
and recovery infrastructure was added between those sources and B0.
Historical timings and both passes of a historical pair remain historical.
An unrestricted B0 acceptance check is independently required.

The [five local reductions](reduction.md) link the three body and two
client changes to the selected public roots. Their source counts have
a narrower scope than the panel totals.

For source comparisons in this checkout, the three corresponding revisions
are `2340ec3` for B0, `509b0b6` for the earlier baseline and
`acb6d8c` for the proof sources. Checking an original ledger requires
the exact archived Git trees.

## Read-only reproduction

Run from the checkout containing this directory. Set `b0` to the clean
launch Git checkout or its pristine source archive. Set `run` to the
absolute serial output with its isolated projects and ledger in place.
For a continuation this is the original serial prefix directory. Use
a fresh external directory for `work`.

```sh
set -eu
p=verification/deterministic/panel
work=$(mktemp -d)
cost=$(python3 -I -B -c '
import json, pathlib, sys
base = pathlib.Path(sys.argv[1])
ledger = json.loads((base / "ledger.json").read_text())
row, = (r for r in ledger["attempts"] if r["stage"] == "effort" and r["status"] == "ok")
print(base / row["path"] / "cost")
' "$run")
python3 -I -B "$p/panel.py" check --b0 "$b0" --cost "$cost"
python3 -I -B "$p/test_panel.py" --b0 "$b0" --run "$run"
python3 -I -B "$p/records.py" --b0 "$b0" --run "$run" > "$work/rows.json"
python3 -I -B "$p/records.py" --b0 "$b0" --run "$run" --check "$work/rows.json"
```

`panel.py freeze` takes the same inputs as `check` and prints the manifest
on stdout. Preserve v1 when creating another round. `test_panel.py` without
arguments uses small synthetic records and checks the versioned plan.
The two sets of mutation tests cover dropped and duplicated rows, changed
declarations and proof definitions, missing dependency barriers, changed
sources, stale imports, changed generators, class drift, an audit failure,
incomplete replay and relocation of the cost directory.

To reproduce the charge inputs without previous data, use the
[clean B0 driver](../../../docs/FrameworkAcceptance.md) through its
`effort` stage for a diagnostic, or the entire driver for acceptance.
The separate [cost commands](../../../docs/FrameworkCosts.md) use
`framework_cost.py`, its reference calibration, both `framework_measure.py
effort` views and `framework_shared.py`. Run them at B0 with a pristine
`8772193` baseline. Charge files contain relative paths. The plan hashes
the exact query text, JSON values in canonical key order and the ordered
edges of each named module and declaration in `terms.jsonl`. The raw
driver still checks its original byte seals. Any change to a frozen
charge or dependency requires investigation before comparison.

The record reader runs the trusted release meter in report mode in a
separate process for each historical arm. It re-reads proof, import, link,
dependency audit and profiler evidence and requires byte equality with
both original output streams. The 108 records retain both passes for all
27 targets in each arm. They identify their charge inputs, source imports,
qualified names, original type pins, defining module hashes, support,
command environment, control names and stage logs by path and digest.
The replay object refers to the central build's `tests.Audit` with a
two-thread fresh kernel replay. The trial overlay objects receive no
individual fresh replay credit. A successful recount or row reconciliation
cannot override a failed host, ledger, build or unrestricted driver check.

## Frozen populations and costs

Keep these identifiers distinct through the final report.

* **Preservation** covers every original behavior, test, source, rule,
  control and dependency at B0, including all 5,641 central axiom roots.
  The [earlier inventory](../../inventory.json) contributes 180 rows
  and 238 signatures. Their historical roles remain available. The source
  tree fixes the meanings behind those signatures, including the actual
  scheduler and primitive semantics. A digest serves only as an identity.
* **Known comparison** covers all 21 matched tasks, 27 task/target pairs,
  26 distinct theorem names and both Search links. Each entry of `cases`
  gives task, target, role, family, class, B0 claim, B0 link and command
  digest. In order, join the entries to the pinned
  [meter cases](../../measurement-framework.json) and by task ID to the
  inventory. These are binding parts of the plan, including the complete
  import commands, selections, operators, program names, open modules,
  expected declarations, forbidden closures, adapters, input and resource
  domains and negative controls. Preserve the independent library links,
  adequacy, cleanup, progress and witness roots. The distinct generated
  denominator is all 309 [draw keys](../../draws.tsv) across 16 families,
  including 69 edges and two keys with the same source. Retain the 308
  sources and 138 within-family shapes. Require complete isolated case
  logs and both [aggregate checks](../../../docs/GeneratedReplay.md).
* **Development** comprises public examples and the companion checks
  below. **Maintenance** has independent edits plus ordered histories.
  **Fresh transfer** remains unbound until the corresponding engine and
  evaluation freezes. Exclude all public, previously selected and seen
  material, including old transfer sets, B0 reserved seeds and variants.

For the economic comparison, count lexical tokens and physical lines by
the [original union policy](../../../docs/FrameworkMeasurement.md).
Mechanical M comprises proof, adapter and hint tokens. Authored U adds
all specifications, models, representations, invariants, ghost inputs and
domain lemmas. Charge handwritten templates, registrations, instances,
local tactics and any helper outside Lean, even when later erased. Retain
all original specifications. Preserve [side charges](../../cost-policy.json)
including the movable Search site table. Generated output, framework
overhead, installation, link, adequacy and witness costs each have a
separate ledger. A shared addition requires audited unrelated second use.
Report both marginal orders, reclassification sensitivity and whole new
application modules. Never sum overlapping tasks.

Define a material body as a family union with B0 M at least 10,000.
This separates the multi-operation and traversal burdens from the small
controls. Rank each role by decreasing M, then decreasing U, then name.
Select all families reaching that threshold in either role, include
every available counterpart task, then include Cell for protected
resource transfer. This covers five material bodies and five client
families, including both Queue clients. Cell cannot satisfy a material
body win. The largest exclusive client, weighted Ring, has M 20,673.
All figures below are selection inputs from the published charge files.

| Scope | Matched M | Matched U | 16-task panel M | Panel U |
|---|---:|---:|---:|---:|
| Declaration ranges | 307,381 | 343,830 | 302,768 | 335,946 |
| Whole new modules | 322,910 | 359,359 | 317,321 | 350,499 |

Search now costs 23,422 mechanical tokens at declaration scope. Its
earlier 22,053 count lacks the relocatable provider. Retain dynamic
labels, definition equality, checked instantiations and rejection of
changed operators. The matched panel also retains the exact Mini growth
and rollback charge, retired IntList identities, Unique self-move,
Queue borrows and both legal FIFO outcomes, Ring overwrite and weighted
traversal, and Cell's protected method. [Task boundaries and
controls](../../../docs/FrameworkInventory.md) apply to all 21 tasks.

Keep the companion checks even though their supplemental roots have
no matched economic denominator. Their full names are in `companions`
under `Theseus.Applications`, except for the local test modules.

| Companion | Exact scope and admitted assistance | Rejection or independent check |
|---|---|---|
| Search scan and IntList drain | Both symbolic `Traversal` theorems with exact guard, slots, frame and cleanup. Retain interactive proofs and 16 conditions per loop. | `python3 -B tests/framework_while.py` checks wrong rank, missing charge and broken count |
| Counted callback | Annotated prefix value, fits and room, open debit and caller, result 16 and separate witness | `python3 -B tests/framework_counted.py` checks missing or competing contracts and incorrect invariant |
| Signed and wrapped arithmetic | Specification-only `Write` and `Output`, both ordinary operand orders, exact conversion and store, separate ABI links and witnesses | `lake env lean tests/framework/IntegralControls.lean` |
| List and owner | Two independent class clients, contracts and checked provider projections, normal 41 and 42 with witnesses | `lake env lean tests/framework/Mixed.lean` |
| Remit | One owner and a second observation interface, two include roots, integer handler and exact 36. Keep the assisted bonus bodies and selected entry. | `lake env lean tests/framework/MixedControls.lean` |
| Protected Cell | Exact release projection and live teardown under both-worker assumptions, public worker law and overlap witness | `lake env lean tests/framework/ScopedInterface.lean` |
| Reference scalar | `Write` and exact lifted legacy type. Keep the manual adapter charged. | `lake env lean tests/framework/Effect.lean` and the matched audit |

## Direct recipe

Before a paired run, add `--candidate "$b1" --candidate-plan "$candidate"`
to `panel.py check`. This requires the common case order, source bytes,
translations, task domains, original links and dependency exclusions.
Run the pinned meter against each separately built clean export. Choose
`project`, its own pinned `cli`, and the corresponding `plan` for each
slot in `schedule`. Use B0's `verification/measurement-framework.json`
for every B0 slot. Keep `launch` at pristine `8772193` for the retained
declaration moves. Each output `trial` must be new.

```sh
mkdir "$trial"
export LEAN_NUM_THREADS=1 CXX=g++ CLANGXX=clang++-22
export THESEUS_PROJECT="$project" THESEUS="$cli" THESEUS_BASELINE="$launch"
python3 -I -B "$b0/scripts/framework_measure.py" run "$plan" "$trial/meter" > "$trial/run"
python3 -I -B "$b0/scripts/framework_measure.py" report "$plan" "$trial/meter" > "$trial/report"
cmp "$trial/run" "$trial/report"
```

Run one case and one Lean worker at a time, in isolation, with identical
CPU, flags and original options. Preserve every stricter limit. The paired
maximum is 25 million heartbeats per new command and 240 seconds per
import or Lean file. Keep the original fuel, nodes, generator and replay
limits. Each of five noise pairs and five impact pairs alternates which
arm starts. Each pass uses fresh measured outputs. Keep cold builds,
first invocations, repeats, edits and stressed dimensions (1, 2, 4, 8,
16) separate. Preserve wall time, CPU, resident peak, machine load,
heartbeats, search, construction, combined checking where inseparable,
bytes and replay. Retain all failed attempts and timeouts. Report the
paired distribution and compare savings to the corresponding B0/B0
noise before making any default choice.

A body may receive specification-only credit with model, representation
and callee contracts. Contract-only clients may use public views,
contracts and matching link facts. Both include the source, target
and legitimate preconditions. Annotated permits invariants and variants.
Domain-assisted adds mathematical and view lemmas. Additional manual
proof steps, intermediate results or repairs are interactive. Previous
proofs and specialized generators are legacy. Classify by every available
input including erased helpers. Strict automatic success requires the
first unchanged invocation, every target and adapter, source, separate
link, audit and replay. Six historical whole tasks qualified, all clients.
Keep witness, provider, schedule and callback credit separate.

For new rows retain eligibility and the earliest failing stage. Distinguish
unsupported translation or semantics, missing contract, failed premise,
residual proof, refutation with counterevidence, timeout, infrastructure,
failed link, failed audit, checked success and witness. Keep residuals,
original sources, repairs and independent replays. An unresolved goal has
no truth verdict. Any missing or failed match prevents a headline.
Report reductions `(B0 - B1) / B0` for positive baselines by family and
role with medians, minima, means, worst cases and regressions. List zero
and new baselines separately. Require lower M in at least two material
body and two client families, lower deduplicated M and U on the fixed
panel, preservation of every control and proof, and robustness to whole
module charging and role review. Mechanism ablations compare against
explicit checked combinators on equal statements. Keep their costs and
any gap in B0's coverage separate.
