# Replaying generated proofs

Use this opt-in check after the generation and report checks, on the same built
checkout. Keep each campaign output directory intact. The paths below refer
to the directories printed by the drivers, including their `*.olean` files.
Use a new output directory for each replay. Run from the repository
root. The full sequence below is the proposed acceptance run. The smoke tests below exercise both stages independently.

```sh
work=$(mktemp -d)
python3 -B scripts/framework_replay.py cases "$selected" "$work/selected"
python3 -B scripts/framework_replay.py cases "$scalar"   "$work/scalar"
python3 -B scripts/framework_replay.py cases "$guard"    "$work/guard"
python3 -B scripts/framework_replay.py cases "$reverse"  "$work/reverse"
python3 -B scripts/framework_replay.py cases "$search"   "$work/search"
python3 -B scripts/framework_replay.py cases "$fifo"     "$work/fifo"
python3 -B scripts/framework_replay.py cases "$seed_a"   "$work/launch-a"
python3 -B scripts/framework_replay.py cases "$seed_b"   "$work/launch-b"
python3 -B scripts/framework_replay.py cases "$boundary" "$work/launch-edge"
python3 -B scripts/framework_replay.py fresh "$work/fresh" \
  "$work/selected" "$work/scalar" "$work/guard" "$work/reverse" "$work/search" "$work/fifo" \
  "$work/launch-a" "$work/launch-b" "$work/launch-edge" --require-framework --require-launch
```

The first six inputs are full `--frozen` runs of
[`selected_clients`](../fuzz/selected_clients.py),
[`scalar_comparison`](../fuzz/scalar_comparison.py),
[`guard_comparison`](../fuzz/guard_comparison.py),
[`range_clients`](../fuzz/range_clients.py),
[`search_launch`](../fuzz/search_launch.py) and
[`fifo_launch`](../fuzz/fifo_launch.py). The last three are
[`proof_campaign`](../fuzz/proof_campaign.py) runs for 20261218 and
8731209 with six draws each and 20261219 with three draws and boundaries.
If a driver ran in parts, replay each output directory separately, then give
all the reports to `fresh`. Use a separate group for additional seeds.
Require success at every step.

## Which modules were checked?

* `cases` stages the exact target objects from one case at a time, including
  the independent witness, linked claims and audits. In the legacy layout
  the caller and witness are part of `Client`. Guard also uses the matching
  support modules from the same run. Common support counts once per case
  using it. The explicit [target inventory](../scripts/framework_replay.py)
  rejects missing and additional objects. The [import reader](../scripts/ReplayInventory.lean)
  records resolved module paths, direct imports and declaration counts from
  the compiled files. A fresh process invokes `leanchecker -v` with every
  target. The result must acknowledge each requested module exactly once.
  This replays its declarations against its imports. No adjacent case appears
  on the search path. Temporary copies disappear after each check.
* `fresh` checks each report against its inputs and replay logs. A required
  corpus must match all 309 [manifest keys](../verification/draws.tsv)
  including the family, draw point or edge index, inputs and source digest.
  A repeated source still needs every distinct draw. Inspect
  `coverage.framework` and `coverage.launch` for missing, duplicate,
  changed and extra records. Absent requirement flags allow partial groups.
* The new `root/GeneratedAudit.lean` imports the union of all external
  dependencies of the submitted cases plus **one** complete representative
  case. This keeps unrelated definitions of `Campaign.program`, `Client`,
  `Audit` and similar names apart. `leanchecker --fresh -v GeneratedAudit`
  starts from the empty environment and replays that root and its imports.
  The remaining cases have the isolated replay above. They do not receive
  individual `--fresh` credit. Run `fresh` on just one completed case report
  to replay a smaller group. Run [the central audit](LogicAudit.md#fresh-kernel-replay)
  separately for the checked-in declarations.
* Each output has `summary.json`. Case rows record the generated source and
  object digests, direct import graph, checker logs and status. The aggregate
  lists the contributing reports, their hashes, the representative, the
  external imports and the complete module closure. `closure.log` gives
  the resolved object paths. Check `complete` and, for the aggregate, `fresh`,
  then inspect both requested `coverage` entries. The recorded timings use a
  single Lean worker, elapsed seconds and peak resident KiB per child.

Only use trusted Lean build products. Kernel replay does not run the
elaborator commands that emitted the original audit, verify that arbitrary
source matches a compiled object or establish the classification of a proof.
The source regeneration, axiom, isolation and campaign checks remain
necessary.

## Development controls

`python3 -B tests/framework_replay.py` checks the denominator, repeated-source
substitution, shadowing and missing acknowledgement controls. Add `--smoke`
for two conflicting synthetic Lean cases, the generated fresh root and
rejections of a short group and modified or missing objects. This uses no
random draws. For a single case in a larger run use `cases RUN OUT --case 000-queue`.
This yields a partial report, which the aggregate refuses. Use
`fresh OUT REPORT... --prepare-only` to check the inventory and build the root
without a fresh replay. It leaves `complete` and `fresh` false.

A stage times out after 240 seconds in `cases` and 1800 seconds in `fresh`.
Use `--seconds` to adjust the timeout for a diagnostic run and `--rss-mib`
for an optional sampled Linux RSS guard. A full empty-environment replay can
require several GiB. Schedule it separately from other large jobs.
