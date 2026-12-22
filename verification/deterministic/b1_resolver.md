# Resolve reviewed commands

[The resolver](b1_resolver.py) joins the [reservation table](b1_coverage.md)
to local implementations. It reconstructs the full command, environment,
output and group from the public sources and the supplied input pins.
It never runs a command. It gives no execution or acceptance credit.

## What the table means

A reservation assigns one or more required keys to a job. Only the first
key owns it. The resolver rejects aliases of a key, command or output
and keeps the affected keys unresolved. Unimplemented jobs stay in
`unresolved`, grouped by row with separate counts for paired trials.
The original matrix, confirmation and campaign keys remain distinct.
`openPrerequisites` lists selected unmet dependencies. The complete
ordering constraints live in [b1_order.py](b1_order.py).

A resolved job identifies its controller and reader. The recorded
command may be one anchor of a larger recipe. The supervisor must
authenticate prerequisites, execute the complete recipe and get
independent evidence for its result. A submitted command for an
unrecognized key can never act as a default controller.

## Inputs and use

Use absolute paths. From the reviewed checkout root, supply the release,
Git source inventory, scope or review, run directory and an independently
pinned options file. The smallest options file for partial resolution is

```json
{"public":[],"prepared":null,"registry":null,"joins":null}
```

* `public` selects additional [public proofs](b1_public.md) in order.
  Copy their proposed gates to the scope and ordering edges to the
  review before seeking independent approval.
* `prepared` contains the `erase` and `combined` overlay records for the
  [invocation comparison](b1_invoke.md). Each has `at` and `roots`.
* `registry` names a direct external expectation file by `path` and
  `sha256`. Resolution checks its transport and syntax. The
  [registry reader](b1_registry.md) checks its meaning.
* `joins` is a separate sibling of the run root for the twenty
  [edit comparisons](b1_edit.md). Both directories must already exist.

```sh
v=verification/deterministic
python3 -IB "$v/b1_resolver.py" "$release" "$snapshot" "$scope" "$run" "$options" \
  --pin "$scope_pin" --options-pin "$options_pin"
python3 -IB "$v/b1_resolver.py" "$release" "$snapshot" "$review" "$run" "$options" \
  --pin "$review_pin" --options-pin "$options_pin" --plan "$plan"
```

The first form builds a proposal. The second verifies the whole plan
including additional jobs and rederives each reviewed binding. A table
with conflicts gives exit code 2. Even at exit code 0 inspect unresolved
keys and missing inputs. Append `--owner KEY` to select one reviewed
owner. Dispatch rejects a conflict anywhere in the table.

For the separate comparison policy, take the canonical digest in
`semantic.proposedPin` to independent review. Supply its approved value
with `--join-index I --join-pin "$authorization"`. Each comparison
belongs between the last measurement wave and its successor. The file
pins on the command line hash the exact bytes. The policy uses the
canonical JSON digest of the decoded options. Use the same value for
the `options` argument to `b1_edit_review.prepare`.

## Public integration fixture

```sh
for suite in sdk packages resolver resolver_public
do
  python3 -IB -W error "verification/deterministic/test_b1_$suite.py" -v || exit 1
done
```

The combined fixture binds the actual public inputs and recipes to
an invented release, revision, review, overlay names and registry
expectation. It uses three additional public proofs and the required
header readback. A synthetic extra gate remains unresolved in a negative
control. With only that extra removed, 2,284 file entries and 87 handler
kinds generated **1,017 jobs for all 1,071 keys**. The [decision](b1_decision.md)
and [delivery](b1_complete.md) readers own two jobs each. The latter
checked the complete static catalog. These figures concern command
identity only. The [direct controller](b1_direct.md) adds per-job
monitoring and checked predecessor inputs for the four public keys.
[First passes](b1_first.md)
add nine owners, [assistance and confirmation](b1_assist.md) supply
seventeen and [maintenance](b1_maint.md) reserves fourteen. [Three reviewed stage readers](b1_reviewed.md) bind 34 serial keys.
[Build, history, extension and table readers](b1_release.md) add 31 serial keys.
The [editor](b1_editor.md) and [tutorial preparation](b1_prep.md) own
two and four serial jobs respectively.
[Driver tests](b1_driver_tests.md) have a single serial reservation.
[Four checkpoint jobs](b1_checkpoint.md) require cumulative observations.
[Four public records](b1_seals.md) feed the [first score](b1_score.md),
which precedes [selection](b1_draw.md).
The [panel reader](b1_panel.md)
binds 40 pass keys to 20 commands in crossover order. The [numeric controller](b1_infer.md)
supplies all 30 base candidate slots. Resolution verifies the union
of their source inputs. The [linked comparisons](b1_linked_infer.md)
cover all 48 inference keys with 47 adjacent ordering edges.
The [equality, prefix and protection comparisons](b1_traces.md) add
four jobs and three adjacent edges each.
The [occurrence comparison](b1_shadow.md) binds four jobs to six keys.
[Generator controls and mode freeze](b1_modegate.md) add two serial jobs.
[Opening, aggregate and individual replay](b1_modeclose.md) have three separate jobs.
[Sixteen generated properties](b1_modes.md) have five serial commands each.
[Resource extraction and structural replay](b1_extract.md) and
[binding and simulation](b1_for.md) supply four jobs and three ordering
edges per row.
[Mixed contracts and operator choice](b1_mixed.md), [cleanup and recurrence](b1_active.md)
and [arithmetic traces](b1_certificate.md) each add four jobs per row.
[Declaration maps and counters](b1_countmap.md) add eight jobs and
[refinement and potential](b1_value_rows.md) add six.
[Declaration movement, parent reuse and a shared mutation](b1_records.md)
add ten jobs with seven ordering edges.
The [six preservation controls](b1_controls.md) have independent jobs.
The [physical and reconstruction comparisons](b1_loopcuts.md) require
nine and eight jobs with eight and seven adjacent edges.
The [selector comparisons](b1_specialize.md) add twelve commands
and eleven ordering edges.
The [transport projections](b1_transport.md) bind eight shifted calls
and seven adjacent edges. The [pure and spatial comparisons](b1_projection.md)
add 15 and 12 jobs with 14 and 11 adjacent edges, respectively.
[Loan recovery and hint removal](b1_separation.md) each add six
jobs with five ordering edges.
The [installed views and matcher comparisons](b1_views.md) bind 9 and 8
jobs with 8 and 7 edges.
The [five client pairs](b1_adapter.md) use 15 jobs and 14 edges.
[Cleanup](b1_cleanup.md) and [composition](b1_composition_law.md) each
bind twelve jobs with eleven edges.
The [stress controller](b1_stress.md) binds 80 keys and 79 adjacent
ordering edges. Its tests also expand four explicit promotions to 480
keys outside the base fixture. The [loop and branch comparisons](b1_traversal.md) bind 36 jobs
and require 17 adjacent edges in each of two rows.
The [loop cleanup and recovery comparisons](b1_lifetime.md) each
require eight jobs and seven ordering edges.
The [algorithm and loop law comparisons](b1_projected_laws.md) each
require six jobs and five ordering edges.
The [normalization and join comparisons](b1_join.md) each require
six jobs and five ordering edges.
The [edit comparisons](b1_icontrol.md) add 152 jobs and 151 edges,
with the predecessor fixed separately for each history and arm.
The [three helper methods](b1_lemma.md) have nine jobs and eight
ordering edges across the three use sites.
Four [inspection jobs](b1_diagnose.md) cover twelve ordered observations.
The [application controller](b1_apps.md) adds 22 public proofs and 22
diagnostic arms. Keep its 21 diagnostic ordering edges with the
inference, stress and public proof edges when preparing the review.

The reader independently reproduced the twenty comparison policies.
Changing `LEAN_PATH` on a single edit and renewing the plan and review
hashes removed the entire edit group from the resolved jobs and
prevented comparison dispatch. The package loader now loads
[occurrences.py](package-audit/occurrences.py) by its exact local file
path even when the similarly named Python namespace is already loaded.
The resolver suites passed 15 tests with subprocess creation disabled
for the public integration fixture. The numeric controller has nine
additional isolated tests.
