# Source checks and extension receipts

These readers account for 31 serial jobs in the
[command resolver](b1_resolver.md). Their outputs require independent
review of sources, preparation and command records. A successful
observation carries zero acceptance credit.

## Source identities and builds

[The launch reader](b1_launch.py) binds checks of the vendor lists in
four projects and the whitespace check. Before either job the supervisor
supplies authenticated archive identities, offline dependencies, pristine
state, ancestry and the frozen input inventory. The reader compares the
mode-sensitive canonical source digest and the separate file map used
for measurement. Replacing one by the other would miss a change of file
mode. The canonical build binds the resulting objects and the copied
command line tool. The barrier uses a separate supervisor record for
the start of the current build.

[The history reader](b1_history.py) also binds both archived builds. Its
[recipe list](b1_history_recipes.py) preserves the position of every
intervening group. [Snapshot comparison](b1_history_snapshot.py) treats the original
five source groups and the current registry as distinct inputs. The
historical predicate requires a separately authenticated compiled view.
The reviewed registry must precede this snapshot. Its comparison reports
added, absent, changed and unchanged paths.

## Evaluation records

The [inner reader](b1_history_inner.py) accounts for fifteen further
groups. Each takes the preceding checked result, a checked build,
the exact set of prior reports in `LINKS` and a supervisor grant.
For archived commands also supply the preparation receipt. The grant
binds the review, job, root, source plan and a time between the previous
job and the start of this one. Keep each job in its own directory.
Execute the copies and directory setup in `preparation` before the first
command returned by `dispatch`. Preserve all intervals and raw logs.

* [Proof evaluation](b1_history_eval.py) reconstructs the read-only
  report from its archive, unit stages, dependency traversal and machine
  inputs. Failed units must reach their stated rejection. Blocked
  units must have no recorded work.
* [Transfer checks](b1_history_transfer.py) reconcile the native inputs,
  replay selection and proof outcomes. [Assistance and history](b1_history_aux.py)
  additionally check the inherited inputs and the law inventory across
  the three rounds. A caller result never promotes the provider.
* After the child barrier, call `requests` for each job. Three jobs
  have no further calls. The other twelve require eighteen independently
  observed checks in total. The [transcript reader](b1_history_delegate.py)
  requires the exact calls, results, timing, resource use, sealed file
  inventory and zero writes and child processes. These are external
  observations. The job cannot authenticate them.

Pass those transcripts to `supervisor` and retain each raw receipt hash.
The independent `check` reconstructs the receipt from the earlier
verdicts, transcript and files. A proposal does not supply the live
inspection authority, independent measurement or specialist observations.

## Extension coverage

[The extension table](b1_extensions.py) resolves ten jobs without
opening their selectors. It expands to 31 batches and 175 outer commands.
The expected counts are 102 cases, 392 native observations, 529 declaration
reports and 102 negative controls. The moved-site and changed-increment
controls have no native executions. The paired loop cases share an audit.

The supervisor supplies authenticated build and ordinary-suite verdicts.
Only after those checks does `dispatch` decode the operands from the
pinned plan. The caller executes a yielded command under supervision
and returns its measured row with `send` once its merged log is closed.
The generator's return value is the proposed result. `check` reconstructs
the same sequence from the raw rows, log hashes and output inventory.

[The evidence reader](b1_extension_view.py) tracks proof success and
observed agreement separately. Only the exact D1 discrepancy has its
special classification. A different point, changed source, altered
result or omitted negative control cannot inherit that classification.

[Suite inventory](b1_publicroots.py) checks the 32 links retained by
the ordinary and differential suites in each job. Two branch examples,
three renewal examples and three fixed clients each link exactly four
project entries. The reader requires the expected layout and literal
target and rejects missing, extra and indirect links.

## Reconstructing the tables

The [table reader](b1_tables.py) takes fifteen checked receipts plus
current and launch build verdicts. Its inputs cover nine historical
trials, both measurement arms, the effort report, two campaign reports
and the worker extension. Supply `build`, `launch` and `previous` via
the supervisor. The last field maps the exact names in `NEEDED` to the
respective stage verdicts. The reader checks each original receipt and
recomputes the artifact inventory before and after reading.

Execute the five commands from `dispatch` in order. Keep merged logs
`000.log` through `004.log` and the same `commands.json` format as for
[public roots](b1_reviewed.md). After all five close, use `render`
to obtain the exact five product byte strings. Write each exclusively.
Use `supervisor` to construct the final receipt and independently retain
its digest and interval. The independent `check` rebuilds the tables and
checks every byte against the inputs.

The paired reader requires 27 targets for 21 tasks on each arm with
two observations per target. Each historical trial reconciles 39 groups
by module, charging repeated files both in full and by distinct contents.
A blocked group remains in the denominator. Only eligible first-pass
clients in complete groups receive the original automation label.

## Static checks

```sh
for suite in launch history extensions suite_mounts publicroots coverage history_inner tables resolver resolver_public
do
  python3 -IB -W error "verification/deterministic/test_b1_$suite.py" -v || exit 1
done
```

The first four suites passed 8, 7, 16 and 4 tests. Public roots and
coverage passed 10 and 11. The inner reader passed 12 tests.
Five table tests cover synthetic rows, identities, charges, command
logs and product replacement. The resolver passed 14 focused checks and
one combined fixture. The outputs, archive roots, selectors, launch
approvals and attempts in the fixtures are synthetic. The live layout,
execution, selector provenance and original discrepancy still require
evidence from the supervised jobs.
