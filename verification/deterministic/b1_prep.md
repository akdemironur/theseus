# Public tutorial preparation

These four serial jobs belong to Phase 11. Keep them after checkpoint 7 and
before checkpoint 11. The resolver adds the edges A → B → BA → AB. Run the
[static controls](test_b1_prep.py) at the repository root with
`python3 -IB verification/deterministic/test_b1_prep.py -v`. They inspect
public inputs and synthetic records only.

## Supervisor contract

[The controller](b1_prep.py) uses [the Stamp reader](b1_stamp.py).
Use the reviewed plan's four single-key
bindings from `project(root, src, slots, routes)`. The command in each binding
identifies the installation verifier. The supervisor dispatches the entire
controller. Running the verifier alone cannot produce a receipt.

Use a reviewed development build and the pinned distribution. Before starting
the series the supervisor authenticates the provisional tools and SDK files
against that build, computes `tool_pin = b1_prep.key(b1_prep.basis())` and
retains it outside the submission. This input must be available before the
engine freeze. The Phase 13 build and registry have a later deadline and cannot
supply these credentials. Keep the checkout, dependencies, copied SDKs, tools
and sealed observations immutable during use.

For each reviewed slot call
`produce(root, src, slot, job, review, tool_pin, invoke)`. Supply a trusted
`invoke(step, stdout, stderr)` returning an integer status as for
[the package controller](b1_consumers.py). Use the exact reviewed working
directory, arguments and environment. The supervisor controls process,
filesystem and network isolation, resource bounds, clocks and charge records.
Deny access to the producer and other slots on steps with `producer=False`.
Permit the producer for source creation and the AB local edit rehearsal.
Authenticate the returned stamp independently. Preserve failures with all
partial charges outside the successful series. There is no failure credit.

On the immutable tree call
`check(root, src, slot, job, review, tool_pin, before)` with that stamp.
The AB inspection uses the original development workflow context and its
ordered data readers. It requires a clean committed working tree and checks
its identity. Only trusted local reader commands are re-executed. No Lean
job is started during this inspection.

## Evidence and scope

Each slot stages its own restricted source SDK and creates a new source-only
installation. [The existing package reader](b1_packages.py) checks native
readback, selection, roles, statements, witnesses, coverage and costs.
The private subcommand uses the first source-package recipe for that case.
Its absolute paths, command digest and scope differ from the delivery job.
Only the outer preparation slot counts. Both combined builds check both
include orders, with the selected order determined by the case.

On the actual installed source map each reader removes the selected client's
first header and demands the missing-include diagnosis. It also appends the
producer library path to the consumer path and demands rejection. These two
negative controls run on data. The AB rehearsal additionally exercises the
real installer controls.

All four slots compile the public [Stamp model](tutorial/StampModel.lean)
and a probe reporting its contradiction for 7 and the corrected step for 6.
AB alone runs the [whole tutorial](tutorial/README.md). It checks the
unmodified provider's local failure and footprint message, repaired proof,
revised translation, links, witnesses, audit and named replay. The importer
adds `--declarations` to check the declaration payloads independently. The
native work directories contain minimal Lake configuration. The new probe
brings the full tutorial scope to thirteen modules.

AB then rehearses the [development edit sequence](development/workflow.py)
inside that slot, including the two-package caller, operand edit,
revalidation, comparison reconstruction and incompatible control. This
separate subproject uses the development checkout. It does not edit the
restricted SDK installation. The nested timings are breakdowns of their
enclosing intervals. Charge every outer slot once, plus external setup and
inspection time. The controller grants no acceptance, new proof credit,
Phase 13 comparison credit, or evidence of transfer sealing. The stack and
candidate and fallback manifests still need independent authenticated seals
and chronology before a later transfer.

## Focused observation

All eight process-free controls passed. A development check imported
and read back the original header with its declaration payload. It
compiled StampSpec, StampHeader, StampModel, StampProbe and StampProvider
and replayed those five modules by name. The false step has a checked
counterexample without axioms. The repaired step uses the model at 6
and reports only `propext`, `Classical.choice` and `Quot.sound`. The
provider output identified the update at line 6 and the pending slice
equality. This check covers the invariant diagnostic and repair only.
