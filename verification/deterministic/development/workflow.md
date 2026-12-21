# Ordered public package trial

[workflow.py](workflow.py) runs one serial trial on the public A, B and Both
recipes. It requires the trusted, built [package toolchain](../packages/README.md)
in a committed Git checkout with no pending changes. Use the repository root,
Linux, Python 3.11 or newer, the pinned elan toolchain, and the system tools
in `/usr/bin` including Bash, GNU patch, Clang 22, g++ and sha256sum. Leave
the verifier, Lake dependencies, installed tools, checkout and trial at their
original paths through checking. Each Lean invocation uses one worker.

Choose an external directory with space for four full package verifications
and an edited relink. The trial creates its own new child. Keep shell
redirections outside that child.

```bash
set -eu
dev=verification/deterministic/development
python3 -IB "$dev/test_workflow.py"
work=$(mktemp -d)
out="$work/trial"
python3 -IB "$dev/workflow.py" plan "$out" > "$work/plan.json"
python3 -IB "$dev/workflow.py" run "$out" > "$work/result.json"
python3 -IB "$dev/workflow.py" check "$out" > "$work/checked.json"
cmp "$work/result.json" "$work/checked.json"
```

Only `run` executes package, Lean and replay commands. It accepts no
previous verification directory. The process locks the trial directory and
writes `manifest.json` with the Git commit and tree, input and executable
digests, environment and serial commands. Each command has a separate
`log/NAME` containing stdout, stderr, exit status, monotonic interval and
digests for its own output trees. Launch errors and missing outputs leave a
failure record with the available logs. Keep failed trials. A partial trial
has no valid index. Use a new directory for a distinct attempt.

## Schedule and verification

The schedule has 27 producer and control commands followed by seven Python
readers. The following counts are requirements for the retained inner logs.
They exclude the enclosing wrappers and extra audits.

| Step | Claims including controls | Replay modules | Inner commands |
| --- | ---: | ---: | ---: |
| A alone | 6 | 26 | 39 |
| B alone | 6 | 24 | 31 |
| Both, including AB and BA | 24 | 84 | 111 |
| Original projected AB | | 8 | 11 |
| Edited relink | 24 | 84 | 107 |
| Edited projected AB | | 8 | 11 |
| Separate full verification of the edited installation | 24 | 84 | 111 |
| Incompatible provider | 8 control reports | 5 native and 1 control | 19 |

The initial [open caller](../edit-package/comparison.md) and its
[direct dependency audit](../edit-package/dependencies.md) finish before
the edit is prepared. The same caller is checked after the edit. Each
audit compiles in a separate directory using the matching projection and
provider paths. Both require the 39 declarations, 40 direct edges, exact
assumption reports and two replay acknowledgements. This traces the
installed client to the B destructor transport. The installation controls
exercise a duplicate installation and eleven specific rejections.

`check` reconstructs the plan from this checkout. It checks receipt order,
output hashes, directory membership and the published `index.json`. It derives
440 inner job names in order from the recipes and readers, checks each exit
and elapsed time, and compares isolated and paired installs with the bundles. It independently repeats only the seven
data readers using regenerated arguments and compares their JSON with the
retained reports. The readers cover [A, B and Both](../package-audit/README.md),
[relink with a separate rebuild](../package-audit/relink.py),
[the paired projections and their mutation tests](../package-audit/projected.md),
and [the incompatible supply](../package-audit/bad_supply.md). Both paired
commands require `--initial` and `--ordered`. The gate checks 53 rejection
names and reasons. The projected reader checks the control sources, objects
and six acknowledgements including `Reject` and `EditAudit`. The only allowed inner
failure is the exact provider diagnostic for the increment by two.
All enclosing commands must return zero.

The comparison recomputes the five omitted B elaboration times from this
trial's original Both verification and reports revalidation separately.
Child timings are nested in the outer elapsed times. Do not add them or
interpret omitted work as net savings. Named replay acknowledgements yield
zero additional body credits. The [occurrence study](../package-audit/occurrences.md),
plain Lake baseline, unavailable producer trees, and final acceptance are
separate obligations. This gate trusts the local build and recorded execution.
External object roots are taken from the installed build. The gate neither
reconstructs that build nor authenticates coordinated replacement of logs
and artifacts.

The protocol tests read the public recipes, source declarations and command
plans and exercise synthetic records with every subprocess mocked. They
provide no package result or live chronology.
