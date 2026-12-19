# Paired callers after the nested return repair

This opt-in check uses the existing [quote inputs](paired/spec.md),
[typed generator](../../fuzz/examples/transfer2.rs) and
[provider corrections](assist.py). It contributes no first-attempt credit.

Run from a built current checkout. Choose an unused output directory.

```sh
out=$(mktemp -d)/paired
python3 -B scripts/framework_paired_clients.py run "$out"
python3 -B scripts/framework_paired_clients.py check "$out"
python3 -B tests/framework_paired_clients.py "$out"
```

The [driver](../../scripts/framework_paired_clients.py) checks six draws
at seed 84027311 and uses Ephyra replay to recover every tuple. The
first payment in draw 2 is nine. It is rejected. Three additional
program runs repeat that source, shrink its payload and spelling to
zero in two typed steps, and change only the reduced funding choice to
the adjacent ten. That last change takes the other branch. The six
draws cover both declaration orders and all three guard forms. Four
take the early return. Across the nine executions, six return directly
from the inner block. Their client audits require both
`Run.innerCall` and `Table.Operation.returning`.

Build the two interactive providers once against the same umbrella
header and public models. Each separate client imports only its native
program and those public models. One `cpp_client` invocation proves the
open claim. A separate link requires both provider claims, then the
normal-result and reachability checks cover the same exact answer.
A wrong answer must stop at a caller obligation. The same evaluator
checks the terms, import boundaries, allowed axioms and kernel replay.
There are 26 common groups and six per case, including each rejection.

The [observation checks](../round1/observations.py) compare the
predicted answer, fixed allocation and release identities, empty exit
inventory, complete coalesced search within 10,000 steps and a million
nodes, and GCC and Clang at O0 and O2. Successful allocation is assumed.
Each replay or reduction has its own ledger. The data-only checker
reconstructs the typed selection, inputs, proof plans and evidence
from trusted project sources. It runs no generated code, compilers,
generator or Lean commands. The [controls](../../tests/framework_paired_clients.py)
check for changed replay values, altered sources, proof edits,
incorrect ownership observations, missing replay evidence, a wrong
diagnostic and an extra compiled module.

The isolated pilot passed with 71 successful module replays and 61 audit
reports. The integrated development run at the third engine revision
repeated all 80 groups, including the nine rejected claims. The full
driver took 606.44 seconds and peaked at 1,876,488 KiB under overlapping
work. The independent check and all seven corruption controls passed.
