# Numeric inference at six public proof sites

[The controller](b1_infer.py) generates one `NumericInput` and one
`NumericCheck` per matrix key. Each proof uses the existing
[physical implementation for that site](templates.md). The six goals
range from a single indexed loop rule through a buffer contract to full
invocations of `series` and `reverse_checksum`. The physical effects,
payments, shape, model and nonlinear equations remain supplied.

## Selected dependencies

For each of the five [propagation methods](propagation.md), the application
reduces the specific inference result to `.ok`, applies `accepted` and
builds `Templates.Facts` from the resulting initialization, read,
preservation and strict descent proofs. The checker independently derives
the expected predicate list from the stride and charge. For a stride of
three, for example, deletion retains caps 2, 3 and 4. The constrained
method keeps cap 2. Equal retained predicates can arise from different
methods. The recipe binds both generated source texts by exact bytes.

The audit uses kernel definitional equality against the public statement.
It checks the head of the proof and follows actual proof dependencies
through the site-specific rule, traversal and generated facts. It rejects
the earlier complete proofs, the generic all-sites theorem and a switch
to fixed templates. It checks false initiation and step candidates, a
false final condition at length one and a seven-round widening result of
`unknownFuel`. The latter gives no refutation. The full prerequisite build
includes `PropagationCases` and both template selectors. Its work remains
charged even though the new application cannot depend on the old result.

## Numeric omissions

[RemoveMode](../../tests/framework/synthesis/RemoveMode.lean) separates
the cap, affine fields and descent obligations. The residual reader
requires the complete list of goal types in order, the owner and the
assumption report. The final proof includes each manual repair.

| Route | Sites | Residuals before repair per site |
|---|---:|---|
| Explicit cap and field laws and `manualDrop` | 6 | No tactic |
| Fixed `Templates.direct` | 6 | No tactic |
| `infer_all` | 6 | 0 |
| `omit_rank` | 6 | 1 descent |
| `omit_invariant` | 6 | 2 cap goals, initialization and preservation |
| `omit_fields` | 6 | 2 field goals, initialization and preservation |

This controller supplies **30 base candidate keys** to the [resolver](b1_resolver.md).
`project(..., include_numeric=True)` also returns 36 partial numeric
recipes. They lack independent links. A [separate controller](b1_linked_infer.md)
provides 48 linked arms across all six public sites, including physical and
helper comparisons. Promotions require separate recipes.
The reverse operation already shares a helper across these numeric cuts.
The [contract-only procedure](../../tests/framework/discovery/README.md)
has a separate evaluation.

## Development observations

Each of the 66 proof pairs elaborated in its own directory with prepared
public dependencies. Named kernel replay acknowledged both modules in
every directory. All application reports contained only `propext`,
`Classical.choice` and `Quot.sound`. All 30 expected obligations matched.
The token counts use `framework_measure.py`. Repeated generated inputs
are counted on every occurrence. Times sum individual commands recorded
by GNU time with one Lean thread.

| Group | Pairs | Input tokens | Audit tokens | Input s | Audit s | Named replay s |
|---|---:|---:|---:|---:|---:|---:|
| Candidate comparison | 30 | 8,760 | 23,904 | 15.34 | 55.92 | 62.28 |
| Numeric omissions and controls | 36 | 1,974 | 22,788 | 15.63 | 63.27 | 72.46 |

Peak RSS was 1,884,704 KiB. These figures exclude preparing the
dependencies. They establish local compatibility only. A separate
static test resolved twelve representative graphs against 321 source
paths and 227 support objects with their traces. It executed no jobs.

Three deliberate changes at `stride` preserved the statement and passed
elaboration of the input. The original downstream check rejected
`Templates.Stride.template` at dispatch, `Templates.Stride.rule
(Templates.direct .stride)` on the forbidden direct dependency, and
substituting `infer_all` for `omit_rank` on the forbidden `inferDrop`.

## Inspect one case

Use the prepared public imports from [templates](templates.md) and
[inference removal](inference-removal.md), including `PropagationControls`
and `tests.framework.AuditModules`. Set `support` to those Lean paths.
Choose a distinct output directory for each key.

```sh
v=verification/deterministic
python3 -IB -W error "$v/test_b1_infer.py" -v
out=$(mktemp -d)
python3 -IB - "$out" stride deletion <<'PY'
import sys
from pathlib import Path
sys.path.insert(0, "verification/deterministic")
import b1_infer as b
_, out, case, arm = sys.argv
s, = [r for r in b.rows(b.cov.policies()[1]).values()
      if r["case"] == case and r["arm"] == arm and r["arm"] not in b.UNBOUND]
for name, render in [(b.MEASURED, b.application), (b.AUDIT, b.audit)]:
    with (Path(out)/(name + ".lean")).open("x") as f:
        f.write(render(s))
PY
export LEAN_NUM_THREADS=1 LEAN_PATH="$out:${support:?set the selected public imports}"
for mod in NumericInput NumericCheck
do
  lean -j1 -DElab.async=false -R "$out" -o "$out/$mod.olean" "$out/$mod.lean" || exit 1
done
leanchecker -v NumericInput NumericCheck
```

## Supervisor interface

Use `approved(release, snapshot, plan, review, pin, root)` to recover
the roster, commands and gaps. The anchor names the compilation of
`NumericInput`. For the corresponding serial slot call
`produce(root, src, slot, job, pin, invoke)`. The supervisor executes
each exact step under its supplied environment and limits. Merge both
output streams into the supplied binary file. Return integer `exit`,
`userUs`, `systemUs` and `peakKiB` fields. Protect the immutable inputs,
single-worker schedule, enclosing resource limits and clock. Retain
the returned stamp independently. Charge the whole controller interval
including setup, failed work and postprocessing.

Call `check(root, src, slot, job, pin, stamp)` against the approved job.
The reader reconstructs source and support pins, translations, clocks,
stage records, object closure, replay acknowledgements, prices and
unresolved roles. Its [verification routine](development/replay.py)
requires the full graph and both generated roots have separate replay
commands. A failed directory is retained. The synthetic test of receipt
publication replaces proof verification with fixture data. The local
development observations above do not supply a supervised receipt.
