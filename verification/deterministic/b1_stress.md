# Scaling controller

[The adapter](b1_stress.py) prepares the four phase 6 comparisons
in [matrix order](matrix/plan.json). The [resolver](b1_resolver.md)
binds all 80 base slots to different directories and emits the 79
adjacent ordering constraints. Each of the five sizes has two proof
strategies with two outputs each. A separately approved promotion
adds 100 slots to that row in alternating order over five trials.
The controller never decides promotion.

## Public inputs and control checks

| Axis | Changed input | Required result |
|---|---|---|
| [Calls](stress/queue/README.md) | Queue pushes | The answer remains 23 |
| [Live objects](stress/queue/README.md) | Live scalars | A failed pop preserves the first scalar, 23 |
| [Guard depth](stress/branches/README.md) | Nested guards | Signed update and caller returning 1 |
| [Completed members](stress/prefix/README.md) | Cleanup after constructor failure | Reverse destruction and caller returning 24 |

For a Queue proof the wrong-result test requires the precise remaining
equality. The direct tactic leaves one `tail` for each push or scalar
declaration, plus the fixed steps. The live case also exposes a size
update. The reader checks the location, tactic case, context and both
sides of the equality. The planned tactic and the other axes have their
own [diagnostic checks](stress/check.py). Another control removes the
primary root from the audit report. The original audit source must
reject the smaller inventory.

The two inputs agree on the C++ sources, link, witness, any separate caller,
statement and root names before execution. The controller requests local
compilation of both proofs, including their common source files. It checks
generated program bytes, translation readbacks, axiom reports, dependency
checks, object closure, named replay and [term data](stress/README.md).
Prefix replay includes `CompositionMode` and `tests.framework.KernelDeps`.
The second proof's search path excludes the other work directory. Only
after its replay does [Judgments](stress/Judgments.lean) receive the two
object paths. It compares all named theorem types including witness and
caller statements. For a prefix it also compares the value of
`Stress.expected`. Both sides must have the same axis, size, trial,
protocol and pass. Different passes share no local products.

## Timing and missing results

The only reportable timeout is the 16-member proof at its 240 second
limit after successful input preparation. The trusted supervisor must
observe a process group kill. The reader requires status −9, no proof
object, no profile, an empty RSS file and no later stage. Peak RSS
for this proof is unknown. The observed setup and interrupted work
remain charged. Neither side gets comparison credit when either proof
times out. The other side can still have its own checked theorem. No
grouped proof replaces a missing result. Other failures stop the series.

The stage totals separate native translation, local support, proof,
caller adapter, link, witness, audit, controls, observation, replay and
comparison. `unassignedNs` includes the remaining work inside the
recorded interval. The pair total already includes the comparison.
The elapsed times of completed and interrupted owners sum to total
charged time. Account for final serialization, outer supervision and
later independent reading separately. An outer timing record alone
cannot establish a successful proof.

## Reproduction and supervision

```sh
v=verification/deterministic
python3 -IB -W error "$v/test_b1_stress.py" -v
python3 -IB -W error "$v/test_b1_resolver_public.py" -v
```

The public test regenerates the recipes and checks all 1,390 planned
commands including 170 statement comparisons for a complete series.
The tests create no child process. Four simulated series exercise
successful proofs, stops on both sides and stops on each side alone.
The three interrupted series retain 38 of 40 comparisons. Fourteen
tests passed, including changes to resealed measurements.

In a separate compatibility check the reader consumed historical
translation pairs at all 20 sizes and axes. It found 19 complete
development observations with 154 root entries, 137 named local module
acknowledgements and 134 previously compared declarations including
four local definitions. The earlier pairs shared 19 witness and five
caller objects. Their identical bytes were checked separately. The
earlier prefix acknowledgements exclude the two support modules.
The last observation ends at the interrupted proof. Ten new direct
Queue controls failed at their intended equalities in 10.35 seconds
of summed command time using prepared program objects. The reader
rejected 50 altered diagnostics.

For supervised use, obtain `src, slots, commands` through
`approved(release, snapshot, plan, review, pin, root)`. For each index
call `produce(root, src, slots, commands, pin, index, preceding, invoke)`.
Use `None` for the first predecessor and the authenticated previous
stamp thereafter. The supervisor executes the exact descriptor supplied
to `invoke(step, out, err)` with separate output files, immutable inputs,
one worker and enforced limits. Return the integer exit code or the
monitored deadline outcome `{"exit":-9,"timeout":true}`. Protect and
charge every stamp including incomplete outcomes. Supply the entire
ordered stamp list to `check(root, src, slots, commands, pin, stamps)`.

The supervisor must independently bind the installed dependency store
to the reviewed build and prevent outside writes. The reader checks
tool hashes, resolution paths and local object digests. It cannot prove
that the ambient libraries came from that build. Historical compatibility,
the synthetic tests and command resolution give no supervised timings,
performance decision or acceptance credit.

## Checkpoint handoff

At checkpoint 7 obtain the checked series and its per-owner projections
together. Use the same public slot inventory and authenticated command
order as the supervisor.

```python
report, readings = b1_checkpoint_join.stress_readings(
    root, src, slots, commands, pin, signed, outer)
```

This calls `b1_stress.check` internally. Supply the original inner stamps
as `signed` and the live barrier projection as `outer`. The supervisor must
independently authenticate the monitored deadline. Each enclosing collector
must finish successfully with the same command, receipt digest and reserved
inner interval. Its exit zero records collection, even when the proof child
exits −9. Neither the last kernel command nor any later command runs after
a proof timeout.

Keep the exact readings in owner order at checkpoints 7 and 11 and wrap
them in `b1_complete.Reading` for the final ledger. Use the independent
outer charges once. The full report retains the paired comparisons,
including failures and suppressed comparisons. Its digest binds each
owner to that report. The in-memory mutation check cannot authenticate
a supplied archive.

Completed owners retain the two checked controls and six replay roles.
The plan role identifies the compiled proof for direct execution and
the specific plan module for the planned route. The wrong-result role
points to the audited `Stress.wrong` theorem and also requires rejection
of the changed proof. Branches prove a separate provider.
Queue closes its operations in the link and the prefix caller proves
cleanup directly, so roles can share a theorem. A censored proof has
disposition `stopped`, empty credited controls and replay, and all
required roles listed as outstanding. The series remains incomplete.
These entries supply no proof, rejection, comparison, promotion or
acceptance credit. No skipped requirement is waived.
