# Initial proof plan on the third engine

The [selection](README.md) at `a157786` followed the [engine freeze](../../docs/FrameworkSnapshots.md#third-snapshot).
The [plan](attempt.py) and [receipt](initial.json) fix every provider,
helper, contract-only caller, negative control, link, safety theorem and
witness before translating, running or checking any of the 39 subjects.
Two expansions must agree on every source, proof and group. This step
checks the plan inventory. It does not establish that any proof works.

All provider proofs and their history lemmas are interactive. They
adapt the earlier constructor, frame, update and cleanup proofs. The
[PairFold proof](providers/array) must preserve a completed sum while
resetting the other cell in the same block. The [Gauge proof](providers/dynamic)
must preserve either allocation across changes to its peer and handle
a short-circuit query. The [Interlock proof](providers/lifetime) must
account for two deletions and a null assignment in the conflict arm.
Both scalar owners reuse [LagFresh and LagIncoming](../round1/assisted/shared).
Interlock also uses the single-field observer from that directory.
The paired application reuses the complete array and lifetime providers.

There are 37 byte-distinct provider files, 3,665 lines and 53,254 tokens.
Billing them at every application gives 588 files, 58,212 lines and
844,586 tokens. Count contracts, callers and emitters separately. The
909 groups include 540 helpers, 48 provider claims, 48 contracts and
39 each of the header, program, caller, control, link, safety and
witness roles. Keep every blocked unit in these denominators.

The theorem in each Caller module has just the public law premises,
the translated client and the predicted closed result. The only tactic
is `cpp_client`. Premises for operations that can be skipped by a guard
carry a leading underscore in every case. Keep all premises in the
theorem even when a path skips a call. The provider proofs become
available separately in Link. A pass for an open caller earns automatic
credit only after the entire case succeeds, including the control.

## Execution

Continue from [the input commands](README.md#reproduce-the-inputs).
Keep all logs and complete both ledgers before inspecting results.

```sh
python3 -B "$v/attempt.py" "$work"
meter=scripts/framework_evaluate.py
python3 -B "$meter" run "$work/attempt" "$work/first"
python3 -B "$meter" check "$work/attempt" "$work/first"
python3 -B transfer/round1/observations.py run "$work/frozen" "$work/observations"
python3 -B transfer/round1/observations.py check "$work/frozen" "$work/observations"
```

The commands retain failures. Check the eligibility and outcome fields
of the reports separately from the exit status of the ledger checks.
