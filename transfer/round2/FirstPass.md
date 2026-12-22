# Initial proof plan on the second engine

The [selection](README.md) was committed at `e860707` after the
[engine freeze](../../docs/FrameworkSnapshots.md#second-snapshot). The [plan](attempt.py)
and [fingerprints](initial.json) fix every proof file and its class.
No import, compilation or execution of any selected case or provider
preceded this plan. These are untested first attempts. Two independent
expansions of the plan matched byte for byte.

The provider proofs explicitly supply mathematical and machine-level
lemmas for their implementations. They adapt the constructor, teardown
and ownership proofs in the first round. The [three unchanged pointer
helpers](../round1/assisted/shared) are also charged. The attempt uses
35 byte-distinct provider files with 3,084 lines and 42,467 tokens. Counting
each linked program separately gives 587 files, 52,726 lines and 740,241
tokens. These are **interactive** attempts, including the history theorems.
Keep contract definitions and application emitters separate in the report.

The client module imports the public models and caller translation.
No provider, observed execution, intermediate value or selected path
enters the invocation. Method hypotheses are uniformly marked as
potentially unused. A short circuit may avoid an operation. All premises
remain in the theorem. The caller attempts use only `cpp_client`.
Each link separately supplies concrete laws from the provider proofs.

Require 39 cases and 908 groups, including 539 helpers, 48 applications
of three provider claims and 39 negative controls. Keep all blocked
dependencies. An open caller alone cannot earn automatic credit.

## Execution

Use [the input commands](README.md#reproduce-the-inputs), then continue
in that shell. Keep all logs. Finish both ledgers before reading any
diagnostics or attempting repairs. The observation driver is unchanged.

```sh
python3 -B "$v/attempt.py" "$work"
meter=scripts/framework_evaluate.py
python3 -B "$meter" run "$work/attempt" "$work/first"
python3 -B "$meter" check "$work/attempt" "$work/first"
python3 -B transfer/round1/observations.py run "$work/frozen" "$work/observations"
python3 -B transfer/round1/observations.py check "$work/frozen" "$work/observations"
```

These commands record unsuccessful groups as well. An exit code of
zero means the measurement completed. Only the checked group outcomes
can establish success.
See the [first results](InitialResults.md) for all 908 outcomes.
