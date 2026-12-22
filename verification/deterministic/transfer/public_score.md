# Binding the public stack report

The [reader](public_score.py) targets the isolated development job `finite-open`
and its `LinkedRows` root. It preserves the original selection schema.
`recorded` means trial zero has a complete published index and successfully
rechecked records. `miss` means the first journaled disposition was failed
or interrupted. An open, corrupt or missing record is an error. No
disposition classifies assistance or establishes a clean run, prior
exposure, eligibility, timing, engine adoption or transfer credit.

The [Git lock](lock.md) must assign the finite engine modules compiled by
this job to `roles.engine.files`. The reader compares the driver's actual
source digests to that Git plan. It checks the current driver context
and reuses the existing checkpoint verifier, per-stage reader, raw row
inspections and index reconstruction. It does not launch a worker.
Production context checks still query Git and the installed toolchain
through the existing readers. Use the original paths and installation.
The Git revision, public driver source-map hash and run context are
distinct identities.

## Engine and example boundary

The stack check requires the following sixteen implementation inputs in
`roles.engine.files`. Each must occur exactly once in the compilation order,
with its canonical module name, source path, compilation root and a true
compile flag. The source map must match the independently pinned Git bytes.
Additional ordered `Theseus.Framework.Finite*` modules also need this review.

| Source directory | Required modules |
| --- | --- |
| `Theseus/Framework` | Finite, FiniteAPI, FiniteClient, FiniteLink, FiniteMode, FiniteOutcome, FiniteSequence, FiniteWitness, PublicEntry |
| `tests/framework/finite-open` | ParametricClient, EntryLink, ProjectEntry |
| `tests/framework/finite-hidden` | HiddenTable, HiddenClient, HiddenInstall, HiddenSequences |

[ProjectEntry](../../../tests/framework/finite-open/ProjectEntry.lean)
is included because it emits the statement used by the client. Its
entry point names this program and its output declaration. Reviewing it
as a tool gives no evidence of generality. The [public contract](../../../tests/framework/finite-hidden/StackContract.lean)
and [private representation](../../../tests/framework/finite-hidden/StackRepresentation.lean)
remain application inputs. Keep every other file under the four
`tests/framework` directories `finite`, `finite-open`, `finite-hidden` and
`finite-rows` out of `roles.engine.files`. This includes C++ fixtures,
the stack-specific proofs, witnesses, controls and audits. Their source
identities are bound separately by the plan. They may also appear under
`roles.engine.evidence` or another appropriate role. Listing an engine
input only as evidence fails the implementation check. These rules apply
to the stack receipt. The general Git lock still permits overlapping roles.

## Interface

Begin with an independently retained policy pin, public Git lock pin
and publication event digest. The `prefix` file has the same schema as
[the selection journal](selection.md) with exactly three events, in
order. These are `contracts`, `script` and `publication`. The reader
checks their contents, links and final digest before opening the trial.
After the public attempt and before any selection, point `out` to its
original external development directory.
All paths supplied as arguments below must be absolute and direct.

```sh
gate=verification/deterministic/transfer/public_score.py
python3 -IB "$gate" receipt "$out" "$review" "$prefix" --lock-sha256 "$lock_pin" \
  --policy-sha256 "$policy_pin" --publication-sha256 "$publication_pin"
```

Retain `event.evidence` independently as the first pin. Journal exactly
the returned `event` as the fourth event. The digest binds the preceding
publication, engine, context and first exit including the initial begin
and sealed trial tree. The first digest does not change on recovery.
Keep the latest journal pin separately. The later check requires an
otherwise valid selection document.

```sh
python3 -IB "$gate" check "$out" "$review" "$journal" \
  --policy-sha256 "$policy_pin" --journal-sha256 "$tail_pin" \
  --lock-sha256 "$lock_pin" --first-sha256 "$first_pin"
```

The first command binds the reviewed policy and its publication to the
trial. The second checks both against the complete selection journal.
An earlier score from `finite`, `finite-outcome`, a prepared public
client, aggregate prices or a later retry cannot stand in for this job.
The count and order of failed or interrupted attempts are disclosed.
Their raw snapshots are retained, without attributing a specific proof
failure to a process interruption. The first pin authenticates no later
attempts. Use separate custody of the latest development head to detect
removal of a later suffix. This still requires trustworthy tools, logs,
reviewed lock roles and an independent witness of the original attempt.

## Focused checks

From the repository root run `python3 -IB -W error verification/deterministic/transfer/test_public_score.py`.
One test checks the registered public source graph directly.
Omitting any of the sixteen required modules from the engine role fails
the check. Fourteen further tests use the public synthetic selection and lock fixtures,
with invented Git objects and a small temporary journal. They exercise
the actual checkpoint and index readers while substituting the worker
verifier, registered plan and toolchain. No Git or external process is
allowed during these test cases. A control retags a successful recovery
as the first score and reseals the entire selection journal. The metadata
reader accepts it and this binding rejects it. A second control replaces
the entire run with a later success. The retained first pin catches the
substitution.
Other controls swap two reviewed source paths, remove a graph node,
change a compilation root or flag, omit a source digest, alter the
compilation order's membership, move an implementation input to evidence,
or classify example material as implementation. A synthetic additional
finite module also requires explicit engine review.
