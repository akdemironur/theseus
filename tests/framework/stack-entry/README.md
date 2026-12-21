# The public stack from its first call to its final outcome

The same checks now follow both the [earlier open client](../finite-open/OpenClient.lean)
and [StackCase.caller](../public-entry/StackOpen.lean). The latter uses
[PublicEntry](../../../Theseus/Framework/PublicEntry.lean), the rule also
used by [Award](../public-entry/AwardOpen.lean). The library still supplies
a [list model](../finite-open/OpenModel.lean) and the contracts of all six
operations. No stack-specific tactic is registered by the new client.

## What the checks establish

* [PublicCalls](PublicCalls.lean) checks all five live arguments of
  `PublicEntry.begin` at the forwarding step. [LiveCalls](../finite-rows/LiveCalls.lean)
  then checks the program, selected block, entry proof, storage declaration,
  nine calls, final storage and return. The third push takes the refusal
  path. Popping an empty stack returns 2. Closing restores zero.
* [ProviderRows](../finite-rows/ProviderRows.lean) checks the 36 direct
  operation proofs separately. [PublicInstall](PublicInstall.lean) uses
  [LiveInstall](../finite-rows/LiveInstall.lean) to follow the arguments
  from the [installed link](../public-entry/StackInstall.lean) through
  the client and all public projections, including sequence ownership
  and normal termination. It rejects four replacements of the same type.
* [StackFinal](StackFinal.lean) uses `cpp_finite_outcome`. The result is
  `∀ o, OutcomeOf BitStack.program o ↔ o = .normal 20120111`.
  [StackResultAudit](StackResultAudit.lean) checks actual dependencies,
  module scope, registrations and the arguments of `onlyWitnessed`.
  The safety proof must come from the installed certificate and the
  reverse implication must use the [independent witness](../finite-open/OpenWitness.lean).
  The two controls reconstruct a certificate from projections and
  recover a witness through an alternative outcome proof. The kernel
  accepts their types. The inspection rejects both substitutions even
  with the expected term available in an unused binding.

The checks read proof terms after elaboration. They do not produce the
proofs they inspect. The log reader checks consistency of records.
It cannot attest to the execution of a compiler or a replay command.

## Use the prepared entries

From the repository root use the built `Theseus.Framework.FiniteOutcome`
module and set `stack` to the [open stack](../finite-open/README.md)
output, `native` to its translation directory and `entry` to the
[public entry](../public-entry/README.md) output. Choose a new external
directory `rows`. Use absolute paths. The first command invokes only
shell and the existing Lean toolchain. The following commands measure
and check the outputs offline.

```sh
bash tests/framework/stack-entry/check.sh "$stack" "$entry" "$rows"
f=verification/deterministic/finite-cost
old="$stack/public/OpenEntry.lean"
body="$entry/sources/StackBody.lean"
python3 -IB "$f/public_rows.py" "$native" "$old" "$body" \
  "$rows/ProviderRows.log" "$rows/PublicCalls.log" "$rows/PublicInstall.log" \
  "$rows/StackResultAudit.log" "$rows/replay"
python3 -IB "$f/test_public.py" "$native" "$old" "$body"
```

The [phase selector](../../../verification/deterministic/development/phases.md)
also accepts `call 12 finite-public "$stack" "$entry" "$rows"`.
The [reader](../../../verification/deterministic/finite-cost/public_rows.py)
compares each native call site and reply with the list model. It recovers
rows 0, 8, 16, 12, 33, 26, 23, 22 and 1 in order. It requires seven
named replay acknowledgements. Only the source comparison reads the
earlier projected file. The old caller is outside the public proof.

## Matched positive source scope

The [meter](../../../verification/deterministic/finite-cost/public_cost.py)
starts with the [earlier price](../../../verification/deterministic/finite-cost/open.md).
Both arms include the same model, provider, witness, entry link, finite
engine and outcome rule. The comparison replaces the caller, link,
outcome, scoped entry tactic and emitter with the public caller, its
installation, automatic outcome, shared entry rule and emitter invocation.
Both generated blocks contain 3,433 tokens. Their bytes agree after
renaming the declaration.

| Scope | Mechanical tokens | Authored tokens | Tokens including setup | Physical lines |
|---|---:|---:|---:|---:|
| Earlier open entry | 4,368 | 6,466 | 7,014 | 707 |
| PublicEntry | 4,447 | 6,631 | 7,216 | 724 |
| Change | +79 | +165 | +202 | +17 |

The public rule adds a uniqueness proof and a reusable entry interface.
Both prices charge all selected support, including invocations, limits,
scope choices and projection machinery. Neither deducts shared work.
Controls, audit scripts, more distant imports and generated source are
outside this positive comparison. The development check used prepared
objects and the existing provider inspection. It does not score a
frozen first attempt or an unseen library.
