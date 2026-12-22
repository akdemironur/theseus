# From signed arithmetic to the checksum invocation

All six theorems cover the same imported `reverse_checksum`. On a live
list of `n ≤ 65,535` nodes with room for `3 + n` slots and an ordinary
caller, each establishes the [original postcondition](../RecurrenceCall.lean).
The result is the triangular sum, the list is live in reverse order and
the exact charge is `3 + n`. The proof retains the write footprint,
caller continuation, public representation and empty event word.

| Local execution | Fixed progress facts | Inferred progress facts |
|---|---|---|
| [Original arithmetic](ChecksumDirect.lean) | `Direct.fixed` | `Direct.generated` |
| [Checked linear traces](ChecksumReplay.lean) | `Replay.fixed` | `Replay.generated` |
| [Pure dispatcher](ChecksumDispatch.lean) | `Dispatch.fixed` | `Dispatch.generated` |

Each generated theorem universally quantifies over `Propagation.Method`.
The progress comparison uses the same [template](../TemplateChecksum.lean)
and the same supplied local effects. The arithmetic comparison changes
the proof of two actual writes. [Updates](ChecksumBridge.lean) requires
the statement equation, execution with the precise live slots and
preservation of the recurrence. It assumes no whole-loop result.

## How the argument is exposed

[ProofEdge](ProofEdge.lean) takes two to twelve distinct, closed,
monomorphic theorem names in dependency order. The first supplies a
proposition. Each later body must refer directly to the preceding name
and no other path name. The elaborator substitutes under binders using a
local premise and abstracts it at the end. It checks that the premise
survives reduction, compares the declared target and calls the kernel on
the lambda. Ordinary declaration checking follows. An occurrence alone
cannot establish that the premise is mathematically necessary.

Here the programmer names the path from `checksumStep` through
`pairUnderNode`, `body`, `traverse` and `call` to `invocation`. The original
proof bodies are elaboration inputs. [Independent checks](ChecksumEdgeAudit.lean)
put the old leaf back, fold matching subterms into the four intermediate
names and compare with the original invocation body. The checks inspect
the actual inputs in all six applications, exclude all five completed
parent theorems from the resulting dependencies and inventory seven shared
compiler helpers. Only the direct arm uses `checksumStep`. Only the trace
arm uses `Pure.Linear.replay`. The checked roots used at most `propext`,
`Classical.choice` and `Quot.sound`.

[Eight controls](ChecksumEdgeControls.lean) challenge the frame, order,
update identity, uniqueness, final endpoint, required premise, unused
premise and kernel application of a wrong input. The first draft of the
dependency check also excluded legitimate compiler helpers because they
shared name prefixes. The final check distinguishes the exact five names
and the seven permitted helpers.

## Focused reproduction

From the project root use Bash and the pinned toolchain. Prepare
`LEAN_PATH` with [template objects](../../../../verification/deterministic/templates.md#focused-reproduction),
the [pure proofs](../../../../verification/deterministic/dispatch.md#checked-checksum-arithmetic)
including `tests.framework.pure.ChecksumCertificate` and `DispatchChecksum`,
and `tests.framework.AuditModules`. Use one module root for the dotted
`tests` imports. Set `out` to a new absolute external directory.

```bash
set -eu
mkdir "$out"
src=tests/framework/synthesis/edges
export LEAN_PATH="$out:$LEAN_PATH" LEAN_NUM_THREADS=1
modules=(ProofEdge ChecksumBridge ChecksumDirect ChecksumReplay ChecksumDispatch
         ChecksumEdgeControls ChecksumEdgeAudit)
for name in "${modules[@]}"; do
  lean -j1 -DElab.async=false -R "$src" -o "$out/$name.olean" "$src/$name.lean"
done
for name in "${modules[@]}"; do leanchecker -v "$name"; done
```

## Incremental development costs

| Module | Physical lines | Lexical tokens | Object bytes | Compile s | Named replay s |
|---|---:|---:|---:|---:|---:|
| ProofEdge | 75 | 708 | 515216 | 0.59 | 2.11 |
| ChecksumBridge | 25 | 185 | 306912 | 0.65 | 2.19 |
| ChecksumDirect | 13 | 75 | 10200 | 0.50 | 2.14 |
| ChecksumReplay | 17 | 96 | 11704 | 0.49 | 2.13 |
| ChecksumDispatch | 15 | 96 | 11368 | 0.50 | 2.14 |
| ChecksumEdgeControls | 45 | 415 | 72560 | 0.64 | 2.12 |
| ChecksumEdgeAudit | 131 | 1749 | 539448 | 6.00 | 2.12 |

Each time is one process including startup with prepared imports. Bridge
compilation includes abstraction at 11 ms and 119,171 raw heartbeats and
explicit kernel validation at 52 ms and 594,708 raw heartbeats. The table
omits prior proof development and imported objects. It supports no paired
speed or total effort claim. Named replay checks declarations. Compile
the audit source to execute the term inspections.
