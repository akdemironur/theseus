# Three proofs of the relinking law at two chain callers

The [three arms](../../tests/framework/synthesis/ChainCompareRun.lean)
prove the same reversal operation, linked caller and checksum invocation.
Both consumers use one [ticket law](../../tests/framework/synthesis/ChainCompareLaw.lean)
at every endpoint. All names below live in `Theseus.Tests.ChainCompare`.

```lean
∀ (γ : GName) (xs : List Node) (b : Addr),
  tickets γ (relink shape b [] xs) = tickets γ (shape.rows xs.reverse b)
```

| Arm | Reversal operation | Linked reversal | Checksum split |
| --- | --- | --- | --- |
| Library and fold conversion | `libraryOp` | `libraryReverse` | `libraryChecksum` |
| Manual induction | `manualOp` | `manualReverse` | `manualChecksum` |
| Generated induction | `generatedOp` | `generatedReverse` | `generatedChecksum` |

## What changed

* [Library](../../tests/framework/synthesis/ChainCompareLibrary.lean)
  tries `cpp_aux_lookup`. Its fixed vocabulary leaves the law open.
  The completed arm supplies `push` and an induction `asFold` converting
  the recursive model to a left fold. `List.foldl_hom` maps the reversed
  prefix to its front address and ordered tickets.
  `List.foldl_flip_cons_eq_append'` computes that prefix.
  **Lookup alone remains a failed arm.**
* [Manual](../../tests/framework/synthesis/ChainCompareManual.lean)
  generalizes the endpoint and carried tickets. The tail step uses
  `List.reverse_cons`, `Shape.rows_append` and append associativity.
* [Generated](../../tests/framework/synthesis/ChainCompareSearch.lean)
  calls [`cpp_aux`](auxiliary.md) once on the arbitrary-endpoint law.
  After public lookup and one congruence step, proposal 3 proves
  `relink shape b ys xs = shape.rows xs.reverse b ++ ys`.
  Proposals 0 and 1 leave the changing endpoint fixed. Proposals 2 and 4
  put the carried tickets first. All four stall, and 5 also succeeds
  but is unused. Discovery reported 1,244,927 raw heartbeats. The
  independent replay control selected 3 with 260,581 raw heartbeats.
  These are individual tactic traces, excluding enclosing elaboration
  and the other controls. Neither caller submits another search.

## Checked boundaries

The [common proofs](../../tests/framework/synthesis/ChainCompareCaller.lean)
use the physical [link update](../../tests/framework/synthesis/AuxiliaryReverse.lean)
through `accumulate`. After the final store, `update` converts the batch
at null. `realize` uses the original all-choice path with room for
`n + 2` slots. `caller` installs that operation alongside separately
selected construction, destruction, empty, push, pop and clear proofs.
The linked `VerifiedMain` requires return value 42 and excludes exceptions.

The [checksum target](../../tests/framework/synthesis/AuxiliaryChecksum.lean)
uses the actual `piece` and `splitResult` definitions. `divide` needs
the arbitrary middle address for both separation and reassembly.
`splitCall` uses the [checked invocation](../../tests/framework/synthesis/InvariantList.lean)
with `n ≤ 65535`, an ordinary continuation and room for `3 + n` slots.
It retains the triangular result, empty event word, exact charge, footprint,
live reversed identities and separately accessible pieces. This is an
indexed call rule. There is no whole checksum executable claim here.

The [controls](../../tests/framework/synthesis/ChainCompareControls.lean)
prove the empty, step, support and repeated-child laws for every arm.
For two nodes with equal payloads, the first link can be issued to the
second node, while a null successor contradicts the actual load.
The reversed accumulator order has the wrong first owner key.
The checker rejects proposal 2, replay at a stale address, a sibling
input and a null-only theorem at the checksum cut.

The [audit](../../tests/framework/synthesis/ChainCompareAudit.lean)
compares each law and all nine application types to published judgments.
It checks the exact function and argument of each application after
contracting implicit argument lambdas. It follows dependencies through
the real updates and invocation, excluding the other two arms, previously
completed client and operation proofs, old generated helpers and the
bundled list implementation. The previous modules remain available as
imports. All 30 axiom reports were confined to `propext`, `Classical.choice`
and `Quot.sound`. All eight new module names replayed.

## Local costs

The [project lexer](../../scripts/framework_measure.py) strips comments
and counts `WORD` matches. Counts include handwritten hints, explicit
generalization, statements and the failed lookup check. Each arm pays
for one helper file. The two-client union pays for that file once.

| Arm | Helper block | Helper file | Reverse | Checksum | Union |
| --- | ---: | ---: | ---: | ---: | ---: |
| Library and conversion | 224 | 256 | 1043 | 936 | 1581 |
| Manual | 113 | 148 | 935 | 828 | 1473 |
| Generated | 12 | 30 | 817 | 710 | 1355 |

Helper blocks span lines 8–24, 6–16 and 5–7 of the respective files.
The first includes 108 tokens for `push` and `asFold`. The caller columns
include the helper file, `Law` file (69), `Caller` lines 1–15 (73),
then lines 16–72 for reversal (629) or 73–118 for checksum (530).
Each selected declaration in `Run` costs eight more tokens, two for
reversal and one for checksum.

Counting all new files instead gives 3,926 tokens, including every arm,
all of `Caller` (1,266), `Run` (128), controls (982) and audit (1,047).
The underlying `Auxiliary` and `AuxiliaryMode` modules add 2,130 and
1,091 tokens if charged in full. All arms import that infrastructure.
The table excludes earlier proofs, native inputs and the rest of the
framework. These are local source costs with manual model and physical
proofs shared. They establish no end-to-end saving or performance result.

## Focused reproduction

Keep `AuxiliaryCases`, `AuxiliaryReverse`, `AuxiliaryChecksum` and their
dependencies from [helper discovery](auxiliary.md) on `LEAN_PATH`.
Include the project installation, `Theseus.Applications.ChainAPI` and
`tests.framework.AuditParts`. Choose a new absolute `out` directory.
Run in Bash from the repository root.

```bash
set -eu
mkdir "$out"
export LEAN_NUM_THREADS=1 LEAN_PATH="$out:$LEAN_PATH"
src=tests/framework/synthesis
mods=(ChainCompare{Law,Library,Manual,Search,Caller,Run,Controls,Audit})
for m in "${mods[@]}"; do
  lean -j1 -DElab.async=false -R "$src" -o "$out/$m.olean" "$src/$m.lean"
done
leanchecker -v "${mods[@]}"
```
