# Bounded control selection

[Residual.lean](../../../Theseus/Framework/Residual.lean) specializes a
list of up to eight statement queries. Each query requires a unique key,
the exact function index, a path from its body and the requested statement
form. Missing, ambiguous and unsupported sites fail the entire table.
The [elaborator](../../../Theseus/Framework/ResidualMode.lean) reduces a
closed table and emits its literal rows. A separate kernel equation in
[ResidualPrograms](ResidualPrograms.lean) checks each result.

| Public program | Fixed sites | Dynamic branch points |
| --- | --- | --- |
| `clear_all` | Loop at `[0]` and body block at `[0,1]` | Loop test |
| `IntQueue` | For both push and pop, branch at `[0,0]`, refusal block at `[0,0,1]`, skip at `[0,0,2]` and success return at `[0,3]` or `[0,4]` | Full and empty checks |

The direct interpreter repeats source selection and computes the actual
machine successors. The residual procedure indexes the emitted rows,
appends caller code and, where necessary, enters a scope. The soundness
theorem equates the complete successor lists even at an out-of-range index.
[ResidualOperations](ResidualOperations.lean) additionally proves a unique
source occurrence, an all-choice silent segment and a weakest-precondition
rule for every valid site. Memory, stack, caller code, history, assertions
and postconditions are universally quantified. [ResidualControls](ResidualControls.lean)
covers both Boolean outcomes at every test with a supplied all-choice
evaluation of its guard. It rejects the wrong statement form, a table over
budget and a same-length replacement that deletes the positive arm.
The latter changes the actual outgoing state for every caller.

The generic rules leave guard evaluation and memory safety to each
consumer. The empty-call comparison below discharges them for one
complete invocation.

## Focused reproduction

Use the built public project with the pinned Lean toolchain, including
`Theseus.Framework.Revalidate`, `Theseus.Framework.Normalize`,
`Theseus.Library.Queue.Links` and `Theseus.Library.Queue.Calls`.
Choose an absolute new directory `out`
outside the checkout. Use `input` for an existing trusted directory
containing the native `EraseInput.lean` and its checked `.olean`. Use
`audit` for the trusted object root containing `tests/framework/KernelDeps`,
`AuditModules` and `AuditParts`. Run these commands under Bash from the
project root.

```bash
set -eu
export LEAN_NUM_THREADS=1
.lake/build/bin/theseus import tests/framework/erase.cpp "$input/EraseInput.lean" --name InvokeCases.erase
mkdir "$out"
mkdir -p "$out/Theseus/Framework"
lib="$PWD/.lake/build/lib/lean/Theseus"
for child in "$lib"/*; do
  if [[ ${child##*/} != Framework ]]; then ln -s "$child" "$out/Theseus/"; fi
done
for dep in "$lib"/Framework/*.olean; do
  if [[ ${dep##*/} != Residual*.olean ]]; then ln -s "$dep" "$out/Theseus/Framework/"; fi
done
ln -s "$input/EraseInput.olean" "$out/"
ln -s "$audit/tests" "$out/tests"
export LEAN_PATH="$out:$(lake env printenv LEAN_PATH)"
for name in Residual ResidualMode ResidualLink; do
  mod="Theseus/Framework/$name"
  lean -j1 -R . -o "$out/$mod.olean" "$mod.lean"
done
lean -j1 -DElab.async=false -R tests/framework/choice -o "$out/CommandCost.olean" \
  tests/framework/choice/CommandCost.lean
dir=tests/framework/residual
for name in ResidualPrograms ResidualOperations ResidualControls ResidualAudit \
    ResidualQueue ResidualQueueAudit ResidualCosts ResidualCostAudit; do
  lean -j1 -DElab.async=false -R "$dir" -o "$out/$name.olean" "$dir/$name.lean"
done
leanchecker -v Theseus.Framework.Residual Theseus.Framework.ResidualMode \
  ResidualPrograms ResidualOperations ResidualControls ResidualAudit \
  Theseus.Framework.ResidualLink ResidualQueue ResidualQueueAudit ResidualCosts ResidualCostAudit
```

## Original six-module observations

The focused check used the existing public import and matched the native
source labels for erase and queue. The six modules elaborated and
replayed. [ResidualAudit](ResidualAudit.lean) checked 16 axiom reports
and the proof dependencies. The emitted data and its evaluator do not
depend on either source program, the selector or the direct interpreter.
The direct and shared proofs do not depend on generated rows.

| Module | Imported declaration occurrences in this module | Object bytes |
| --- | ---: | ---: |
| Residual | 137 | 901760 |
| ResidualMode | 2 | 175184 |
| ResidualPrograms | 8 | 254744 |
| ResidualOperations | 12 | 96368 |
| ResidualControls | 28 | 299704 |
| ResidualAudit | — | 2776 |

The direct and sharing wrappers visited 33 expression occurrences for
erase and 37 for queue. Neither wrapper contained a subexpression eligible
for this normalizer. These counts exclude their referenced theorem
bodies. The single development invocation for the two table specializations
and equations took 0.62 s including imports. All six modules replayed in
6.08 s together. There was no isolated import measurement, source-level
execution comparison, paired trial or speedup result. The existing default
is unchanged.

## Empty queue call

[Linking](../../../Theseus/Framework/ResidualLink.lean) preserves the
selected rows when the library is a literal prefix and names remain
unique in the whole program. It gives no permission to change an index,
path or spelling. [The consumer](ResidualQueue.lean) checks the empty
`try_pop` invocation for every such linked program. It evaluates the
actual guard, chooses the refusal branch, unwinds both scopes and returns
zero through an arbitrary ordinary caller. Both operand orders are covered
through `gather`. The caller supplies a ready empty queue, a live integer
output and room for one more slot. It retains the same history, queue,
output generation and value, every prior block and one new dead block.

Two tables handle this call. Zero-based rows 4 and 5 of the full table
are exactly rows 0 and 1 of the small one. The same macro takes either
table equation and the two indices. The [audit](ResidualQueueAudit.lean)
checks each proof separately, instantiates both at clients A and B and
requires the same `Refusal` type as the published operation. The benchmark
proofs exclude `pop_empty` and each other. Returning true in both rows,
omitting the new block, leaving it live or changing the output value or
generation violates a checked condition. The comparison starts at
`invoke`, after evaluating caller arguments.

| Local proof | Visits | Eligible subterms | Reused | Depth |
|---|---:|---:|---:|---:|
| Direct execution | 1,443 | 2 | 0 | 50 |
| With sharing | 1,443 | 2 | 0 | 50 |
| Two rows | 1,010 | 6 | 0 | 53 |
| Eight rows | 1,010 | 6 | 0 | 53 |

These visits exclude definitions, shared lemmas and table construction.
Both tables use just two entries in this proof.

## Including table construction

[Six commands](ResidualCosts.lean) compare the selection procedures over
**every** site of each table, independent of the empty-call comparison.
Each proof must exhibit a procedure with the full `Correct` judgment,
including all successors, occurrences and caller entailments. At each
size the [auditor](ResidualCostAudit.lean) checks the common type and
inspects the actual proof to require `interpret` for the two direct arms
and `resumeAt` on literal rows for the compiled one. Replacing the compiled
two-site witness with the direct one still satisfies the type but fails
the rule check.

| Sites | Procedure | Elaboration | Of which table setup | Kernel | Total |
|---:|---|---:|---:|---:|---:|
| 2 | Direct | 844,797 | 0 | 120,449 | 965,246 |
| 2 | Direct with sharing | 842,785 | 0 | 120,455 | 963,240 |
| 2 | Compiled | 954,051 | 443,993 | 122,387 | 1,076,438 |
| 8 | Direct | 1,427,445 | 0 | 209,099 | 1,636,544 |
| 8 | Direct with sharing | 1,427,514 | 0 | 209,103 | 1,636,617 |
| 8 | Compiled | 1,596,578 | 748,250 | 214,298 | 1,810,876 |

The [command meter](../choice/CommandCost.lean) reports raw heartbeat
increments in one process with async elaboration disabled. Setup measures
construction of the table term within elaboration. The kernel checks the
equation supplied by `rfl`. The direct arms include the proof of selection.
Every command runs the term visitor. Only the sharing arm rewrites the term.
Neither direct proof had a repeated eligible subterm. Materializing the
literal data cost more at both sizes. There is no default change.

| Module | Declarations | Object bytes | Seconds including imports |
|---|---:|---:|---:|
| ResidualLink | 6 | 110,064 | 0.50 |
| ResidualQueue | 37 | 1,262,576 | 1.63 |
| ResidualQueueAudit | 22 | 378,888 | 4.93 |
| ResidualCosts | 9 | 156,968 | 1.38 |
| ResidualCostAudit | — | 56,328 | 4.16 |

The two import-only probes for ResidualQueue and ResidualCosts took
0.51 s and 0.52 s including startup and writing the probe object.
Named replay of the five additions together took 6.73 s. The prior
selector, normalizer, measurement helper and library objects were
available. These are single development observations with shared work,
insufficient to estimate end-to-end performance.
