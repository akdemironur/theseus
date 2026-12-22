# Open clients with separate provider installations

The [Queue worker](../Queue.lean) and [Unique worker](../Unique.lean)
generate both a method proof and a caller. Each worker imports its
representation. A dependency check on its caller alone leaves a question
open. Could the same theorem have been elaborated without the view,
implementation, or execution witness in the import environment?

## Reproduce the two installations

From the project root with the pinned dependencies installed, prepare the
ordinary project modules if needed. The test uses the native importer,
Bash, Lean, leanchecker and standard Unix tools.

```bash
lake build theseus Theseus.Framework.InvokeStore Theseus.Framework.InvokeCell \
  Theseus.Framework.Invoke Theseus.Framework.InvokeInstall \
  Theseus.Library.Queue.Mutation Theseus.Library.QueueArithmetic \
  Theseus.Library.Queue.Library Theseus.Library.Queue.A \
  Theseus.Applications.QueuePublic Theseus.Applications.QueueAPI \
  Theseus.Library.Unique.Library Theseus.Library.Unique.ProgramB \
  Theseus.Applications.OwnerModel Theseus.Applications.OwnerRegistration \
  Theseus.Applications.OwnerCreate Theseus.Applications.OwnerMove Theseus.Applications.OwnerEnd
out=$(mktemp -d)
bash tests/framework/invoke/isolated/check.sh "$out/results"
```

An optional second argument selects an installed Lean library directory
in place of `.lake/build/lib/lean`. Use objects from the matching checkout.
The [script](check.sh) checks the header and linked source translations
against the existing Lean definitions. It inventories the closure of the
two declared public roots for each example, copies only those Theseus
objects and removes the project library from the search path. Lean
elaborates the open caller, checks the actual import paths against that
inventory, and replays the caller before the provider step.

| Imported client | Public Theseus modules | Open proof | Provider link | Normal outcome |
|---|---:|---|---|---:|
| [queue_a.cpp](../../../../examples/library/queue_a.cpp) | 112 | [Queue](IsolatedQueue.lean) | [certified Queue](LinkQueue.lean) | 0 |
| [unique_b.cpp](../../../../examples/library/unique_b.cpp) | 146 | [UniqueInt](IsolatedUnique.lean) | [transfer and disposal](LinkUnique.lean) | 20 |

Each `cpp_client` proves `VerifiedMain` for every representation and
its public contract. The translated program and public proof rules are
visible. The client may use those rules. The importer and the installed
rule library retain their usual trust and dependency boundaries.

Installation copies the open object unchanged, compiles the view and
ordinary worker and runs the existing `cpp_install`. The ordinary worker
still produces its original caller. The [audit](ConsumerCheck.lean)
checks that both callers have definitionally equal types and that the
link uses the isolated one. It inspects imports and owners, traverses
the actual proof dependencies and checks the installed operation,
sibling proofs, linked client, adequacy and independent execution witness.
The [Queue](QueueInstallAudit.lean) and [Unique](UniqueInstallAudit.lean)
checks each compare eight statements, including header linkage, selected
lookup and `OutcomeOf` in both directions. Each installed replay checks
nine named modules. The five assumption lists per family contain only
`propext`, `Classical.choice` and `Quot.sound`.

A [second installation check](narrow.md) retains those open callers and
generated bodies. It selects only the required sibling operations before
elaborating each link. This also removes specific older proofs that were
visible but unused in the original installation. To reuse the results
above, set `prepared="$out/results"` before following that guide.

## Controls and additional source

For each client the script requires three failures at specific stages.

1. Increase the claimed result by one. The open proof leaves an unsolved goal.
2. Make the view available and import it without using it. The proof and
   link compile. The import check rejects the extra module.
3. Omit the isolated caller import from the link. Both endpoints still
   typecheck. Expose the isolated caller to the audit so both names are
   present. The proof traversal rejects the dependency on the original caller.

Inspect `open` and `provider` under each result directory, the two replay
logs, and `wrong/failure`, `leak/failure` and `fallback/failure`.
The focused test passed both installations and all six controls.
It does not change the five one-command jobs or their recorded costs.

The [source meter](../../../../verification/deterministic/scalar-cost/discovery.py)
counts 80 Lean tokens for each open file, 79 and 98 for the two link files
and 899, 345 and 573 for the common and individual checks. This adds 2,154
tokens over seven files. The two calls each to `cpp_client` and `cpp_install`
reuse the existing implementation. The domain laws, provider proofs, original
worker, public rules and execution witness remain required. These incremental
figures exclude that existing code, generated terms and the shell driver.

## Isolating the two-library caller

[The AB test](pair.sh) checks whether the selected consumer and its real
installation still elaborate after removing the old client. Use the flat
SDK and pair translations from [the active comparison](../active/README.md),
plus installed Theseus objects from the same checkout. Only the SDK and
translation directories are input arguments. The script also accepts a
fourth argument for the installed library.

```bash
out=$(mktemp -d)
bash tests/framework/invoke/isolated/pair.sh "$out/ab" "$sdk" "$pair"
```

The script partitions pinned declarations in its output directory. Open
bindings contain the public stability predicate, source selectors and AB
selection. The shape and public predicates are unchanged. Both single-client
conclusions, the literal composite client, its concrete body matches and
the other header order are absent. The public counter traversal and owner
rules remain available. Theseus checks the linked C++ translation and the
header before Lean elaborates either file.

| Stage | What Lean sees and checks |
|---|---|
| Open | 211 project modules. The only edit to [the worker](../ScopeCombined.lean) is the first import. The command produces the caller, entry selection, lookup, header link and separate execution witness. |
| Install | 281 project modules. The dual-order method providers also need the BA selectors. Every open module is byte-identical at installation. The [installer](../InstallScopeCombined.lean) supplies nine arguments and exports completion, safety and the exact outcome. |
| Audit | [Visibility](ScopeVisibility.lean) rejects old declarations in the installed environment, checks proof dependencies, restricts axioms and matches result 7, 19 slots and destruction of receiver 11 before source 6. Only the subsequent [statement comparison](../AuditScopeCombined.lean) imports the original literal definitions. |

The inventory includes the project and example modules. Lean and external
packages are counted separately from those sets. Inspect `open-names`,
`linked-names`, `actual`, `installed`, `src` and `log` under the output
directory. Kernel replay checks the named open, installed, visibility and
comparison objects. Five controls reject an open import of the old client,
an open provider import, an omitted constructor provider, a requested normal
outcome of 8 and an unused import that makes the literal body visible.

The two invocation files retain 45 and 80 Lean tokens. The source meter
counts 477 and 468 in the projected bindings and contract, 2,738 and 1,263
in the two reduced libraries and 549 in the new visibility audit. The last
file and the shell driver are new. These counts exclude the unchanged
dependency tree and generated terms. The source partition is specific to
this package and contributes no new proof rule. This additional development
test leaves the [priced worker](../../../../verification/deterministic/applications/costs/scope.md)
and its original availability evidence intact. It gives no independent
classification of the shape decoder or the common tactics.

[Public law search](../search/README.md) reuses the projected AB worker
with `Compose` absent and checks the same engine against two B clients.
