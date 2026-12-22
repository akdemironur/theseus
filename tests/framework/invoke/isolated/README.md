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
