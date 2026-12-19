# Search with pointer and object iterators

`Theseus.Applications.Seek.generic` takes the original `Matches p d s` and
`Layout d` assumptions and proves `Library.Search.Spec p d`. This is open in
the program, dictionary, capacity, memory, stack, continuation, permission
window and element list. It keeps the old preconditions, including an ordinary
continuation and space for the worst case. The end is exclusive. The result is
the first **absolute** matching index, or the end on a miss. The contract gives
back the same slice and accounts for the exact slots used by this invocation.

## Proving the body

`Framework.While.account` takes an invariant over abstract state and memory,
a natural rank, a remaining cost and a projected result. The guard can change
memory on either outcome. A continuing step must restore the invariant, decrease
the rank, preserve the result and balance the cost. A false guard discharges
the final cost and exit property, even with positive rank. This is a proof of
finite progress to the continuation under the rule premises. It uses
`OrdinaryEval`, `CheckedExec` and `To` over the actual instructions.

`Seek.Operations.traverse` instantiates the rule with the current position,
the unvisited suffix and the live iterator state. An empty suffix short-circuits
before dereference. A first match exits immediately. A mismatch advances by one.
The proof covers both permitted operand orders at the comparison. Pointer
iteration needs two private slots. Object iteration starts with four and pays
for the two comparisons, a read when still in range and an increment only when
advancing. Exiting on the first match uses seven slots, exiting on an empty
range uses six. Expired slots still count.

The two independent operation dictionaries share `Suffix`, `Window`,
`Layout`, local aggregate and cleanup rules and the cursor representation.
The object dictionary calls the checked methods `dereference`, `increment`,
`equal` and `unequal` from [Seek.Operators](../Theseus/Applications/Seek/Operators.lean).
These generalized proofs adapt the original operator arguments and charge them
to this application. The object dictionary must establish
live iterator objects, field access, comparison and receiver permissions.
The pointer dictionary uses ordinary pointer evaluation. Neither imports the
previous traversal, algorithm implementation or client proofs.

[Seek.SelectedAt](../Theseus/Applications/Seek/SelectedAt.lean) extracts
parameters, local identities and locations from the imported definitions.
It uses the old syntax template, including its positions, as a shape and a
set of keys. [cpp_sites%](../Theseus/Framework/LabelMode.lean) suggests a
table of changed labels. Repeated keys must agree, and omitted keys map to
themselves. The [relabeling traversal](../Theseus/Framework/Relabel.lean)
instantiates the schema. `cpp_match_definition` must then prove exact equality
to each full imported definition, retaining types, evaluation choices, flags,
declaration identities and every site. A changed operator reports its first
expression site and the unsolved definition equality. No machine judgment
is transferred across programs.

[Seek.implementationAt](../Theseus/Applications/Seek/ImplementationAt.lean)
applies `genericAt` to the resulting dictionary under `Header.Linked`.
It covers both algorithms at the four signed and unsigned specializations
of capacity two and four. The open proof has no such restriction. Unrelated
declarations, edits to local names and formatting can move the source.
A change of expression tree or operator generally needs new reasoning.
The frozen `implementation` instead uses the
[exact original dictionary](../Theseus/Applications/Seek/Selected.lean)
derived from the same lookup proof at the original locations. Its `generic`
proof specializes `genericAt` at identity labels.

After building the providers and `Theseus.Applications.SeekClient.Interface`,
run `python3 -B tests/framework_search_sites.py`. The test checks stale then
fresh native imports, re-elaborates the same provider files with a changed
transitive include and caller, and checks an independent caller proof,
link, safety and outcome witness. It excludes the earlier implementation
and operators, and tests a wrong specialization and a same-type operator edit.

## Clients

Import your generated program and `Theseus.Applications.SeekClient.Interface`.
Supply the public operation contract as a local premise. For example, with
`Theseus.Library.Search.Pointer` imported too,

```lean
open Theseus Library.Search Logic
example (law : Spec pointer Selection.int4.template) :
    VerifiedMain pointer (· = 1) (fun _ => False) := by cpp_client
```

The interface accepts a local integral literal array and a braced three-field
range followed by a converted two-argument search call. An optional probe can
return an integer literal on a nonzero result. In the zero case, the second
call reuses the borrowed objects after the first invocation returns them.
Both calls use the same locals and selection. Each may choose either iterator.
The rule checks the exact entry, bounds, type, callee, representable values
and distinct locals. A conflicting dictionary, missing capacity or incorrect
result leaves an obligation. A pure answer goal can be resumed with an ordinary
Lean lemma, as in `tests/framework/SearchClient.lean`.

To support another operation on this source shape, provide an
`Aggregate.Interface` instance for its contract family. Define how to interpret
the imported literals and call sites, the dictionary index, admissibility,
answer and entry relation. Prove `verify` with the contract as an assumption.
Extraction cannot justify a caller on its own. Both the precondition and the
entry proof must apply to the actual program.

`SeekClient.Public` verifies the original pointer and cursor callers and
`tests/framework/search_guarded.cpp` without any implementation proof.
`SeekLink` supplies the checked header links and implementation. The guarded
example first uses an object iterator and finds index zero, then calls the
pointer algorithm. The other branch is exercised by generated programs.
`VerifiedMain.normal` gives safety and the stipulated result for every finite
prefix. `SeekWitness` and `SeekResults` establish separate execution witnesses
and exact singleton sets **1**, **2**, **0** respectively. No client termination
claim follows just from finite-prefix safety and these witnesses.

The exact type comparisons are in `SearchBody.lean` and `SearchInterface.lean`
under `tests/framework`. The import and declaration audits check the old and new
proofs separately. The [opt-in campaign](../fuzz/SearchClients.md) checks both
client forms against generated native and translated programs.
