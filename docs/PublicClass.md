# Stateful classes with automatic callers

Import `Theseus.Framework.Automatic.PublicClass` in a public contract
module. [ClassModels.lean](../Theseus/Applications/Mixed/ClassModels.lean)
gives two complete definitions. This file contains no implementation,
caller syntax, instruction sequence, source coordinates or tactic proof.
The [two callers](../Theseus/Applications/Mixed/ClassClients.lean)
use the same source-directed rules. Each states an exact result and
requires all local storage to be reclaimed.

## Public data

Choose a Lean type for the model of one live object. A `Class.Shape`
gives the class name and checked constructor and destructor keys, the
initial model at a fresh root, the constructor charge, the additional
private slots owned by the object and the charge for destruction. Charges
count fresh slots, including retired ones. The root itself belongs to
the footprint automatically. An unrelated live object must be disjoint
from the entire footprint. Public slot functions should be computable
on the abstract state. A caller need not know the Iris assertion or the
concrete representation.

A `Class.Unary` describes a method taking an integer literal. It has a
Boolean admission condition, a result, a next state and a charge. The
update sees the next available slot so it can preserve allocation
identities. A `Class.Observer` describes a const nullary call. It returns
a value and preserves the model. Its precondition and charge can depend
on that model. The provider must justify every declared transition and
charge. Passing the precondition for one call says nothing about another
state.

* [IntList](../examples/library/list_value.cpp) adds a node carrying a
  value and its identity, checks for the empty list and reads an independent
  scalar declared after the list. Its footprint grows by three slots. The
  insertion charge of eight includes temporary storage. Cleanup needs two
  fresh slots plus the number of nodes.
* [UniqueInt](../examples/library/unique_value.cpp) constructs an empty
  owner and tests the result of `get()` against null. Its model records a
  member slot and an optional separately owned integer. The independent
  integer was declared before the owner. It remains live through the
  destructor and retires in the final scope expiration.

Use declaration keys as emitted by the importer. A spelling alone never
establishes the method law. The key must match the translated call. The
provider proves the law against a linked program, including the actual
constructor, method and destructor implementations.

## Open proof

Import the contract and the native client translation. For example, in
the namespace used by ClassModels, the list proof has this form.

```lean
open Framework.Automatic Library

theorem fromList {V : Class.Realization Chains.shape}
    (storage : WithInt IntList.withValue (Class.table V))
    (start : Class.DefaultCtor IntList.withValue V)
    (change : Class.IntCall IntList.withValue V Chains.insert)
    (test : Class.Query IntList.withValue V Chains.vacant) :
    Complete IntList.withValue 41 := by
  cpp_client
```

`Class.Realization` packages the hidden resource and validity predicates
and laws for their footprint. `WithInt` supplies the destructor proof and
registers the mixed inventory. It also enables declaration and reading
of ordinary signed integer locals. `Class.DefaultCtor.start`,
`Class.IntCall.invoke` and `Class.Query.inspect` are registered operation
laws. The engine checks the incoming declaration or expression against
each law, locates the receiver by lexical lookup and keeps the untouched
objects through the call. Each call uses the actual state at that point.
A failed Boolean precondition remains a Lean equality at the call.
[PublicClass.lean](../tests/framework/PublicClass.lean) checks that an
excluded push and a wrong observation fail at their own source positions.

## Provider and link

Define a `Class.Realization` for the mathematical model. Prove active
storage at the root, presence of every advertised slot and validity
under changes outside those slots. Supply the four proofs in the open
signature. Construct `WithInt` from the table's destructor theorem.
The other laws are universal over caller locations and continuations.
`Table.Introduction` requires publication into the actual scope with its
fresh storage and charge. `Table.Operation` requires a framed update
and exact result. The statements live in
[PublicClass](../Theseus/Framework/Automatic/PublicClass.lean) and
[Composition](../Theseus/Framework/Automatic/Composition.lean).

For an existing table, [Restriction](../Theseus/Framework/Automatic/Restriction.lean)
offers a shorter route. Define the binding map, prove `Class.Embeds`
by checking its name, root, owned slots, destructor and charge, then
use `view` and `inclusion`. The `introduce`, `invoke` and `drop` lemmas
transport the implementation's local rules to the public model.
[ClassProviders](../Theseus/Applications/Mixed/ClassProviders.lean) does this
for both examples. [ClassLink](../Theseus/Applications/Mixed/ClassLink.lean)
proves the header links independently and derives
safety from the open proofs. The test imports the existing
[witnesses](../Theseus/Applications/Mixed/Witness.lean) separately.
These are two additional development proofs using existing implementations
and source files. They do not add independent applications to the comparison.

## Reproduce

Run from the project root with a built native importer and the pinned
toolchain.

```sh
lake build Theseus.Applications.Mixed.ClassLink Theseus.Applications.Mixed.Witness
lake env lean tests/framework/PublicClass.lean
python3 -B scripts/evaluation_classes.py "$(mktemp -d)"
```

The last command is an opt-in regression for the
[evaluator](FrameworkEvaluation.md). It imports the same two sources,
checks freshness and passes each definitions-only contract and open
caller through the evaluator's input checks, dependency and type audits,
kernel replay and evidence checks. The script changes only import paths
and the program name in each open declaration. It tests the contract and
client boundary. The existing implementations are development dependencies
outside the evaluator's import policy. The command submits no body, link,
witness or scored round. In a full external case, include all required
groups. Put the representation and proofs in the body arm with their
actual assistance level. Charge each helper and preserve the original
attempt if it leaves goals.

The automatic forms here are default construction, a non-const method
receiving one signed integer literal, and a const nullary observation.
They support an integer, Boolean, pointer or other already modeled value
as a result where the enclosing expression rules apply. The operation
must complete normally with an empty event word. Each `WithInt` inventory
combines a possibly nested table with integer slots. Constructors with arguments,
multi-receiver effects, reference writes and
exceptional operation results need additional laws or a different public
contract. A caller consuming such extra proofs must account for that
assistance.

## Two stateful tables

Import `Theseus.Framework.Automatic.Together` in addition to the class
contracts. Put one `Together p T U` proof in the caller context for two
tables. A provider supplies the two destructor laws. Constructors and
methods still require their own public proofs. The combined ledger checks
lookup, disjointness, the actual exit order and the sum of destructor
charges. With ordinary integer locals use one `WithInt p (T.sum U)`
premise instead, supplied by `Together.withInt` at the link. It keeps
the oldest scalar group through the explicit destructors and retires
that group at final scope expiration.

`cpp_client` tries the whole table and injections through up to three
nested sums in either direction. The binding type proposes paths, then
Lean checks that each injection is an inclusion of the actual tables.
The method must also resolve the source receiver in the current scope.
Two matching paths raise an ambiguity. For deeper nesting supply an
explicit inclusion with `Table.Inclusion.trans`.

[These rule tests](../tests/framework/Together.lean) use clauses of the
existing IntList and UniqueInt translations. They reverse declaration
order, leave through an early return, change one object while preserving
the other and read a deferred integer. The mixed tests assume an entry
and contracts. They do not establish a linked C++ unit combining both
classes. Run `lake build Theseus.Framework.Automatic.Together Theseus.Applications.Mixed.ClassModels Theseus.Library.IntList.WithValue Theseus.Library.Unique.WithValue`
then `lake env lean tests/framework/Together.lean`.

Run `python3 -B tests/framework_together.py` to repeat the open checks
with a separate provider and kernel replay. Its additional theorem uses
the intact native list caller. The linked proof supplies two destructor
views through `Together.withInt`. The second table stays empty in this
program. The link consumes the public operation proofs, and the exact
result 41 also needs the independent list witness.
