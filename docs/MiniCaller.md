# Proving the MiniVector rollback caller

[vector.cpp](../examples/library/vector.cpp) returns 42. The proof
establishes why both exceptions reach their handlers, why the original
reference still compares equal in each handler, and why the call at
line 31 can append a reference into the vector even though growth
invalidates it. The final return requires cleanup of the local sources,
vector, plan and pointer slot.

## What each call establishes

The table uses the counter visible to the caller immediately after
each operation. This counter belongs to the shared plan. A rollback
can leave it higher than before the call.

| Line | Operation | Contents | Capacity | Destructions | Proof |
| --- | --- | --- | --- | --- | --- |
| 3–8 | Construct and append twice | 10, 11 | 2 | 1 | [start](../Theseus/Library/Mini/ClientStart.lean) and [fill](../Theseus/Library/Mini/ClientPair.lean) |
| 10 | Save the address of element zero | 10, 11 | 2 | 1 | [Saved.captureFirst](../Theseus/Library/Mini/ClientSave.lean) |
| 13–18 | One copy succeeds, the next throws 72 | 10, 11 | 2 | 2 | [copyAttemptRule](../Theseus/Library/Mini/ClientAttempt.lean) |
| 23–28 | The table and one placeholder are allocated, the next charge throws 71 | 10, 11 | 2 | 3 | [moveAttemptRule](../Theseus/Library/Mini/ClientAttempt.lean) |
| 31 | Append element zero through a reference | 10, 11, 10 | 4 | 5 | [aliasPush](../Theseus/Library/Mini/ClientReuse.lean) |
| 32 | Grow by moving | 10, 11, 10 | 6 | 8 | [successfulMove](../Theseus/Library/Mini/ClientReuse.lean) |
| 33–34 | Reserve below capacity, read the three values | 10, 11, 10 | 6 | 8 | [reserves and answerRule](../Theseus/Library/Mini/ClientNoGrowth.lean) |

The two temporary vectors release only the objects they constructed.
The [budget lemmas](../Theseus/Library/Mini/ClientBudget.lean) derive
the completed prefix lengths from the method postconditions. The
first allocation charge in `reserve_move` pays for the table, which
does not contribute a `Tracked` destruction. The
[handler rule](../Theseus/Library/Mini/ClientCatch.lean) separately
retires the exception object and the catch parameter. The
[handler tests](../Theseus/Library/Mini/ClientTests.lean) check the
codes, the counts and the identity of the original first element.

The [method rules](../Theseus/Library/Mini/ClientFrame.lean) keep the
vector and plan permissions together and the two local sources
separate. The saved pointer owns only its local slot. After successful
growth, [Grow.Completed.invalidates](../Theseus/Library/Mini/GrowModel.lean)
rules out any new borrow of that same element. The caller never reads
the old pointer again. [Frame.releaseSaved](../Theseus/Library/Mini/ClientExit.lean)
disposes of the slot. [close](../Theseus/Library/Mini/ClientRetire.lean)
then discharges the remaining destructor obligations in scope order.

## Instantiate the open proof

[ClientSyntax](../Theseus/Library/Mini/ClientSyntax.lean) describes
the imported statement shape. `Entry` equates the actual initial
machine state to that shape. [ClientSource](../Theseus/Library/Mini/ClientSource.lean)
checks the equality for the [imported program](../Theseus/Library/Mini/Program.lean)
by reflexivity, including declaration identities and source positions.
The implementation can be linked to any program satisfying the
[header relation](../Theseus/Library/Mini/Implementation.lean).

The following Lean examples use the full signatures of
[Caller.verify](../Theseus/Library/Mini/Client.lean) and
`Mini.implementation`. The generic example takes no information about
the concrete vector layout. The next example links the two proofs on
the hand-written source. The last example shows why changing the copy
budget to two breaks this proof. Both elements could then be copied,
so the premise guaranteeing a caught exception is false.

```lean
import Theseus.Library.Mini.Results
import Theseus.Logic.Normal

open Theseus Theseus.Library.Mini

example {p : Program} {c : Caller.Views} {g : Caller.File} {a : Caller.Input}
    (entry : Caller.Entry p g a) (ok : Caller.Valid g a) (spec : Caller.Spec p c) :
    Logic.VerifiedMain p (· = a.answer) (fun _ => False) :=
  Caller.verify entry ok spec

example {p : Program} (link : Header.Linked library p) : Caller.Spec p views :=
  implementation link

example : Logic.NormalResult program 42 :=
  (Caller.verify clientEntry clientValid (implementation linked)).normal

example : ¬ Caller.Valid file {input with copies := 2} := by
  intro bad
  exact Nat.lt_irrefl 2 bad.prefixSize.1
```

For a new caller of this shape, supply its own `File` and `Input`.
The payloads and all intermediate arithmetic results must fit signed
`int`. Each failed operation must complete zero or one element.
The failed reserve request must exceed two and the successful move
request must exceed four. Both must stay within the vector limit.
Every subsequent reserve must fit the final capacity. The resource
bound is `512 + 2 * noOps.length ≤ 2^31` abstract machine blocks.
The caller can also borrow the second element for the append. The result is
`x + 2*y + last`, where `last` is the aliased value.

[Caller.complete](../Theseus/Library/Mini/ClientRules.lean) supplies an
empty inventory to the final continuation. `VerifiedMain.normal`
establishes progress and the permitted outcome on every reachable
finite prefix. [Mini.witness](../Theseus/Library/Mini/Witness.lean)
independently proves reachability on the fixed path.
[Mini.exactResult](../Theseus/Library/Mini/Results.lean) combines these
facts into `OutcomeOf program o ↔ o = .normal 42`. No general termination
claim is needed. The [storage and exception model](MiniVector.md)
explains the successful host allocation and nonthrowing move assumptions.

## Reproduction

From a checkout with the [project dependencies](../README.md), run

```sh
lake build theseus Theseus.Library.Mini.Results Theseus.Logic.Normal
python3 tests/mini_import.py
.lake/build/bin/theseus --all --coalesce --nodes 500000 --fuel 10000 --link examples/library/mini_vector.hpp examples/library/vector.cpp
```

The import check reads both the header and the including source. The
coalesced search must print `complete` and `ok 42`.
The [opt-in proof generator](../fuzz/proof_mini.py) creates a separate
open proof module for each client. It varies both payloads, the alias,
failure credits, reserve sizes and number of redundant calls. The
[campaign](../fuzz/README.md) checks native observations, complete
bounded search, the symbolic proof, dependency audits and an independent
reachability witness. Its allocation oracle compares captured CLI events
with a schedule indexed by acquisition order. Lean checks the captured
sample against the schedule. The connection between that sample and the
MiniVector execution is an empirical check. A [smaller array example](../tests/InventoryWitness.lean)
also proves the projection from machine steps in the kernel.

```sh
lake build Theseus.Logic Theseus.Library.Dynamic.InventoryWitness
EPHYRA_REPLAY=883252:0 EPHYRA_TESTS=0 python3 fuzz/proof_campaign.py mini
```
