# Development clients and their proofs

This supplement to [Capabilities](Capabilities.md#modular-clients) fixes a
development set at `c6686b345110f639053e81d09284dc48457b8828`. The unit
is one C++ caller and target. A second provider, a type adapter, a second
proof of the same caller or a repeated build earns no extra row.

**Nine straight-line or branching callers cover four interfaces.** Eight
are checked-in open Lean modules. The ninth, refill, requires a separate
fixture run. Without it this matrix has only one straight-line ring caller.
The two-object FIFO, weighted traversal, symbolic family, mixed payment
and restoration checks below have separate roles. Keep this inventory
apart from the [matched launch comparison](FrameworkCosts.md) and any
[post-freeze evaluation](FrameworkProtocol.md). These examples were
available during development. They give no first-attempt success rate.

## What constitutes an automatic caller

Each row below takes its translated source, a target, a public contract
with abstract views and any required entry equality or recovery law. Its
entire proof is `by cpp_client`. No caller supplies a method schedule,
intermediate value, local proof step or branch script. Check the
invocation, the actual imported modules, registered laws, reachable proof
terms and the separate link. The family-specific rules are handwritten
and charged. They include model transitions and proofs about ownership,
layout and cleanup. Automation at the call site earns no body credit.

Names below are relative to `Theseus.Applications`, except for the
temporary `Campaign` modules. Each linked result proves
`VerifiedMain p (· = answer) (fun _ => False)`. By
[`Logic.adequacy`](../Theseus/Logic/WP.lean), every live state reachable
from `initial p` by `Step p .all` has a successor. All reachable final
states satisfy the result, excluding faults and termination at an
exception boundary. [`VerifiedMain.normal`](../Theseus/Logic/Normal.lean)
packages this for a single answer. Each exact theorem proves the two
directions of `OutcomeOf p o ↔ o = .normal answer`. The reverse direction
uses a separate execution witness. Witness fuel limits only that search.
These results leave general termination open.

| C++ source | Independent behavior | Open proof | Linked proof → exact result |
|---|---|---|---|
| [queue_a.cpp](../examples/library/queue_a.cpp) | Test empty pop, fill, reject a full push, wrap, drain and check the preserved output on another failed pop. Return size. | [`Bounded.callerA`](../Theseus/Applications/QueueCallerA.lean) | `automaticA` → `answerA` **0** |
| [queue_b.cpp](../examples/library/queue_b.cpp) | Construct before declaring the output. Alternate removal and insertion and return the output with an item still queued. | [`Bounded.callerB`](../Theseus/Applications/QueueCallerB.lean) | `automaticB` → `answerB` **20** |
| [unique_a.cpp](../examples/library/unique_a.cpp) | Move-construct, check the old handle and dereference the new one. | [`Owning.first`](../Theseus/Applications/OwnerClientA.lean) | `verifiedA` → `exactA` **42** |
| [unique_b.cpp](../examples/library/unique_b.cpp) | Replace a live target, self-move, release and readopt, reset twice and throw the pointee to an integer handler. | [`Owning.second`](../Theseus/Applications/OwnerClientB.lean) | `verifiedB` → `exactB` **20** |
| [unique_interleaved.cpp](../examples/library/unique_interleaved.cpp) | Keep five handles in scope, transfer two independent values, test three empty handles and return normally. | [`Owning.alternate`](../Theseus/Applications/OwnerClientC.lean) | `verifiedC` → `exactC` **47** |
| [list.cpp](../examples/library/list.cpp) | First pop an empty list. Push into two lists, reverse one, then return through a successful pop guard. | [`Lists.first`](../Theseus/Applications/ChainCallerOpen.lean) | `verified` → `exactFirst` **42** |
| [list_interleaved.cpp](../examples/library/list_interleaved.cpp) | Declare the output between two lists, test, clear and refill the second list, then return from the first while both own nodes. | [`Lists.second`](../Theseus/Applications/ChainCallerSample.lean) | `verifiedOther` → `exactOther` **17** |
| [window.cpp](../examples/library/window.cpp) | Overwrite a full span, inspect both ends by reference, save the first removal and drain through short-circuit guards. | [`Circular.callerWindow`](../Theseus/Applications/CircularWindow.lean) | `automaticWindow` → `windowExact` **20** |
| [refill.cpp](../tests/framework/refill.cpp) | Remove before refilling, overwrite and return the borrowed back element directly. | [`Campaign.caller` in Use](../fuzz/circular_clients.py) | `Campaign.linked` → `Campaign.exactResult` **14** |

The [import manifest](../scripts/library_imports.py) regenerates the
checked-in translations and checks their bytes. In table order the files
are [Queue A](../Theseus/Library/Queue/A.lean) and
[B](../Theseus/Library/Queue/B.lean),
[Unique A](../Theseus/Library/Unique/ProgramA.lean),
[B](../Theseus/Library/Unique/ProgramB.lean) and
[interleaved](../Theseus/Library/Unique/Interleaved.lean),
[IntList](../Theseus/Library/IntList/Program.lean) and
[interleaved](../Theseus/Library/IntList/Interleaved.lean), and
[Ring Window](../Theseus/Library/Ring/Window.lean). Each fixture creates
its own `Program.lean` from the fixed source copied to `case.cpp`.

## Where the implementations enter

* **Queue.** [`Bounded.expose`](../Theseus/Applications/QueuePublic.lean)
  converts [`Queue.Spec`](../Theseus/Library/Queue/Contract.lean) to the
  borrowed protocol. The open roots quantify over `p` and `V`, assuming
  `initial p = initial clientA` or the corresponding equality for B.
  [`QueueCallerLink`](../Theseus/Applications/QueueCallerLink.lean)
  applies the same [`Bounded.implementation`](../Theseus/Applications/QueueAPI.lean)
  to [`linkA` and `linkB`](../Theseus/Library/Queue/Links.lean).
  [`QueueCallerResults`](../Theseus/Applications/QueueCallerResults.lean)
  uses [`witnessA` and `witnessB`](../Theseus/Library/Queue/Witness.lean).
  The [interleaved fixture](../tests/framework/interleaved.cpp) adds two
  independent queues and one shared output. Failed pops preserve 93 and
  later 42. Its [fixture driver](../fuzz/borrowed_clients.py) proves 71.
* **UniqueInt.** [`OwnerRegistration`](../Theseus/Applications/OwnerRegistration.lean)
  selects a ledger and proved operation laws using `Unique.Spec p V`.
  Each caller fixes the translated program and abstracts `V`.
  [`OwnerClientLink`](../Theseus/Applications/OwnerClientLink.lean)
  supplies [`Owner.implementation`](../Theseus/Applications/Owner.lean)
  at `linkA`, `linkB` and `Owning.linked`. Its `completeA/B/C` proofs
  yield safety by [`Complete.verified`](../Theseus/Framework/Automatic/Ledger.lean).
  [`OwnerExact`](../Theseus/Applications/OwnerExact.lean) uses
  [`Unique.witnessA/B`](../Theseus/Library/Unique/Witness.lean) and
  [`Owning.reachable`](../Theseus/Applications/OwnerWitness.lean).
  The separate `historyA/B` witnesses include releases and an empty
  allocation boundary along one path each.
* **IntList.** [`ChainCallerRegister`](../Theseus/Applications/ChainCallerRegister.lean)
  tracks scalar and list ownership separately under `IntList.Spec p V`.
  [`ChainCallerNative`](../Theseus/Applications/ChainCallerNative.lean)
  applies [`Nodes.implementation`](../Theseus/Applications/ChainAPI.lean)
  at `IntList.linked` and `Lists.link`. The `full` and `other` proofs
  give `safe` and `safeOther` through the verified roots.
  [`ChainCallerExact`](../Theseus/Applications/ChainCallerExact.lean)
  uses [`IntList.witness`](../Theseus/Library/IntList/Witness.lean)
  and [`Lists.reachable`](../Theseus/Applications/ChainCallerWitness.lean).
  `IntList.history` witnesses the popped node followed by destruction
  of the second list before the first.
* **ring-span-lite.** The [v0.7.0 specialization](Ring.md) uses
  [`Ring.API`](../Theseus/Library/Ring/API.lean) and `Recover V A`.
  [`CircularMode`](../Theseus/Applications/CircularMode.lean) installs an
  application tactic on the common command. It chooses among proved
  operation, expression and loop forms. Charge this extension and its
  supporting rules, including the layout in `CircularFocus`.
  [`CircularLink`](../Theseus/Applications/CircularLink.lean) supplies
  [`windowAPI` or `weightedAPI`](../Theseus/Library/Ring/LinkedAPI.lean)
  and `recover`. [`CircularResults`](../Theseus/Applications/CircularResults.lean)
  uses [`witnessWindow` and `witnessWeighted`](../Theseus/Library/Ring/Witness.lean).
  Each reference loan returns before another operation.

Both fixture drivers produce `000/Program.lean`, `Use.lean`, `Linked.lean`,
`Witness.lean` and `Audit.lean` under a printed directory. `Use` sees only
the translation and public support. `Linked` proves `Campaign.header`,
applies `Bounded.implementation header` or `Ring.api header` with `recover`,
and proves `linked` and `safe`. `Audit` verifies dependencies and seven
axiom reports, combines `linked.only` with `Campaign.witness` for
`exactResult`, and uses that witness to refute 72 or 13 in `wrong`.
The refill fixture therefore rejects a policy that leaves 13 at the
back on a full push.

## Additional dimensions and limits

**Same open caller, different implementations.** [`Settlement.pay`](../Theseus/Applications/Remit.lean)
quantifies over `p`, the owner view, the
[payment.cpp](../examples/library/payment.cpp) entry, `Unique.Spec` and
[an observation](../Theseus/Framework/Automatic/Observation.lean) of 5.
The owner transfer and both orders of `*payment.get() + bonus()` lead
to unwinding and return of 36. [`RemitLink`](../Theseus/Applications/RemitLink.lean)
supplies both owner links and [`Credit.single` or `Credit.summed`](../Theseus/Applications/Credit.lean).
These check different definitions of the same operation,
[`5`](../examples/library/base/bonus.hpp) and
[`2 + 3`](../examples/library/combined/bonus.hpp).
`verified` and `verifiedAlt` combine with [independent witnesses](../Theseus/Applications/RemitWitness.lean)
in [`exactFirst` and `exactSecond`](../Theseus/Applications/RemitExact.lean).
The second interface promises a silent nullary call preserving memory.
This demonstrates two interfaces with one stateful resource family.
The proof of `pay` is `cpp_client` alone, but its module also defines
the selected `award`. The dedicated-module invocation check therefore
rejects that file. Count the two checked links separately from strict roots.

**Restored state.** [The original Guard](../tests/fixtures/logic/restore.cpp)
has [`Restoration.caller`](../Theseus/Applications/RestoreOpen.lean)
and [`launch`](../Theseus/Applications/RestoreNative.lean) using `activated`.
[The changed handler](../examples/library/recovered.cpp) compares the
restored 31 against the caught 32. The two increments take the counter
from 5 to 7. The catch returns 38, and the normal return is 193.
The proof covers all six argument orders. The [initializer adapter](../Theseus/Applications/RestoreDispatch.lean)
fixes the caller layout. [`Header.provide`](../Theseus/Applications/RecoverProvider.lean)
checks the translated unit. In [`RestoreResults`](../Theseus/Applications/RestoreResults.lean),
`linked` instantiates [`sample`](../Theseus/Applications/RecoverTrace.lean)
with the two result inclusions. `observed` instead uses
[`checked`](../Theseus/Applications/RecoverOpen.lean) to require one
destructor event along with an allowed answer. `launchOnce` proves the
event claim for the original. [`launchExact` and `sampleExact`](../Theseus/Applications/RestoreExact.lean)
use [the original witnesses](../Theseus/Logic/Witnesses.lean) and
[`onThrow` and `onReturn`](../Theseus/Applications/RecoverWitness.lean)
to establish both pairs, **79 or 83** and **38 or 193**.

**Borrowed traversal.** [weighted.cpp](../examples/library/weighted.cpp)
inserts the lvalue counter from 1 to 6 and visits the suffix `[3,4,5,6]`.
[`callerWeighted`](../Theseus/Applications/CircularWeighted.lean) assumes
`isMethod p unequalName = true`, discharged by reduction at the link.
The [proved recurrence](../Theseus/Applications/CircularFold.lean) updates
`(w,z)` to `(w+1,z+w*x)`. [`Loops.visit`](../Theseus/Applications/CircularLoops.lean)
uses the remaining suffix, checks both product orders and retires end
temporaries. `automaticWeighted` and `weightedExact` give **50**.
The invocation is automatic for this algorithm with the supplied rules.
A new recurrence needs its own proof.

**Arbitrary runtime input.** The translated `attempt` function is
itself a caller. [`openActivated`](../Theseus/Applications/RestoreActivated.lean)
takes constructor, destructor and increment contracts.
[`activated`](../Theseus/Applications/RestoreActivatedLink.lean) supplies
their implementations. [`Guard.AttemptSpec`](../Theseus/Logic/GuardSpec.lean)
quantifies over every fitting triple `n, a, b` with `n < 2147483647` and
every argument order and continuation satisfying the gathering and
cleanup premises at the supported layout. It restores the referenced
`n` and returns `n+1` when `a ≥ b`, otherwise throwing `n+1`. This is an
assisted body proof with a supplied spatial law and explicit contract
instances for both exits. It receives no automatic caller credit.

**Symbolic input and historical adapters.** [`Lists.complete` and `verify`](../Theseus/Applications/ChainCallerGeneric.lean)
quantify over a program, file, view and all fitting initial and payload
integers under `Entry`, distinct identifiers and `Spec`. The result is
`u.z` after two reversals and `u.x` after one, including optional reuse.
This is a family of programs with [a supplied syntax schema](../Theseus/Library/IntList/ClientSyntax.lean).
The [compatibility proof](../Theseus/Applications/ChainCallerCompat.lean)
and the old-client [`Nodes.complete`](../Theseus/Applications/ChainLink.lean)
are outside the native caller rows. Likewise [`QueueOriginalA`](../Theseus/Applications/QueueOriginalA.lean)
and [`QueueOriginalB`](../Theseus/Applications/QueueOriginalB.lean)
consume launch check lists and are classified as interactive. The
[Unique](../Theseus/Applications/OwnerLaunch.lean) and
[ring](../Theseus/Applications/CircularOriginalLink.lean) launch-type
proofs retain charged entry schemas. A common invocation by itself
cannot distinguish these cases.

## Costs

The resource bound tracks cumulative block-array size, including retired
slots. The following arithmetic reads the proof rules along the returning
paths. It includes the initial sentinel. The values describe the room
checks, distinct from peak live allocation, elapsed time or proof fuel.

| Family | Charges used by the proof | Resulting sizes in source order above |
|---|---|---|
| [Queue](../Theseus/Applications/QueuePublic.lean) | Each array or scalar 1, object 8, push 2, pop or size 1, including failed calls. [Sweep](../Theseus/Framework/BorrowedSweep.lean) returns storage. | A 28, B 19, interleaved 30 |
| [Unique](../Theseus/Applications/OwnerRegistration.lean) | Empty 3, fresh or move 5, assign 5, self 1, release with adoption 6, reset new/null 3/2, get 1, [cleanup](../Theseus/Applications/OwnerLedger.lean) 1 per handle, [caught exit](../Theseus/Framework/Automatic/Finish.lean) 2 extra. | A 15, B 42, interleaved 42, payment 22 |
| [List](../Theseus/Library/IntList/Action.lean) | List 3, scalar 1, push 8, empty 1, failed/successful pop 1/2, reverse length + 2, clear length + 1, [destruction](../Theseus/Applications/ChainCallerModel.lean) length + 2 per remaining list. | First 45, interleaved 56 |
| [Ring](../Theseus/Library/Ring/Contract.lean) | Start at 12, push 11 or 18 on full plus 1 for a literal temporary, query 1, [front/back](../Theseus/Library/Ring/Ends.lean) 18/20, pop 12, saved scalar 1. Weighted adds a counter, two registers and `7 + 21 * length + 10` for traversal. | Window 147, refill 99, weighted 196 |

The [lexical finish](../Theseus/Framework/Automatic/Ledger.lean) requires
no surviving blocks before the final jump. The [Guard postcondition](../Theseus/Logic/GuardModel.lean)
instead specifies concrete memories of size 11 or 12 at the call return
or propagation boundary, starting at 4.

The following development counts use [the supplemental policy](../verification/cost-policy.json).
Columns give tokens from `effort.json` for the open caller at declaration
scope, whole-module mechanical and authored scope, then the separate
link wrapper. Charge each physical line once when taking unions. Rows
sharing helpers overlap. The temporary fixtures have no standalone
row in this policy.

| Policy key | Mechanical by span | Whole mechanical | Whole authored | Link mechanical |
|---|---:|---:|---:|---:|
| `queue.a`, `queue.b` each | 1,268 | 1,299 | 2,851 | 25 |
| `owner.a` | 14,425 | 19,329 | 20,768 | 37 |
| `owner.b` | 19,403 | 20,829 | 22,268 | 37 |
| `owner.interleaved` | 19,590 | 20,994 | 22,433 | 57 |
| `list.first` | 6,175 | 7,623 | 10,582 | 37 |
| `list.alternate` | 6,578 | 7,623 | 10,582 | 57 |
| `ring.window` | 16,035 | 39,176 | 42,103 | 23 |
| `ring.weighted` | 31,697 | 40,087 | 43,014 | 24 |
| `remit`, `remit.alternate` | 14,356 | 18,944 | 20,383 | 65, 82 |
| `recovery` | 1,008 | 1,078 | 1,670 | 82 |
| `recovery.trace` | 994 | 1,064 | 1,656 | 77 |

Use [the cost commands](FrameworkCosts.md#recounting-open-proofs-and-caller-support)
and inspect `callers_by_span.rows[key].standalone`,
`callers.rows[key].standalone` and `links.rows["extra."+key].standalone`.
The matched run still had **6 automatic tasks out of 21**, all clients.
Its median mechanical caller reduction was **26.60%**, below 80%.

## Recheck the fixed set

Use Bash from the checkout root with the [pinned tools](FrameworkProtocol.md).
The commands below run one at a time. Both fixture modes construct proof
modules from fixed C++ files. They draw no Ephyra cases.

```bash
set -euo pipefail
export LEAN_NUM_THREADS=1 CLANGXX=clang++-22
work=$(mktemp -d)
echo "$work"
lake build
export THESEUS="$PWD/.lake/build/bin/theseus"
python3 -B scripts/library_imports.py
python3 -B scripts/logic_fixtures.py
python3 -B tests/ring_import.py

PYTHONPATH="$PWD/scripts" python3 -B - <<'PY'
from pathlib import Path
from framework_measure import explicit_invocation

roots = [
    ("QueueCallerA", "Bounded.callerA"), ("QueueCallerB", "Bounded.callerB"),
    ("OwnerClientA", "Owning.first"), ("OwnerClientB", "Owning.second"),
    ("OwnerClientC", "Owning.alternate"), ("ChainCallerOpen", "Lists.first"),
    ("ChainCallerSample", "Lists.second"), ("CircularWindow", "Circular.callerWindow"),
]
for module, root in roots:
    text = Path("Theseus/Applications", module + ".lean").read_text()
    if not explicit_invocation(text, "Theseus.Applications." + root, "client"):
        raise SystemExit("Review " + root)
    print(root)
PY

lake env lean tests/LogicDependencies.lean
mkdir "$work/tests"
lake env lean -o "$work/tests/Audit.olean" tests/Audit.lean | python3 -B scripts/audit.py
LEAN_PATH="$work" lake env lean --run scripts/ReplayInventory.lean --closure tests.Audit > "$work/closure"
LEAN_PATH="$work" lake env leanchecker --fresh -v tests.Audit
python3 -B scripts/framework_surface.py --report "$work/surface.json"
python3 -B tests/framework_surface.py
python3 -B tests/framework_audit.py
lake env lean tests/framework/QueueOpen.lean
lake env lean tests/framework/OwnerLaunchControls.lean
lake env lean tests/framework/RestoreInterface.lean
lake env lean tests/framework/Chain.lean
lake env lean tests/framework/CircularOpen.lean
python3 -B tests/framework_import.py
python3 -B tests/framework_gates.py

for mode in circular borrowed; do
  python3 -B "fuzz/${mode}_clients.py" --fixture | tee "$work/$mode.log"
  folder="$(head -n 1 "$work/$mode.log")/000"
  LEAN_PATH="$folder" lake env leanchecker -v Program Use Linked Witness Audit
done
```

The [invocation check](../scripts/framework_measure.py) tests the proof
form. [Dependency checks](../tests/LogicDependencies.lean) inspect open
imports, prohibited predecessors, the proof rules used by each caller,
the selected provider and witnesses. [Axiom reports](../tests/Audit.lean)
and the [surface audit](FrameworkSurface.md) check different properties.
The separate fixture directories keep their identically named modules
apart. Retain their `summary.json` and `000/result.json` alongside the logs.
Use direct replay for these two fixtures. Their plans have a null case
field and the [campaign replayer](../scripts/framework_replay.py) at the
pinned revision expects a case with a family. The [acceptance driver](FrameworkAcceptance.md)
documents the additional checks for a clean reproduction.

### What the controls establish

* [Ownership](../tests/framework/Ownership.lean), [list](../tests/framework/ListControls.lean),
  [mixed payment](../tests/framework/MixedControls.lean) and
  [restoration](../tests/framework/RestoreControls.lean) checks preserve
  the residuals for 43, 53, 35 and omitted allowed outcomes. The ownership
  tests also diagnose missing and ambiguous providers. The list tests
  prove that an overlapping output violates separation.
* The fixtures check stale source, changed declaration identity, stale
  linked bytes, missing public facts, duplicate contracts and a wrong
  result. [Ring checks](../tests/ring_import.py) also reject a wrong
  specialization. `Circular.rejectFull` and `Circular.rejectPrefix`
  contradict 3 and 30 using the actual reachable results.
* [Short-circuit tests](../tests/framework_gates.py) exercise
  [a moved handle](../tests/framework/guarded_move.cpp) and
  [a destructive pop](../tests/framework/guarded_pop.cpp). They check
  27 and 39, allocation order and residuals for 3 and 76. An unsolved
  goal demonstrates a proof failure. The exact results or a separate
  contradiction supply the semantic exclusion.
