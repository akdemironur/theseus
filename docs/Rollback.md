# Constructor failure and reachable cleanup histories

Consider a failed constructor with two completed members. If the second
destructor writes through a reference, the first can observe the write.
If the second throws out of unwinding, the first must never run. A list
of cleanup commands by itself answers neither question.

This page describes the conditional leaf proofs and the four earlier
execution certificates. [Checked nested construction](Lifetime.md)
derives the structural obligations from class declarations in a
separate core fragment. It covers recursive ownership, including a
child whose own constructor fails after adopting some members.

## Language argument and fragment

Use the C++20 draft N4861 and the Linux x86-64 LP64 assumptions of
[the model](../DESIGN.md). For a non-delegating constructor, direct
members initialize in declaration order before the body, regardless of
the spelling of the initializer list
[[class.base.init]/12–13](https://timsong-cpp.github.io/cppwp/n4861/class.base.init#13).
If construction exits by exception, eligible direct members have finished
initialization and have yet to start destruction. They unwind in reverse
completion order. The failed object's own destructor body does not run
[[except.ctor]/2–3](https://timsong-cpp.github.io/cppwp/n4861/except.ctor#3).
Destructor entry, the body, child cleanup and storage retirement are
distinct points [[basic.life]/1](https://timsong-cpp.github.io/cppwp/n4861/basic.life#1),
[[class.dtor]/14–15](https://timsong-cpp.github.io/cppwp/n4861/class.dtor#14).
An exception escaping a destructor called during unwinding requires
termination before further unwinding. A throw handled inside the body
does not have this consequence
[[except.throw]/7](https://timsong-cpp.github.io/cppwp/n4861/except.throw#7),
[[except.terminate]/1–2](https://timsong-cpp.github.io/cppwp/n4861/except.terminate#1.4).

The structural result concerns one construction and cleanup episode in
a single thread. Its domain is given by derivations over machine states.

* [Building](../Theseus/AdoptionTrace.lean) starts at a constructing
  non-array owner with reserved direct record slots. Each transfer
  initializes the next declared field. The child has a later block,
  index zero, a named destructor and no owned children. It may contain
  references. Ordinary intervening steps preserve the owner and earlier
  transfers. They may initialize the active child and change shared data.
  At failure, any remaining suffix is reserved. The original exception
  reaches the pending owner registration, possibly through drops.
* [Call and Body](../Theseus/RollbackBody.lean) check real dispatch,
  receiver setup and each intervening step. Body steps exclude automatic
  destructor dispatch and field transfer. Effects can change scopes,
  append blocks or write unprotected blocks. Disjoint local edits and
  tree transitions use their existing frame theorems. Protect the adopted
  slots, and also the parent for the owner-preservation theorem. The
  dispatch and retirement rules separately handle the active slot.
  Two bodies may write the **same** unprotected object.
* [Episode](../Theseus/RollbackEpisode.lean) follows the issued instructions.
  A returning body reaches member cleanup and its own continuation,
  including a possible exception barrier. An escaping body reaches a
  new throw with a valid exception object and an escape path past the
  suspended unwinding. A [finite interruption](../Theseus/RollbackCut.lean)
  may stop at a dispatch boundary or during a body without any assumption
  about future progress.

These hypotheses restrict control, layout and local effects. They do not
supply the expected destructor sequence or its result. They exclude bases,
delegation, arrays, unions, unfinished child trees, reentrant replacement
of a protected member and bodies that require other automatic destructor
calls. The escape case here covers a new value throw. See the separate
[boundary rules](../Theseus/UnwindBoundary.lean) for rethrows and other
exception sources. There is no general derivation of these conditions
from C++ syntax or from an arbitrary machine path.

## What the execution proof establishes

A [ticket](../Theseus/RollbackTrace.lean) records the block and index,
generation and destructor identifier. Storage identity alone does not
identify a lifetime. A successful owned record transfer at `initField`
emits an adoption. A named automatic call that changes a live block to
destroying emits an entry. The observation does not count constructor
returns, explicit destructor calls, successful returns from a destructor,
or final release. In this fragment transfer of the completed live child
is the point at which it becomes eligible for this owner's rollback.

1. `Building.invariant` recovers the live generation and destructor at
   each successful transfer. Distinctness follows because an adopted slot
   already carries a destructor and cannot be transferred again. The
   reserved suffix contributes no actions. `Snapshot.descent_iff` inverts
   both failure transitions. Under either policy the actual queue must be
   exactly the reverse of the transfers, followed by owner release and
   resumption of the original exception.
2. [Building.execution](../Theseus/RollbackExecution.lean) starts with
   those two steps and an episode on **whatever code they issued**.
   It produces a machine walk from construction, with eligible prestates
   for the entries. Every entered ticket was adopted. No block appears
   twice. `Queue.returned` proves retirement of that generation and
   removal of its destructor while retaining all waiting siblings.
   Normal cleanup consumes the entire reverse list.
   [Building.owner_preserved](../Theseus/RollbackOwner.lean) identifies
   the original constructing owner immediately before its release.
3. An escaping second throw terminates in its originating step. The
   observed nonempty prefix includes the throwing destructor, so it can
   equal the full list. Independently, `Building.interrupted` proves
   that after any admitted finite attempt with *n* calls, the entries
   are exactly the first *n* of the reverse list. The remaining suffix
   is still eligible in the reached store. This applies under either
   policy without a terminating extension. For a certified fixed episode,
   [Episode.any_fixed_path](../Theseus/RollbackPrefix.lean) also compares
   **any** finite fixed path from its queue, including administrative
   steps and possible later resumption after normal cleanup.
4. `Entries.provenance` supplies a reachable live prestate for each
   entry. `Ticket.no_stale_entry` identifies the matching generation and
   named destructor there. The machine command itself carries an address.
   The proof relies on the protected slots and the intervening effects.
   An arbitrary edit to a waiting slot invalidates this argument.

## Replacement and retained lexical cleanup

A different obligation belongs to a mutable complete automatic object
with a nontrivial destructor. N4861
[[basic.life]/8–10](https://timsong-cpp.github.io/cppwp/n4861/basic.life#8)
allows a new lifetime to take its place on exact storage overlay with
the same type up to top-level cv, subject to the complete const and
potentially overlapping subobject restrictions. The corresponding-subobject
clause is recursive. Here the target is the complete object. A declaration
that still owes implicit destruction needs a suitable live object then.

[Lexical.History](../Theseus/LexicalCleanup.lean) follows actual placement,
constructor entry, publication, explicit destruction and retirement edges
for flat or nested records. Other steps may push and pop non-owning
scopes, allocate fresh storage and change other blocks while preserving
the root. The source restrictions and original declaration are premises.
`Owner.registration` retains the owning scope and action.
`History.current` counts every reservation, including failed attempts,
in the root generation. `History.implicit_target` inverts a successful
live dispatch. Its target is the original lifetime or the latest published
replacement at the same declaration, address, extent and record type.
The gap after retirement without repair admits only the modeled UB step
when that command is reached (`History.gap`). The proof does not force
control to reach the command.

[Two initial-state witnesses](../Theseus/LexicalExample.lean) cover a
generation-one replacement and failed argument evaluation. The gap
diagnostic is Lean-only. These results do not license different-type
overlay or transfer of a pending member ticket to an unrelated object.

## Independent executable checks

[Walk](../Theseus/RollbackTrace.lean) annotates the inductive `Step`
relation. Erasing its observations recovers reachability in both
directions. [record](../Theseus/RunTrace.lean) uses ordinary fixed steps.
A successful run gives a walk under either policy. A final fixed walk
is recordable with sufficient fuel.

[Bounded](../Theseus/RollbackCheck.lean) requires the postcondition at
each final and a smaller derivation for **every** unrestricted successor
of a live state. The executable `certify` rejects truncated expansions.
It is sound and complete for this height bound given adequate arity at
reachable states. Failure to certify gives no exclusion. Progress gives
an accepting extension from every reached prefix. For a single specified
word and outcome, `Bounded.exact` proves both existence and exclusion
of any other pair, even for paths without an explicit fuel bound.

For the [four core programs](../Theseus/RollbackExample.lean),
[exact and early_iff](../Theseus/RollbackResults.lean) check the following
complete sets. Each row has one pair. A means adoption and D means entry.
F and L are respectively `(3,0,0,~First)` and `(4,0,0,~Last)`, in block,
index, generation and name order. The owner occupies block 2.

| Failure point and C++ fixture | Word | Outcome | Height, arity |
| --- | --- | --- | --- |
| [Before First](../tests/rollback_before_first.cpp) | empty | normal 0 | 137, 2 |
| [Before Last](../tests/rollback_before_last.cpp) | AF DF | normal 2 | 137, 2 |
| [Owner body](../examples/nested_rollback.cpp) | AF AL DL DF | normal 42 | 137, 2 |
| [Last throws during rollback](../tests/nested_rollback_escape.cpp) | AF AL DL | termination during unwinding | 83, 2 |

The two full-construction examples also instantiate the structural
theorems [from the initial state](../Theseus/RollbackIntegration.lean).
[Construction](../Theseus/AdoptionExample.lean) starts at step 12, with
transfers at 32 and 51. Failure at 62 issues the queue at 64.
[Last enters at 65](../Theseus/EpisodeExample.lean) and stores 40 in the
shared scalar at 78. `pending_at_write` shows First is still eligible
there on both paths. Escape terminates at 83. On return Last retires,
First enters at 88 and updates 40 to 42 at 101. Owner release at 113
precedes the handler. The structural witnesses establish actual stores on
these paths. The all-path certificates establish the projected words and
outcomes. They do not assert equality of every intermediate store.

## Trust and reproduction

The clause argument is a review of N4861. Kernel proofs concern the
specified machine and its shared primitives. The checkpoint tactic
packages closed equalities as kernel-checked reflexivity proofs.
[Frontend tests](../tests/frontend.lean) inspect the four Clang
translations and compare recorded identities, generations and outcomes.
Name resolution, types, AST translation and this test remain trusted.
The [defined generator](../fuzz/tests/differential/nested_rollback.rs)
uses an independent arithmetic prediction for two noncommuting updates.
Native exit codes check that bounded observation only. The escaping case
and failed replacement diagnostic are excluded from native validation.

The [serial comparison](../COVERAGE.md#current-measurements) includes
24 generated cases and three fixed cases of nested rollback. Their 27
complete outcome sets were compared with 108 native executions. Repeat
the separate 64-draw run with the following command.

```sh
EPHYRA_SEED=8731209 EPHYRA_TESTS=64 EPHYRA_REGRESSIONS_DIR=$(mktemp -d) \
  cargo test --manifest-path fuzz/Cargo.toml --locked --test differential \
  nested_rollback_orders -- --exact --nocapture
```

Including the fixed cases, this run checked 67 complete sets and 268
native executions. See the [six levels of evidence](Evaluation.md#what-is-established)
for the distinction between testing and proof.
