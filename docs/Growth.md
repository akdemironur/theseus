# Copy growth, rollback and publication

`Theseus.Applications.Growth.Body` proves
`Applications.Rebuild.implementation` for the existing open
`Library.Mini.Grow.Spec p concrete concretePlan Tracked.Members`.
Its sole parameter beyond the program is `Header.Linked library p`.
`GrowthLink` specializes the result to the unchanged linked vector program.
The public callers of that program have their own proofs.

The method takes a positive legal capacity accommodating the result and an
optional live source. The source can be an item in the old vector. Both
charge counters are signed. A negative counter disables the associated check.
The old vector and plan must be live, the continuation ordinary and safe for
the exception object, slot zero unavailable and at least `9 * size + 24`
slots available before the modeled bound. These slots are cumulative. A
retired slot does not increase the allowance.

| Exit | What the caller recovers |
| --- | --- |
| Table refusal, 71 | Same vector and plan, exception rights, no completed temporary |
| Allocation or copy refusal, 71 or 72 | Same vector identities and borrows, spent credits, exact reverse cleanup of the copied prefix, no temporary storage and one fresh exception |
| Publication | Fresh vector storage of the requested capacity, previous contents followed by the optional value, spent credits and old storage expired |

The failure post includes the length and values of the successful prefix,
a proof of the precise refusal, and once-only events. The success post
includes the exact release list and absence of repeated events.
`Grow.Completed.invalidates` excludes every previous borrow regardless of
payload equality. Moving the temporary's storage and retiring the old vector
takes place after all fallible copies.

## Using the rules

* `Framework.Part` projects binders, statements and operands of the selected
  definition. `Syntax.find` connects the function with the linked program.
  The enclosing rules consume the actual deep syntax. `cpp_position%` obtains
  line and column from an imported expression for rules taking this pair.
* `Framework.While.prove` accepts a memory-dependent invariant, a natural
  rank and a result predicate stable under prepending an all-choice path.
  `Scan.loop` uses the unvisited count as rank. A refusing step proves the
  exceptional result immediately. An advancing step must establish the
  updated footprint, charge, progress and remaining slot bound before it
  can use the continuation. This proves a finite segment to the specified
  boundary, with no termination assertion about the caller.
* `Framework.Branch` composes branch selection and calls with two operands
  checked to leave memory unchanged. The call proof covers every permitted
  operand order. `Framework.Retirement` checks an actual pending schedule,
  separates normal leave and exceptional unwinding and requires the owned
  slots to be dead before using the empty expiration effect.
* On an indexed `Rule`, `cpp_settle path yielding R at stmt` opens a
  resource transfer and a postcondition for the exit reached by `path`.
  The source statement supplies a diagnostic location. The path must
  prove the actual resumed code, stack, memory and word. The alternative
  `cpp_settle path using law at stmt` supplies the transfer proof and
  leaves the post. A pending cleanup does not count as a return.

The callee proofs reused here are the temporary constructor
(`Growth.success`, `Growth.failure`), append (`Append.success`,
`Append.failed`, `Append.denied`), vector destruction (`Mini.destroy`)
and move assignment (`Transfer.assign`). The shared original growth
inputs are `GrowAPI`, `GrowInput`, `GrowModel`, `CopyBudget` and
`CopyCredits`. The replacement proof has no imports of the earlier
copy loop, commit implementation, growth body, callers or witnesses.
The dependency test checks private helpers as well. Some shared equation
lemmas are generated independently in both branches. The audit compares
their types and proof terms.

This is an interactive migration. All application modules count toward
proof effort, including adapted parameter binding and return, cost,
framing, constructor, copy, destructor and move lemmas. Header selection
does not infer these representation laws or the loop invariant. Public
interface checks, missing transfers, pending cleanup and incorrect posts
are exercised by `tests/framework/GrowthInterface.lean`. See
[changed-header replay](../fuzz/GrowthBody.md) for opt-in execution and proof tests.

## What the two callers use

The reserve and push wrappers in the original public implementation call
the stronger path lemma `Grow.run`. They use the three
[branch consequences](../Theseus/Library/Mini/GrowConsequences.lean)
moved verbatim from lines 14–80 of the launch `GrowRules.lean`. This
keeps the predecessor theorem `Grow.implementation` out of the environment
for both the rollback and the paired history link. The wrappers remain
library work. Neither caller constitutes a second proof of the growth
body. The separate growth measurement uses `Rebuild.implementation`
without the path lemma, those consequences or the original wrappers.
