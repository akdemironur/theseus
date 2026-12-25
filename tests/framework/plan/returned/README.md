# Returning through a getter inside an if

In [guarded_read.cpp](guarded_read.cpp) the move leaves `a` empty and `b`
owning 42. Short circuiting skips the second operand of the first guard.
The second guard evaluates both operands. Its taken block returns
`*b.get()`, skipping the outer `return 252`. The call in that block spends
a slot even though it preserves the value of the pointee. The proof
starts that expression at 14 slots, finishes at 15 and gives both
bindings to the two-slot cleanup.

[ReturnOpen](ReturnOpen.lean) supplies the public `UniqueInt` contract
and the expected value. Its proof body is

```lean
  cpp_observe_move against (Complete program 42)
```

The same command on the original [guarded move](../../guarded_move.cpp)
proves [27](ReturnLiteral.lean). It discharges three resource splits there
and four in the new case, with no hand-entered paths or final repair.
The declarations enabling the method rules are explicit in both files.
This is a comparison using an existing public ownership protocol and
the existing join and extraction proofs. The imported program includes
the linked C++ definitions. The client assumes the operation specification
and its checked proof cannot use the concrete provider theorem.

## Rules and limits

* [Inside](../../../../Theseus/Framework/Automatic/Inside.lean) describes a
  value-producing observation in one empty lexical scope. It exposes the
  actual outer memory after evaluation, the new inventory and exact spent
  slots. `Inside.deref` borrows the designated result from that inventory.
  `Inside.returning` removes precisely the empty scope.
  [`Run.innerExpression`](../../../../Theseus/Framework/Automatic/Composition.lean)
  skips the surrounding suffix and passes the resulting frame to
  [`Cleanup.returned`](../../../../Theseus/Framework/Automatic/Finish.lean).
  `Run.innerCall` specializes this rule to a direct call. The original
  measurements below include the formerly separate cleanup proof.
* [OwnerInside](../../../../Theseus/Applications/OwnerInside.lean) uses
  the public getter's `Post`. It strips one scope from the post-memory
  and keeps its blocks, including the new retired slot.
  [ReturnRead](ReturnRead.lean) composes the getter with the borrow rule.
  The existing [split](../MixOwnerCertificate.lean) passes the receiver
  to the method while the pointee stays framed. The [gate](../JoinGate.lean)
  proves both operand orders before continuing through a common tail.
* [GuardedPlan](GuardedPlan.lean) supplies the domain-specific rule choices.
  A returning block tries the registered operation before falling back to
  a local read. The [generic planner](../../../../Theseus/Framework/DischargePlan.lean)
  accepts one entry tactic producing one child, one branch tactic and
  one tactic for all its remaining goals. It discovers the actual paths,
  tags and arities. It restores tactic state before checking the
  reconstructed script at the original proposition. Entry and branch
  run twice. Each leaf is checked once in the resulting proof.
  Use deterministic tactics without external side effects.
* `cpp_discharge?` closes the goal and shows a `cpp_reconstruct` script.
  `cpp_discharge` skips display. The existing `cpp_recipe?` inspects a
  supplied outline without closing a goal. Display removes quotation
  scopes and qualifies global references where necessary. The two
  printed C++ proofs are compiled separately with no import of the
  original caller. General macro output can still require the original
  namespace, local notation, options and declarations.
* There are at most 254 leaf goals under the existing 256-node budget.
  A mismatched target, malformed entry, failed or incomplete leaf, or
  excess children fails with the original goal available. See
  [DischargeTests](DischargeTests.lean) and the [two limit cases](DischargeBoundary.lean).
  This procedure needs a uniform leaf tactic. The explicit planner
  remains available for mixed manual and automatic goals.

## Checks and evidence

[ReturnLink](ReturnLink.lean) instantiates the actual header, obtains
`VerifiedMain` and derives `NormalResult`. [ReturnWitness](ReturnWitness.lean)
checks one execution independently, including acquisition and release of
the same allocation. Its fuel of 1,200 bounds the witness only.
[ReturnAudit](ReturnAudit.lean) combines the two directions to prove
`OutcomeOf program o ↔ o = .normal 42`, checks method, split and branch
counts, and rejects 252. [LiteralAudit](LiteralAudit.lean) requires the
ordinary inner-return rule on the other program and excludes the old
complete caller. Both are exact results in the current model.
[ReturnControl](ReturnControl.lean) recovers the old unresolved `Local`
at `case.cpp:7:56`. It proves that the new slot cannot be erased from the
account and that a live owned block cannot survive successful cleanup.
The [original controls](../MixOwnerControls.lean) still reject a lost
operand order and the wrong split.

The new C++ source exercises the limitation described in the
[reconstruction job](../../../../verification/deterministic/b1_modes.md#reconstructing-a-guarded-read).
The exact earlier failed translation was unavailable in the public
development records inspected here. That job keeps its original explicit
manual leaf and classification. This comparison has no transfer credit.

## Reproduction

With the pinned Theseus toolchain, importer and the existing base library
built, from the repository root use

```sh
lake build Theseus.Framework.DischargePlan Theseus.Framework.Automatic.Inside Theseus.Applications.OwnerInside
out=$(mktemp -d)/guarded
lake env bash tests/framework/plan/returned/check.sh "$out"
```

[check.sh](check.sh) stages the two cases separately as `case.cpp` with
the actual project header. It imports each, checks readback, builds the
clients before the providers, compiles their printed proofs, and checks
the exact named replay streams. The synthetic tests have two names.
Each application has eighteen names including the shared return and
cleanup modules, plus the separate printed proof.
The common engine is the same in both applications. Inspect
`read/open/ReturnOpen.log` and `literal/open/ReturnLiteral.log` under
the result directory, with the corresponding `printed` and `audit` logs.
