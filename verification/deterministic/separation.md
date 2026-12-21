# Occurrence deletion and exact frames

The structural checker in `Theseus/Framework/Separation.lean` interprets
unit, opaque assertion leaves and separating conjunction. The caller
provides a table and a `Link` at each of three boundaries. Each link
implies an equality with the **actual assertion**. The evaluator never
decides equality between assertions.

A script records the original tree, current-list deletion indices,
the requested tree and the final frame tree. All three trees are
compared with the current target. `picked` proves one deletion preserves
the inventory up to permutation. `selected` lifts this to all steps.
The selected IDs must occur in request order. The surviving list may
be permuted to the stated frame. `partition` proves the exact split and
joint uniqueness of requests and frame. Distinct leaves may denote
identical assertions.

`flatten` handles arbitrary nesting and units. `permute` uses the BI
laws. `sound` reconstructs `Take` and `replay` uses the three links.
Closing requires the original framed entailment or an explicit proof
that the frame entails the unit. Persistence, domain equality, write
safety, generation, phases and restoring wands remain separate.

## Using a delayed script

See `tests/framework/plan/ExtractionReplay.lean`. For source
`A ∗ F ∗ B` the request `B ∗ A` leaves `F`. The candidate selects
index 2 and then index 0 from the shorter list. The stored instructions
are checked by

```lean
cpp_take_checked double against takeBoth using (bothLinks a f b)
```

`Separation.Hints.plan` takes an explicit target, defaults to 64
deletions and returns instructions or a diagnostic. `Hints.inspect`
reports the stable occurrence paths and order. No Lean expression or
metavariable assignment is cached. `manual` supplies the frame link
independently. `recovered` proves the original goal after failed attempts
on changed targets. Generation changes are tested on a real integer
assertion. The producer is optional during proof checking.

## Focused comparison

Compile `Separation` and `SeparationPlan` under `Theseus/Framework`.
With project imports available, compile the stems prefixed by
`tests/framework/plan/Extraction` in the order `Sites Replay Calls
Controls Scale`. Then compile `Theseus/Framework/SeparationHints`
and `ExtractionProposals` followed by `ExtractionAudit`. The audit uses
`tests.framework.{KernelDeps,AuditModules}`. Use `lake env lean -j1 -R .`
with module-relative outputs on `LEAN_PATH`, then
`lake env leanchecker -v` on the ten module names.

The same four judgments are instantiated with direct combinators and
the checker. Both indexed stores preserve the actual write result,
event word, caller resources and updated slice or asset. The other two
judgments join and split adjacent borrows. The audit requires the
selected representation laws and `Take.restore`, excludes the old
implementations and keeps the proposer out of the replay dependency
closure. Controls include missing or extra steps, reordered requests,
a missing frame, duplicate source IDs, reuse, invalid indices, moved
units and insufficient fuel. The 4- and 16-leaf reversals compare
checked extraction with direct induction. No performance conclusion
follows from these proof checks alone.
