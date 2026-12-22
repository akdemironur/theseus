# Why did discovery drop this bound?

A loop proof can succeed while discovery discards many proposed bounds.
Use [DiscoverExplain](../../../Theseus/Framework/DiscoverExplain.lean)
to inspect one of those implications. For a function without a proved contract, start with
[input inspection](inspect.md). With [Exploration](Exploration.lean)
on the Lean path, this example asks about the second round of `stride`.

```lean
import Theseus.Framework.DiscoverExplain
import Exploration

#cpp_discovery_rows Examples.Overshoot.selected on "step" from 9 take 2
cpp_explain_discovery weakened from Examples.Overshoot.selected on "step" 10 within 64
#print weakened.query
#print weakened.vector
#print axioms weakened
```

The proposed bound is `i ≤ 3`. At `n = 2`, `i = 1`, the guard holds and
adding three produces four. The vector satisfies the ten hypotheses left
in that round, together with the domain, natural and edge constraints.
The actual loop visits multiples of three. **This refutes the abstract
implication only.** It does not show that the program ever visits one.

## Selecting a row

Use a mutable discovery namespace with `selected` of type
`Definition p`, `allowed` of type `List Int → Int → Prop` and `result`
of type `Mutable.Post`. The declarations suffice even if there is no
`correct` theorem. [ExplainChecks](ExplainChecks.lean) shows how to try
a different result against the same selected function.

Both commands repeat the shared affine search up to ranking. Index from
zero in visit order within `"entry"`, `"step"` or `"exit"`. Steps record the
first unproved live edge per row and round. Exit rows can occur before
and after strengthening. Inspect at most 32 rows per listing. Each row
means the dot product of its coefficients and coordinates plus the bias
must be at most zero. In these examples the coordinates are length, key
and locals in declaration order. The key is unused here.

| Source | Phase and index | Goal | Countermodel | Vector budget |
|---|---|---|---|---|
| [expand](strength.cpp) | entry 0 | i + 1 ≤ 0 | [0, 0, 0, 0] | 1 |
| [weigh](development.cpp) | step 12 | 2i ≤ total | [1, 0, 0, 0] | 2 |
| [stride](development.cpp) | step 10 | i ≤ 3 | [2, 0, 1] | 64 |
| stride with exact length requested | exit 0 | i ≤ n | [0, 0, 1] | 50 |

In `weigh` the second branch adds one to the total. Choosing the first
branch instead adds two and the same vector no longer works. The original
`stride` contract allows overshooting length by up to two. It has no
unproved exit row in this run.

## Scope of the proof

The command searches up to 4096 vectors in coordinate order
`0, 1, -1, 2, -2, 3, -3`, first coordinate fastest. On success it emits
two closed definitions and a theorem `Explain.Refuted selected name.query
name.vector`. Lean recomputes the symbolic loop from the selected function,
checks the edge and path or exit region, and verifies the single vector
against the resulting trial. [Failure.sound and Failure.refute](../../../Theseus/Framework/DiscoverFailure.lean)
establish a violation and the negation of validity. The proof takes the
recorded pool, domain, observation flag, round and goal as data. It does
not prove the history of the search or completeness of the contract
projection. The abstraction can omit a test on a cell.

Exhaustion, missing images and bad widths remain unknown. There is no
diagnosis here for unsupported loop shapes, ranking alone, or later proof
obligations. [ExplainAudit](ExplainAudit.lean) checks the wrong edge,
a mismatched path and an invalid vector, plus exhausted, stale and over-limit
requests. It checks the refutations depend on the selected loops and
checker independently of the providers and search, and that the three
providers remain independent of the diagnostic.

## Focused check

Use the project's pinned Lean and an isolated output tree first on
`LEAN_PATH`. Populate it with the existing discovery dependencies,
including `DiscoverFailure`, `Strength`, `Exploration` and
`tests.framework.AuditModules`. Follow the namespace layout in
[verify.sh](verify.sh). Keep the four output destinations private and
writable. From the project root, with `out` set to that tree, run

```sh
export LEAN_NUM_THREADS=1
for m in DiscoverSearch DiscoverExplain; do
  lean -j1 -DElab.async=false -R . -o "$out/Theseus/Framework/$m.olean" \
    "Theseus/Framework/$m.lean" || exit 1
done
for m in ExplainChecks ExplainAudit; do
  lean -j1 -DElab.async=false -R tests/framework/discovery -o "$out/$m.olean" \
    "tests/framework/discovery/$m.lean" || exit 1
done
leanchecker -v Theseus.Framework.DiscoverSearch Theseus.Framework.DiscoverExplain ExplainChecks ExplainAudit
```

The shared [search](../../../Theseus/Framework/DiscoverSearch.lean)
grows by 27 active lines and 362 tokens under the project lexical counter.
The optional command adds 110 active lines and 1,470 tokens. The two test
modules add 81 active lines and 924 tokens together. These figures measure
source size. Ordinary proposals keep the existing ranking and row order,
disable journal capture and do not run countermodel search.
