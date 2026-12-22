# Exact results under a bounded existential

The two verifications below give a return value both a range and an exact
meaning. Both take the ordinary C++ source and a contract. Neither user
command contains an invariant, a rank, an auxiliary lemma or a tactic.

* [weigh](../development.cpp) adds two for a negative element and one
  otherwise. [The contract](WeightResult.lean) forbids writes and retains
  both bounds from [the first proof](../Exploration.lean). It also requires
  the length plus the number of negative elements. At length two both
  `[1,1]` and `[-1,-1]` admit a result between two and four. The exact
  results must be two and four respectively. The domain caps the length
  at 1,073,741,823 so even twice the length fits a signed integer.
* [fill_count](../../mutable/transfer.cpp) overwrites each cell with its
  index and reads that cell back to decide whether to increment the count.
  [The contract](FillResult.lean) requires every final cell to equal its
  index and the result to be at most the length and exactly
  `min(size, max(key, 0))`. It permits any signed key and lengths from
  zero to 2,147,483,647. The input contents are unrestricted.

## From an equation to a loop fact

The [reader](../../../../Theseus/Framework/DiscoverQuery.lean) opens one
natural witness at a time and checks for a direct equation with the actual
return in either orientation. Affine bounds and cell predicates use the
same binder check. The [projection](../../../../Theseus/Framework/DiscoverPost.lean)
examines the equations in source order. It skips affine facts already
handled by the query. An input-dependent right or left side must close
over just the original list and key. Applying it back must recover the
same integer value. A second existential cannot supply the missing
equation, even when it uses the same printed variable name.

The [slice search](../../../../Theseus/Framework/DiscoverObserve.lean)
proposes this result on a prefix or suffix. On both examples the first
attempt uses the prefix up to the loop cursor and a natural rank of
length minus cursor. The verifier checks initialization, both branches,
the exact scalar operations and array accesses, the allowed writes, rank
decrease and the entire original postcondition. In the write case the
invariant also keeps the remaining suffix unchanged. Finite candidate
selection can miss a valid proof. Only one extra reduction is selected.
Equations inside implications or disjunctions do not qualify. The exit
tactics can still need a particular conjunct order to construct a witness.

## Evidence and costs

| Command | User lines / tokens | Emitted lines / tokens | Directions / inequalities / edges | Slots |
|---|---:|---:|---:|---:|
| `cpp_discover` | 5 / 90 | 62 / 718 | 36 / 180 / 2 | 4 |
| `cpp_discover_regions` | 5 / 74 | 63 / 857 | 76 / 228 / 2 | 5 |

Each provider file also has 32 tokens of imports, namespace, opens and
assumption reporting. The three emitted fragments cover the layout,
annotation and proof script. These figures exclude compiler elaboration
and terms created directly in the environment. Using the
[source meter](../../../../verification/deterministic/scalar-cost/discovery.py),
the two edited discovery modules add 110 tokens together over `beb013b`.
The `Discover*` modules in [the inference inventory](../inference.sha256)
now total 21,505. The [region modules](../regions/engine.sha256) add 5,794.
The [scope controls](WitnessBinding.lean), [empty extensions](WitnessNull.lean)
and [audit](WitnessAudit.lean) add 701, 41 and 927 tokens. These are
incremental development comparisons. The existing call rules, tactics
and toolchain remain dependencies.

On the same two inputs the earlier projection left the exact equations
open at exit. A first implementation emitted `Int.ofNat` and failed to
normalize the minimum in the store case. The projection now uses the
ordinary natural cast and checks it against `Int.ofNat`. Both final
proofs use one attempt within the four-attempt budget. The empty
extensions also cover null pointers at length zero.

## Reproduce from the project root

Use the pinned toolchain and installed dependencies. The test reads
the C++ translations back with the native importer and compares the
source inventory. Give it an unused directory.

```bash
lake build theseus Theseus.Framework.EmptyMode
out=$(mktemp -d)
lake env bash tests/framework/discovery/witness/check.sh "$out/results"
```

The [test](check.sh) checks both contracts and their selected definitions,
the inferred slice, the actual write and return rules, the empty paths,
the three approved axioms and the named kernel replay. Both commands
are development cases outside the frozen discovery cohorts. The
negative checks increase each exact answer by one and, separately,
make the lower bound strict while keeping the correct equation. The
first two fail even at the empty prefix. The last fails at exit for
an array without negative elements.
