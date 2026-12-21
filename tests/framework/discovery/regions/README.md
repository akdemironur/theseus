# Discovering what the cells contain

For the [in-place three-way sort](../../mutable/flag.cpp), the entire
input after imports and namespace setup is

```lean
cpp_discover_regions Demo.Flag.program "_Z10dutch_flagPii"
  requires (fun xs _ => xs.length ≤ 2147483647 ∧ Elements xs (fun v => 0 ≤ v ∧ v ≤ 2))
  modifies allCells
  ensures (fun xs _ a v => v = .unit ∧ a.Perm xs ∧ a.Pairwise (· ≤ ·))
```

[The declaration](RegionFlag.lean) uses the [same specification](../../mutable/Flag.lean)
as the explicit proof. The engine finds the local layout, six slots
including parameters, a decreasing width and the properties of the
processed cells. All seven providers here have zero application-specific
proof steps, hints, auxiliary lemmas, supplied invariants or measures.

## Where the invariant comes from

[The command](RegionDiscover.lean) uses the existing [arithmetic search](../../../../Theseus/Framework/DiscoverSearch.lean).
It learns `0 ≤ lo ≤ mid ≤ hi ≤ n` and selects `hi − mid`. The new pass
then follows **one arbitrary output cell** through each symbolic path.

1. [Order the cuts](RegionZones.lean) between zero and length using
   arithmetic implications. Keep a chain of comparable local variables.
   Each adjacent pair forms a half-open interval. A comparison against
   a constant or input scalar proposes facts about the value read.
2. [Trace the cell](RegionOrigins.lean) from the last write backward.
   A hit on a saved read resumes at the version that read saw. A miss
   keeps looking. Both equality and disequality constraints matter when
   a swap writes the same location twice. A computed value without a
   known source supplies no inherited fact.
3. [Build transfers](RegionTransfer.lean) from possible old intervals to
   new ones. Drop an edge on an arithmetic contradiction. Grant a test
   label only if its read denotes the source cell. Initially empty regions
   can carry all labels. Others carry none. Remove any label that an
   incoming edge fails to supply or inherit. Iterate until stable, with
   a bound of one more than the number of initial labels.
4. Replay those facts as quantified `Each` obligations in the actual
   imported execution. A successful arithmetic filter cannot discharge
   a proof obligation. Lean checks the initial state, every branch,
   both stores of each swap, bounds, integer operations, the write set,
   the well-founded decrease and the original postcondition.

| Region in the sort | Surviving tests | Consequence under the input domain and permutation |
|---|---|---|
| Before lo | v < 1 | v = 0 |
| From lo to mid | v ≥ 1 and v < 2 | v = 1 |
| From mid to hi | None | No new restriction |
| From hi onward | v ≥ 1 and v ≥ 2 | v = 2 |

[Other projections](RegionProject.lean) turn a list equality into a cell
equation or open a natural witness bound to the actual return value.
[The slice search](RegionSlices.lean) replaces the input by a prefix or
suffix if its boundary spans the list from entry to exit. This accounts
for the stable filtered prefix in `remove_if`. The first proposal there
left a preservation goal. The second added the original suffix
relationship. [Normalization](RegionNormalize.lean) simplifies observations
in both the conclusion and instantiated hypotheses. The existing
[mutable laws](../../../../Theseus/Framework/MutableLaws.lean) cover
permutation, pointwise order, reversal, exchange and prefix updates.

## Checked applications

The six earlier contracts retain their exact argument order, preconditions,
write permissions, outputs and costs. [The audit](RegionAudit.lean) states
them independently. Each provider proves `Mutable.Contract` on an allocated
slice. [A separate check](RegionEmpty.lean) also supports an empty view at
null. Its [shared rule](RegionNullable.lean) proves the empty path from
the selected code. The old rule left a signed minimum equality open for
`fill_count`. The extension closes arithmetic within that subgoal.

| Input | Selected measure | Rows tried | Successful proposal | User lines / tokens | Emitted lines / tokens |
|---|---|---:|---:|---:|---:|
| [dutch_flag](RegionFlag.lean) | hi − mid | 840 | 1 | 4 / 68 | 82 / 1258 |
| [reverse](RegionReverse.lean) | hi | 258 | 1 | 4 / 40 | 50 / 853 |
| [partition](RegionPartition.lean) | n − i | 474 | 1 | 5 / 80 | 63 / 831 |
| [remove_if](RegionRemove.lean) | n − i | 228 | 2 | 6 / 86 | 62 / 728 |
| [fill_count](RegionFill.lean) | n − i | 228 | 1 | 5 / 56 | 63 / 857 |
| [stamp](RegionFrame.lean) | length − cursor | 78 | 1 | 4 / 73 | 61 / 696 |
| [group_high](RegionVariation.lean) | scan | 474 | 1 | 5 / 80 | 68 / 955 |

The parent `cpp_discover` found measures but left contents goals on the
first four original specifications. The six existing inputs are public
development cases. The [additional C++ control](Variation.cpp) was authored
after pinning the [seven inference modules](engine.sha256) and the
[common engine](../inference.sha256). It puts the key first and scans
backward. Both cursors decrease. It retains values equal to the cutoff
on the left and proves permutation. The first attempt passed unchanged.
Its main exercises self-swaps and a distinct-cell exchange. Theseus returned
337, with exit status 81 under GCC and Clang. This structural check earns
no blind-selection credit.

The [source meter](../../../../verification/deterministic/scalar-cost/regions.py)
counts 33 lines and 483 lexical tokens for the commands. Whole provider
files cost 92 lines and 719 tokens. Successful emitted layouts, annotations
and scripts cost 449 lines and 6,178 tokens. This excludes syntax-built
declarations, discarded trials and proof terms. The new inference modules
cost 551 lines and 5,787 tokens. The 31 common files cost 4,885 lines and
59,596 tokens. The optional empty extension adds 27 lines and 218 tokens,
uses 194 lines and 2,325 tokens of empty-view support and has a 29-line
application file costing 113 tokens. [Controls](RegionChecks.lean) and the
new term audit cost 794 and 1,826 tokens respectively.

## Limits and reproduction

The [parent syntax and arithmetic limits](../README.md) apply. The cell
pass bounds the analysis at 8 stores per path, 64 origins, 32 comparison
labels and 1,024 transfer checks. It uses affine destinations, excludes
extra quotient columns and reasons about a single cell at a time.
A lack of candidate facts says nothing about correctness. The graph
can forget correlations and the proof may need a different abstraction.

From a checkout with the base library and native CLI built, use

```sh
out=$(mktemp -d)/regions
bash tests/framework/discovery/regions/verify.sh "$out"
python3 -IB verification/deterministic/scalar-cost/regions.py "$out"
```

[The driver](verify.sh) checks the [inventory](sources.sha256), public
translations and common object hashes. `RegionFlag.log` includes candidate
eliminations, transfers and the emitted proof. `RegionRemove.log` also
shows the discarded first proposal. [Five negative controls](controls.sh)
check a wrong ordering, stalled progress, a missing store, a flipped
filter and a write beyond the stated permission. They require the actual
diagnostics and never execute changed C++. The rank failure reports a
search limit. The other failures give open Lean obligations. Neither
kind of rejection establishes a semantic counterexample.
