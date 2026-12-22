# General discovery for a read-only scalar call

The [ordinary C++ functions](../../scalar/search.cpp) take a pointer, a length
and a key. The two user declarations are complete below. In each file import
`StrongDiscover` and `Program`, then place the command in a separate namespace.

```lean
cpp_discover_scalar Demo.program "_Z11lower_boundPKiii"
  requires (fun xs _ => xs.length ≤ 2147483647 ∧ xs.Pairwise (· ≤ ·))
  ensures (fun xs k => xs.findIdx (fun x => decide (k ≤ x)))
```

```lean
cpp_discover_scalar Demo.program "_Z11count_equalPKiii"
  requires (fun xs _ => xs.length ≤ 2147483647)
  ensures (fun xs k => xs.count k)
```

[Lower](StrongLower.lean) returns the first position at or above the key,
including the first duplicate, and the length if the key exceeds all values.
[Count](StrongCount.lean) returns the exact number of matches in any order.
Both return zero on empty input. Neither uses a query or result slot in the
array.

Each `correct` theorem has the [original scalar contract](../../../../Theseus/Framework/ScalarCall.lean).
For any admitted view, gathered argument stack, order and continuation,
execution reaches the continuation with the in-range result. Every original
block survives unchanged, including cells outside a subrange. A valid
runtime block index is required. The empty view can start at null and needs
no live elements or backing allocation. The caller needs space for six
private blocks in Lower or five in Count. This includes parameters. No
private binding escapes. See [the view requirements](../../scalar/README.md)
for the model and the separate rule for pure argument expressions.

## How to follow a proof

1. The importer supplies a [program](../../scalar/Program.lean) for the
   C++ file. [The command](StrongDiscover.lean) selects a definition,
   obtains its layout and paths and projects the scalar result to an
   equality for the [common search](../../../../Theseus/Framework/DiscoverSearch.lean).
   It rejects paths with array writes. Input equality in that projection
   is useful for search. Caller preservation follows from the execution proof.
2. The common [discovery engine](../inference.sha256) proposes affine
   facts and ranks over all transitions, including a two-component rank
   when needed. It also proposes observations on input slices and ordered
   indices from the contract. Count maintains a prefix observation. Lower
   checks an ordered comparison against the full-list cut. The search can
   drop useful facts or propose an invalid alignment. Lean must establish
   every fact used in the proof.
3. [Rendering](StrongRender.lean) builds the branch proof using these
   proposals. [The step rules](StrongSteps.lean) demand an index proof for
   each read. [The loop](StrongLoop.lean) uses well-founded induction and
   evaluates the guard independently of the measure. Every active successor
   must preserve the invariant and decrease. [The call](StrongCall.lean)
   checks signed representability at return, where the exit facts are in
   scope. It uses the actual entry frame to recover the result bound and
   passes the continuation-independent proof to `Body.finish`.
4. [The audit](StrongAudit.lean) states all nine signatures separately,
   including argument order and exact slot counts. It follows the proof
   from the selected definition through local bindings to the inferred
   annotation at the incoming view and key. It checks step and return
   dependencies, sibling isolation and the three allowed Lean axioms.
   The scalar template modules are excluded from the import scope. The
   mutable contract and its execution rule are excluded from the proofs.

## Development results

All nine public examples used the first proposal. These are existing
development inputs. They add no independent transfer observations.
The earlier [template results](../../scalar-auto/README.md) and
[mutable results](../README.md) retain their own denominators.

| Function | Initial rows | Selected rank | User tokens | Emitted lines | Emitted tokens |
|---|---:|---|---:|---:|---:|
| [lower_bound](StrongLower.lean) | 1400 | hi − lo | 52 | 68 | 1099 |
| [count_equal](StrongCount.lean) | 228 | size − i | 32 | 60 | 671 |
| [below](StrongBelow.lean) | 228 | n − i | 45 | 60 | 671 |
| [after](StrongAfter.lean) | 1400 | right − left | 54 | 68 | 1114 |
| [length_only](StrongLength.lean) | 78 | n − index | 33 | 44 | 446 |
| [different_from](StrongDifferent.lean) | 228 | n − cursor | 45 | 74 | 785 |
| [close_gap](StrongGap.lean) | 108 | hi − lo | 29 | 59 | 628 |
| [classify](StrongClassify.lean) | 522 | i | 31 | 59 | 721 |
| [countdown](StrongReload.lean) | 108 | (i, j) in lexicographic order | 29 | 59 | 620 |

The [meter](../../../../verification/deterministic/scalar-cost/strong.py)
uses the project lexical counter. The nine commands cost 27 lines and 350
tokens. Each application supplies zero proof steps, lemmas, hints, invariants,
measures or slot descriptions. The full provider files cost 81 lines and
494 tokens. Emission covers layout, annotation and proof text, 551 lines
and 6,755 tokens. It excludes syntax-built definitions and internal proof
terms. The five new shared modules cost 364 lines and 4,464 tokens. The
31 reused modules cost 4,885 lines and 59,596 tokens at the original
measurement. After per-conjunct projection the same scope cost 4,905
lines and 59,762 tokens. The [current inventory](../inference.sha256)
costs 4,987 lines and 60,698 tokens. The five scalar modules now cost 4,761
tokens and the role layer costs 1,367. The [multi-input comparison](arguments/README.md#source-counts)
charges each once. The original table retains its historical candidate
counts. For example, close_gap now tries 110 rows including two initial
bounds. The independent audit
costs another 157 lines and 2,114 tokens.

[Eight controls](controls.sh) reject an incorrect count, a strict cut,
missing ordering, a flipped branch, stalled progress, a one-past subscript,
an insufficient upper bound for signed increments and an array write.
The strict cut leaves an arithmetic subgoal. The stalled case exhausts
the rank search. Neither diagnostic alone establishes a counterexample.
The changed C++ sources are translated only.

## Limits and reproduction

One integer pointer, a length and optional additional integers are
supported. The guard and initializers must identify a unique length
when other integer parameters are present. [Window and Offset](arguments/README.md)
show how to refer to two and three extra scalars in declaration order.
The body has one or more initialized integer locals, a single supported
while loop and a trailing integer return. Locals plus extra scalars
beyond the first must fit in five coordinates. This backend supports a subset of the operations in
[the parent engine](../README.md). The same search limits apply, including
128 abstract edges, 4,096 initial rows and at most four replay proposals.
Each replay has a six-million-heartbeat limit. A failure retains an open
goal or a search reason. No general completeness claim follows.

With the native CLI and base library built, the focused commands from the
repository root are

```sh
out=$(mktemp -d)/scalar
bash tests/framework/discovery/strong/verify.sh "$out"
python3 -IB verification/deterministic/scalar-cost/strong.py "$out"
```

The [driver](verify.sh) checks [source pins](sources.sha256), reads back
four native translations, checks the common object hashes while compiling
each provider and requests exactly the fifteen added modules by name for
kernel replay. Inspect `StrongLower.log` for eliminated rows, the selected
rank and the emitted Lean. The two trace options are
`trace.Theseus.discovery.search` and `trace.Theseus.discovery.emit`.
