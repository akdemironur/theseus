# Equality and protocol comparisons

The [shared reader](b1_traces.py) checks a type comparison, dependency audit,
ordered assumptions and body counts for each projection. The input stops
before the controls and audit. The [projection controller](b1_projection.py)
also charges downstream evidence and the full dependency closure.

## Matched costs

Each row orders the two arms as shown. Application counts the selected positive
Lean module in comment-stripped tokens. Total includes the charged whole files,
translations and generated modules in each recipe separately. Never sum the totals
to estimate the cost of a joint installation.

| Pair | Application | Total | Body occurrences through input | With downstream imports |
|---|---:|---:|---:|---:|
| Queue, directed / congruence | 159 / 162 | 403720 / 404046 | 2326 / 243 | 6175 / 4513 |
| Reverse, directed / congruence | 180 / 190 | 403783 / 404116 | 1494 / 371 | 5343 / 4641 |
| Cell prefix, explicit / inferred | 2062 / 835 | 576697 / 575390 | 157876 / 8522 | 163844 / 14490 |
| FIFO prefix, explicit / inferred | 2709 / 923 | 577985 / 576119 | 4814482 / 8774 | 4854681 / 48973 |
| Cell protection, explicit / generated | 1116 / 940 | 574224 / 573516 | 1913131 / 14174 | 1922752 / 23795 |
| FIFO protection, explicit / generated | 1124 / 948 | 574181 / 573473 | 1915351 / 16394 | 1924000 / 25043 |

The audit traverses available value bodies in projected modules only.
It includes helpers and counts repeated subexpressions at every use.
It excludes declaration types, prebuilt imports and the audit itself.
These are expression counts. Memory use and serialized size can differ.

## Equality

[Directed proofs and replay](b1_saturate.py) keep the Queue index cast
and the IntList storage premise and permutation. Replay takes a literal
certificate. Its separate bounded search proves the chosen graph, edges,
cost and exhaustion at the lower budget. Queue uses 15 nodes, 9 classes,
6 merges and proof cost 8. Reverse uses 13 nodes, 8 classes, 5 merges
and cost 7. Directed rewriting wins on tokens in both cases. Replay uses
fewer expanded occurrences. These local equalities cover neither a whole
operation nor its clients. Controls include a cyclic endpoint, an incorrect
cast and a rewrite across an effect.

## Pending operations

[Prefix evidence](b1_prefix.py) starts with a supplied log, split, model,
validity and path proofs. Induction supplies admission and record steps for
6 of 6 cell events and 12 of 12 FIFO events. The explicit proofs supply each
pair manually. The open client takes the selected certificate. The link
connects it to actual entry, safety and race proofs. The FIFO cut retains a
failed commitment, cost 3 before commit, 4 after commit and response, and
6 at completion. The downstream charge proof uses common ledger facts.
The explicit FIFO input and link exclude the inference chain. Duplicate
identities, incompatible prefixes, incorrect results and lost failure
are separate controls. See [equal results](equal-returns.md).

## Protected resources

[Both arms](b1_protected.py) preserve the provider plan, arbitrary outer
frame, race guarantee, all paths, paid prefix and price bounds. The generated
arm derives four of four balance equations from the 252-candidate search.
The explicit arm establishes four fields by induction. Scalar exchange
costs zero, push costs two and pop costs one. Both arms retain manual
mutex, eligibility, room, model, method and release proofs. Controls cover
early publication, lost frame, wrong owner and stale payload. Downstream
witnesses reuse the original link and remain charged.

## Check the projections

```sh
python3 -IB -W error verification/deterministic/test_b1_traces.py -v
```

The seven static tests exercise generation and rejection. The focused
Lean 4.37.1 check used prepared imports, one thread, a 235 s limit and
12,500,000 KiB per child. All 46 projected modules passed elaboration
and named kernel replay across 12 slots. The reader checked 206 assumption
reports. Selected successful commands took 111.27 s including 42.64 s
for replay. An earlier audit required explicit natural-number counters
and unused binder renaming. The totals omit failed attempts and building
support. [Reviewed commands](b1_resolver.md) require the full recipes.
These observations carry no acceptance or default-selection credit.
