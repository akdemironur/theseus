# What a second use of a structural view costs

**Keep the generator optional.** With the same two callers, the
[Queue description](../../../tests/framework/views/QueueDescription.lean)
adds 1,408 authored tokens over the concrete bundle and the
[Unique description](../../../tests/framework/views/Unique.lean)
adds 1,267. Neither pair reaches break-even. The generated views prove
representation equalities and reuse the existing operational proofs.
This is an interactive source comparison on public development examples.

## Reproduce from the project root

```sh
python3 -IB -W error verification/deterministic/view-cost/count.py
python3 -IB -W error verification/deterministic/view-cost/test.py
```

The reader prices [reviewed lines](sites.json) using the [span categories](../applications/costs/spans.py)
and checks the unions against the [project meter](../../../scripts/framework_measure.py).
It checks source pins, native source stamps, selected declarations, caller
roles and the [matrix](../matrix/plan.json). It does no elaboration,
replay, benchmarking or acceptance testing. Tests corrupt the ranges,
assignments, a client postcondition and input hashes in memory.

## What the linked proofs share

[Queue](../../../Theseus/Library/Queue/Link.lean) uses the same
`ClientA.caller` and `ClientB.caller` as both view fixtures. They return
0 and 20. The concrete bundle assembles individual sequential projections.
[WrappedQueue](../../../tests/framework/views/Queue.lean) installs
`Wrapped.view` through equality, reusing `Queue.certified` and projecting
the certified record to sequential rules. The description uses the same
route with generated support, a checked resource equality and a preservation
proof. Its four fields and circular borrow share one record.

[Unique](../../../Theseus/Library/Unique/Link.lean) and its description use
`Client.callerA` and `Client.callerB` with results 42 and 20. Both installations
use the original nine methods. The description supplies a receiver, optional
allocation, explicit registration and concrete method overrides. Caller B
recovers the thrown value after the transfer, reset and scope cleanup.

Every matched endpoint is `VerifiedMain` with the indicated normal result
and impossible exception post. Both consumer APIs require `Spec`. The
handwritten rows stop at individual method rules. There is no observed
unbundled client or separate wrapped Unique provider to price.

## Direct source

M counts proofs, adapters and hints. U includes M, specifications, models,
representations, invariants and domain laws. H includes all selected Lean
lines, including setup. Each row includes the provider's handwritten
methods. The last three columns count tokens through both linked clients.
Parentheses give physical lines for H.

| Route | Provider H | M | U | H |
| --- | ---: | ---: | ---: | ---: |
| Queue handwritten methods | 9,417 | — | — | — |
| Queue concrete bundle | 9,495 | 8,989 | 12,087 | 13,040 (1,027) |
| Queue wrapped bundle | 9,642 | 8,977 | 12,124 | 13,157 (1,040) |
| Queue generated | 11,000 | 8,963 | 13,495 | 14,503 (1,147) |
| Unique handwritten methods | 11,331 | — | — | — |
| Unique concrete bundle | 11,464 | 9,861 | 14,655 | 16,063 (1,301) |
| Unique generated | 12,841 | 9,954 | 15,922 | 17,396 (1,417) |

### Adding methods

The first method carries setup, initialization and common helpers. For
Queue these methods are push including full refusal, and size. For Unique
they are distinct assignment and get. Initialization includes all three
Unique constructors. These are cumulative source selections within the
provider. Each generated provider still installs its operations together.
An individual column does not establish a separately usable provider.

| H tokens | Setup and init | Mutator first | Add observer | Observer first | Add mutator |
| --- | ---: | ---: | ---: | ---: | ---: |
| Queue handwritten or concrete | 3,153 | 6,603 | 364 | 4,537 | 2,430 |
| Queue wrapped | 3,216 | 6,628 | 330 | 4,566 | 2,392 |
| Queue generated | 4,580 | 7,992 | 330 | 5,930 | 2,392 |
| Unique handwritten or concrete | 5,038 | 8,301 | 528 | 6,421 | 2,408 |
| Unique generated | 6,390 | 9,653 | 528 | 7,773 | 2,408 |

* Queue's full refusal and empty pop use 285 and 270 tokens. The full
  refusal is already in the mutator. Completing the provider adds
  successful pop and its common path, empty pop, destruction and bundle
  installation. The concrete bill adds 1,613 + 270 + 567 + 78.
  Generated adds 1,571 + 270 + 527 + 310. Wrapped uses 316 for installation.
* Unique's remaining concrete provider adds 559 for release, 503 for
  reset, 270 for their common transfer, 672 for self assignment, 498 for
  destruction and 133 for installation. Generated installation costs 158.
  The [caught path](../../../Theseus/Library/Unique/Unwind.lean) adds
  2,112 within caller B. The reported recovery subset of 3,287 includes
  reset, self assignment and this handler work. It overlaps the provider
  and client totals. Queue's boundary case has no exception handler.

### Adding clients

Each first use includes the provider, common client support in the reviewed
spans, one consumer, header checks and its link. A second use adds only new
path and line pairs. The A/B ordering is independent of the method ordering.

| H tokens | A first | Add B | B first | Add A | Shared |
| --- | ---: | ---: | ---: | ---: | ---: |
| Queue concrete | 12,749 | 291 | 12,647 | 393 | 12,356 |
| Queue wrapped | 12,858 | 299 | 12,756 | 401 | 12,457 |
| Queue generated | 14,210 | 293 | 14,108 | 395 | 13,815 |
| Unique concrete | 12,762 | 3,301 | 14,913 | 1,150 | 11,612 |
| Unique generated | 14,095 | 3,301 | 16,246 | 1,150 | 12,945 |

The selected direct union across all routes costs 15,085 for Queue and
17,494 for Unique. The files also contain separately demonstrated laws.
The wrapped projection, push, borrow and return examples cost 44, 278,
122 and 143. Unique's table, scope, cleanup, bundle, observation, transfer
and self-move proofs cost 9, 91, 167, 73, 139, 200 and 154. These prices
appear in `extra`. The linked calls use `checked` directly. The reader
does not assume that each of those examples executed inside the calls.

## Imported support and remaining uncertainty

The next table charges entire imported files once per path within the
two library directories, the Queue model, API and arithmetic modules,
`Wrapped`, `Structural` and the reached `Framework.Automatic` modules.
Direct remainder includes unused declarations in active files. Other
files include setup, client scripts and source effects whose costs are
unassigned to individual operations. The final column adds these two
to the direct H total, counting each physical line once.

| H tokens | Direct remainder | Other files | Whole scope |
| --- | ---: | ---: | ---: |
| Queue concrete | 467 | 34,209 | 47,716 |
| Queue wrapped | 1,959 | 37,387 | 52,503 |
| Queue generated | 303 | 48,448 | 63,254 |
| Unique concrete | 110 | 48,516 | 64,689 |
| Unique generated | 1,142 | 57,646 | 76,184 |

The two concrete module scopes cost 112,405 together. Generated Queue
first adds 67,054 for Unique. Generated Unique first adds 54,124 for
Queue. Both orders cost 130,308 after counting the same 9,130 tokens in
`Structural` and `Automatic` once. `Wrapped` contributes 3,178 for Queue.
These overlaps measure source reuse only. No approval for a common
infrastructure deduction follows.

Queue and Unique use 464 and 383 C++ tokens and 25,113 and 17,587 generated
translation tokens. The separate whole witness files cost 936 Lean tokens,
the concrete result files 337, the selected audit files 2,971 and the
matching and refinement engines 7,626. The reader records omitted imports,
including core logic, and exposes unresolved support in `modules`. Further
transitive code, tooling, build effort, timing and isolated consumer checks
remain outside this estimate. The selected spans are a review of source
roles. They include existing handwritten syntax and legacy caller machinery.
They establish no complete M or U ledger or automatic client classification.

## Other comparisons at different endpoints

[Matching](../matching/README.md) compares extraction and refinement on
pop or assignment. Its selected local and adapter spans give Queue A/B
totals of 1,604, 1,596, 2,460 and 2,452 for direct, matcher, adapter and
both. Either additional client costs 119. Unique B/C uses `Complete` at
20 and 47 with totals 1,412, 1,397, 2,511 and 2,496. Adding B costs 65
and adding C costs 85. The other methods and imports remain outside this
local comparison. These are separate choices from structural derivation.

[Accumulator substitution](../pair/substitution-cost/README.md) uses
a distinct contract and two unchanged consumers. The reader reuses the
reviewed assignments for both linked results and isolates the execution
and indexed `Get` proofs after shared field, setup and ownership support.

| Provider | Get tokens | Constructor slots | Both clients U | Additional U after A |
| --- | ---: | ---: | ---: | ---: |
| A current value | 272 | 4 | 9,949 | — |
| C countdown | 304 | 4 | 10,960 | 3,394 |
| D two fields | 511 | 5 | 12,886 | 7,559 |

Only C matches A's constructor allowance. The Get method costs one slot
for all three. D's direct span includes the evaluation of both fields.
The whole client prices include links, adequacy and witnesses under the
substitution policy and must stay separate from Queue and Unique.

## Reading the assignments

Each entry in [sites.json](sites.json) gives an inclusive end line, mask,
primary category and site. The first line is one after the preceding end.
`@` selects a fixture under `tests/framework/views`. Other names select
the corresponding library directory. `h b w g` denote handwritten methods,
concrete bundle, wrapped bundle and generated view. `*` applies to every
route for the family. `x` keeps a separate charge. `S C R M I L P T H Z`
mean setup, specification, representation, model, invariant, domain,
proof, adapter, hint and audit. A theorem used solely as an implementation
helper carries its statement with its proof. A public predicate or client
statement gets its own category where lines separate it. The output
includes every site's counts and each order's overlap and union.
