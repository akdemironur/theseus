# Two Phase 5 loop comparisons

For these [two source functions](../../../tests/framework/synthesis/Recurrence.hpp),
**the fixed and inferred numeric templates share the full proof of each call**.
Selecting inference adds 115 handwritten tokens over the two sites under the
block policy below. Both modules already import both implementations.
There is no measured time, kernel term size or end-to-end saving here.

## Matched source

The tables give physical lines / lexical tokens. A traversal starts after local
setup and includes the stopping guard. An invocation adds setup, publication,
return, local retirement and the indexed caller contract. Each invocation
column already includes the traversal. The last column unions the two source
sites by file and line.

| Route | Series traversal | Checksum traversal | Series invocation | Checksum invocation | Invocation union |
| --- | ---: | ---: | ---: | ---: | ---: |
| Explicit plan with [recurrence](../recurrence.md) | 207 / 2509 | 473 / 5923 | 527 / 7337 | 847 / 11581 | 1097 / 15006 |
| [Invariant deletion](../invariant.md) | 303 / 3472 | 577 / 7031 | 626 / 8308 | 952 / 12522 | 1245 / 16425 |
| [Propagation](../propagation.md) standalone | 342 / 4024 | 636 / 7776 | — | — | — |
| [Fixed Facts](../../../tests/framework/synthesis/TemplateFacts.lean) | 366 / 4195 | 660 / 7947 | 694 / 9100 | 1038 / 13512 | 1345 / 17732 |
| Inferred Facts | 372 / 4294 | 666 / 8046 | 700 / 9207 | 1044 / 13619 | 1351 / 17847 |

* `series` takes a natural at most 50000, uses the old counter at stride two,
  returns `3k² − 2k` for `k = ⌊(n+1)/2⌋` and preserves the caller's
  resource. A runtime store with a nonzero size and three spare positions is
  required. The traversal spends zero positions and the invocation three.
* `reverse_checksum` takes the live, owned chain through its head reference,
  length `n ≤ 65535`, reverses those node identities and returns
  `n(n+1)/2`. It spends `n` positions in the loop and `3+n` for the call.
  Multiplication here is mathematical. Both sites check the actual signed
  operations, sufficient room, ordinary continuation, writes and silent return.
* The first row uses explicit `Plan` fields with `Pair.Closed`. Every
  alternate plan reuses fields of that plan. `Invariant` infers the curve,
  shape where applicable and rank. Its four-step probe legality proofs cost
  111 and 122 tokens. The two runs and their replay bindings cost another 104.
  Both probes and the joint `picks` theorem are included at each site.
* `Propagation` and inferred `Facts` each quantify over deletion, branch,
  widening, conjunction and constrained enumeration. Count each generic proof
  once. The separate `Invariant` deletion uses a different vocabulary.
  The numeric routes still supply the quadratic or triangular relation and
  the chain identity. `TemplateFacts.direct` costs 72 tokens, `inferred`
  63. Inference additionally needs `PropagationCases` lines 61–70 (108
  tokens) and an extra eight tokens per final selector. Both pay for the
  common interface, positive pace, stop lemma and profiles. The generic
  traversals are instantiated through the invocation proofs.
* An independent [physical inference](../physical.md) route at these two
  judgments is unavailable. `InvariantControls.physical` specializes the
  existing call to `series(3)`. Physical support charged to every row is
  54 / 775 for scalar slots, guard and body, and 231 / 3413 for chain state,
  frame and updates. Both calls also pay for `RecurrenceActivation`.
  Removing a rank or shape in a refusal test supplies no replacement proof.

## Which proof inputs change

`P` in [the table of boundaries](count.py) counts the traversal script after
the line ending `:= by`. `lift` does the same for the indexed invocation.
`W` counts the intervening call adapter. The plan row's checksum publication
also has a separate 413-token `run` proof. Proof text excludes the statement
in this table only.

| Implementation | Series P / lift tokens | Checksum P / lift tokens | Series / checksum root module bytes |
| --- | ---: | ---: | ---: |
| Plan with recurrence | 544 / 138 | 596 / 152 | 243240 / 261512 |
| Invariant | 490 / 138 | 543 / 154 | 380688 / 399104 |
| Propagation | 414 / — | 598 / — | 343616 / 440608 |
| Both templates | 407 / 151 | 591 / 166 | 494640 / 582072 |

Bytes describe whole development `.olean` files. The plan row names the
call modules, whose traversal modules separately occupy 299008 and 238176
bytes. Other rows put the traversal in the root module. Several modules
contain both arms, local helpers or controls. The available records give no
per-declaration Expr DAG sizes. `kernelTermNodes` stays null.

[Direct induction](../../../tests/framework/synthesis/RecurrenceControls.lean)
on `pair.run` costs 186 and 175 tokens. The projections from `Closed` in
[RecurrenceCases](../../../tests/framework/synthesis/RecurrenceCases.lean)
cost 117 and 115. They require the framework induction. These have different
premises. Neither direct induction discharges a second full call. The
matched rows charge the sites and projections, signed safety and step proofs,
manual rank, ghost and slot fields, local laws and any caller adapters.
This includes concrete paths, declaration indices, strings and coordinates.

The [auxiliary experiment](../auxiliary.md) has one exact local pairing.
`AuxiliaryControls.explicitParent` with its generalized induction costs
11 / 143, versus 4 / 44 for `AuxiliaryCases.generated` including the failed
lookup check, with a common 15 / 93 context. The explicit block adds 11 / 41
of downstream file setup if included. `List.reverse_cons` solves a smaller
goal. For the split-chain client, `cpp_aux_replay 3` is a supplied recipe
at an arbitrary endpoint. The replay, laws and restoration blocks cost 46,
482 and 198 tokens. `AuxiliaryChecksum.client` uses `InvariantList.invocation`
and `restore` to expose two pieces. There is no corresponding explicit
split-client path or series client. No helper saving transfers to these calls.

## Whole modules and reproduction

The import scan follows only the [pinned files](inputs.sha256). Actual whole
module unions for each pair of roots include controls, unused declarations
and imported alternative proofs. These totals replace the narrower block
totals above. They include 8957 tokens in `JointLoop`, `Occurrence`,
`SelectionMode` and `WhileVC`. Additional imports such as `ChainAccess`,
`ConditionsLoop`, `WhileSearch`, the logic and generated modules remain
listed at the frontier.

| Roots | Examples | Engines | Selected total tokens |
| --- | ---: | ---: | ---: |
| Recurrence calls | 15329 | 4885 | 29171 |
| Invariant calls | 20035 | 11260 | 40252 |
| Propagation traversals | 13297 | 14989 | 37243 |
| Template calls, both choices | 22393 | 14989 | 46339 |

The selected synthesis engines cost 1739 / 18210 together. Recurrence costs
4885 tokens, invariant generation and replay 6375, propagation and proof
3729, and auxiliary discovery and its tactics 3221. The source header costs
28 / 133 and the included IntList header 45 / 251. The development generated
`RecurrenceSource.lean` separately costs 1232 / 12929.

Run from the repository root.

```sh
d=verification/deterministic/synthesis-cost
python3 -I -B "$d/count.py"
python3 -I -B "$d/test.py"
```

`count.py --evidence "$E"` additionally reads the original development
manifests, objects and generated file at their recorded locations. It checks
source and object hashes before reporting bytes. Unmatched entries stay
null, including `AuxiliaryControls` whose source pin differs. No proof
is run. The [meter](../../../scripts/framework_measure.py) removes comments
and counts string contents. Each reviewed block ends at the given inclusive
line. Examples include whole shared blocks such as both sites and the
six-loop profile. They can overstate the minimal dependencies of one
site. The reader compares statement text after whitespace,
binder presentation, method arguments, `start` qualification and
`Goal` expansion. This guards against source drift and leaves semantic
checking to Lean. The [tests](test.py) mutate charges, results, ownership,
methods, hint selection and spans, and price both explicit calls independently
through `effort`. This two-loop inventory gives no full M/U, first-attempt,
link, independent transfer or acceptance credit.
