# Recovering events from a sequence of worker choices

[The protocol](protocol.md) uses two workers, fixed scripts and outputs,
the supplied operation model and one mutex. At an observable event, the
worker's control state determines whether it must call, commit or return.
For a worker waiting at commitment the model determines the answer and
the new output. For a returning worker the previous answer is already
saved. An idle worker with an empty script cannot issue another event.

[Schedule.emit and decode](../../Theseus/Framework/ProtocolSchedule.lean)
only take the model, a boundary and one worker bit per public event.
`allowed` and `emits` prove both directions for each event. `recover` and
`sound` lift this to arbitrary legal extensions, so a cut with pending work
requires the entire boundary. `accepts` produces the actual trace, identity
ledger, counter equations, worker states and replay equality from the
initial state. `unique` proves that legal histories with the same worker
projection agree on every event, final worker state and abstract value.

This projection forgets internal scheduler ticks. It cannot select a
reachable schedule on its own. The [public client](../../tests/framework/protocol/ProtocolCompressed.lean)
derives the round trip from `Verified.adequacy` for **every** finished path.
The [two links](../../tests/framework/protocol/ProtocolCompressedAudit.lean)
combine this result with independent path witnesses and exact bills in
each protected proof arm. A stale sequence number under the same choices
and an extra event from an exhausted worker both fail.
[The converse](protocol-realize.md) adds a priced plan and teardown proof
to construct normal executions for all complete projections.

## What is inferred

Count one item for the event constructor and one per top-level argument.
The three events for a completed operation occupy 5, 4 and 4 items.
Each operation or reply counts as a single item even when structured.
`Compressed.fraction` proves the exact totals for any closed trace using
the four original balances. Each worker identity is input.

| Linked path | Completed operations | Event items | Supplied worker IDs | Reconstructed items | Final answer | Charged slots |
|---|---:|---:|---:|---:|---:|---:|
| Protected scalar | 2 | 26 | 6 | 20 | 2 | 0 |
| Capacity-one FIFO | 4 | 52 | 12 | 40 | 1 | 6 |
| Both paths | 6 | 78 | 18 | 60 | | |

The event reconstruction fraction is **60/78**. The ordinary model,
scripts, initial outputs and worker choices are fixed. This denominator
excludes the state representation, prices, method proofs, physical paths
and hidden ticks. It measures fields, with no weighting for encoded size.

There are two other, separate measurements.

* Given the **full log** as input, the [prefix comparison](../../tests/framework/protocol/ProtocolPrefixCompare.lean)
  has six distinct completed identities. The log gives the worker, sequence,
  operation, old output and answer. The model and return processing supply
  the saved output and returned flag. That is **12/42** reconstructed
  record fields. Explicit evidence gives all 18 event transitions, two
  tables per case and the cursor and growth proofs. Generic inference
  discharges **18/18** event transitions without per-event proofs.
  The cuts after events 3 and 8 retain pending replies. On the FIFO cut
  the failed pop keeps 123 and the peer holds 10. The price advances
  from 3 to 4 at commit, stays 4 at return, and finishes at 6.
* [ProtectedCompare](../../tests/framework/protocol/ProtocolProtectedCompare.lean)
  takes the same supplied `Verified`, `Priced` and reserve inequality.
  Both arms require all three. The launch invariant uses handwritten
  counter induction at the history boundary. The generated invariant
  carries an indexed ledger and priced sealed future through each
  `Tick`. Both rely on checked split and recombination, the actual
  observation at release, race freedom, and manually proved lock rules.
  [The guards](../../tests/framework/protocol/ProtocolProtectedAudit.lean)
  require different invariant proofs in each arm and keep witnesses
  outside the universal proofs. The check retains arbitrary external
  assertions and every path prefix without a fairness premise.

## Costs and tradeoffs

[The lexical inventory](protocol_costs.py) partitions the three compared
files by physical line and counts shared work once. Each price includes
the statement and proof. The explicit prefix alone uses `Steps.extension`
to assemble its report, so its 45 tokens are charged there. The schedule
application uses the same lemma separately. Protected prices exclude
the counter comparison already charged in the first row.

| Compared declarations | Explicit | Inferred or generated | Common | Axiom reports in source |
|---|---:|---:|---:|---:|
| Counter equations | 468 | 21 | 66 | 8 |
| Identity and split prefix | 2,919 | 170 | 784 | 28 |
| Protected resource certificates | 361 | 187 | 805 | 48 |

The prefix difference includes 936 versus 18 tokens at the scalar site,
1,495 versus 18 at FIFO and 488 versus 134 in the reusable proof.
Both sides import the support files. Whole-file support costs are 1,637
for counter inference, 5,084 for replay and identity including returns,
and 6,002 for protection and pricing. The worker projection adds 1,346,
with 2,336 for its use and audit. Open clients and their links cost
1,870. The earlier inventory of 91 files counts 105,555 tokens, including
10,961 of generated translation and 534 of C++ input. The pinned inventory
now adds 4,528 tokens for the three release-frame modules and 11,404 for
the eight realization modules. The [commit and live observations](protocol-commits.md)
add 9,806 tokens in seven modules. The 109 files total 131,293 tokens. It excludes
unlisted sequential implementations and core dependencies.

[The prefix audit](../../tests/framework/protocol/ProtocolPrefixAudit.lean)
counts expanded expression nodes once per reachable declaration in
`ProtocolPrefixCompare`, `ProtocolReplay` and `ProtocolIdentity`.
The explicit pair uses 4,932,671 nodes against 236,592 for inference.
The scalar alone goes from 177,671 to 236,069. Keep both alternatives.
Neither the lexical counts nor expression sizes measure elapsed savings.

## Focused commands

From the checkout use the [protocol](protocol.md) and
[equal-reply](equal-returns.md) prerequisites, their flat object roots
`protocol` and `equal` and a new external directory `out`. The protocol
root includes the audit helpers. Use the same pinned Lean installation.

```sh
set -eu
python3 -I -B verification/deterministic/protocol_costs.py
export LEAN_NUM_THREADS=1
f=Theseus/Framework/ProtocolSchedule
lake env lean -j1 -o ".lake/build/lib/lean/$f.olean" "$f.lean"
mkdir "$out"
export LEAN_PATH="$out:$equal:$protocol"
src=tests/framework/protocol
set -- ProtocolPrefixCompare ProtocolPrefixAudit ProtocolProtectedCompare \
  ProtocolProtectedAudit ProtocolCompressed ProtocolCompressedAudit
for m in "$@"
do
  lake env lean -j1 -R "$src" -o "$out/$m.olean" "$src/$m.lean"
done
lake env leanchecker -v Theseus.Framework.ProtocolSchedule "$@"
```

The focused check gave 50 named axiom reports and seven module
acknowledgements. The six diagnostic rows from `ProtocolPrefixAudit`
are separate from these reports.
