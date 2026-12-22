# How much order does a ledger need?

The client chooses an observation. The same committed operations suffice
for a completed ledger, yet can leave a worker owing a reply at a live
cut. This experiment fixes the two scripts, deterministic model and
initial output cells. It uses the existing two-worker scheduler.

| Observation | Data supplied in addition to those inputs | Guarantee |
|---|---|---|
| [Public event log](protocol-comparison.md) | Worker for every event | Exact calls, commitments and replies |
| [Completed ledger](../../tests/framework/protocol/ProtocolCommits.lean) | Worker for each commitment, in order | Final workers, abstract state and all records |
| [Live ledger](../../tests/framework/protocol/ProtocolLive.lean) | Same commitment sequence and one of three stages for each worker | Current workers, abstract state and all records on any legal prefix |
| [FIFO result](../../tests/framework/protocol/ProtocolCommitCases.lean) | Last committing worker after checking both quotas | Queue length at normal return |

## Which records are recovered?

On a commitment, the fold pops just that worker's script, applies the
model with its previous output, increments the local sequence and writes
the answer. The [proof](../../tests/framework/protocol/ProtocolCommits.lean)
first projects every legal extension. In the projection a waiting call
has yet to consume its operation and an owed reply has already advanced
the worker. `price` proves the exact commitment charge even at such a cut.
At completion the projection equals the actual ledger. Conversely, every
worker word satisfying the script quotas has a serial witness. The
[links](../../tests/framework/protocol/ProtocolCommitLink.lean) lift that
equivalence to real paths for the scalar and FIFO. The FIFO theorem
`queuePath` gives race freedom, four commits, six charged slots and the
normal result on the very same path.

The [record count](../../tests/framework/protocol/ProtocolCommitRecords.lean)
uses the same two public histories and seven fields per completed record
as the [prefix comparison](protocol-comparison.md). It proves the precise
domain of the recovered map. The input supplies the worker. The fold
recovers sequence, operation, old output, answer, stored output and
returned flag. That gives 12 of 14 fields for the scalar and 24 of 28
for the queue, or **36 of 42**. The failed pop keeps 123. This counts
logical fields, excluding scripts, physical proofs, witness histories
and encoding overhead. Reconstructing the full event log still infers
60 of 78 items. Two legal paths can reverse the replies without changing
one field of the final ledger.

## Nine distinguishable live cuts

The [general inverse](../../tests/framework/protocol/ProtocolLive.lean)
leaves an idle worker alone. For a waiting worker it restores the call
from the next operation and old output. For an owed reply it finds the
saved answer, restores the sequence and clears the returned flag.
`liveStep` works from any correct initial boundary and checked extension.
It gives no authority to replace a history prefix in a physical proof.

[Nine paths](../../tests/framework/protocol/ProtocolLiveCuts.lean) start
with the same two commits. Worker true pops an empty queue and worker
false pushes 10. Independently for each worker, stop before its first
reply, return the answer, or also issue its second call. Each choice
is reachable. The keys at sequences zero and one distinguish all nine
combinations using only the stored records. The theorem `necessary` lets
an encoder read the entire log. Any decoder seeing only the committing
workers and that extra code needs at least nine possible codes to recover
the index on every reachable prefix. The theorem `enough` achieves nine.
This is a tight alphabet size for this FIFO and this observation. The
bound excludes any additional inputs such as a supplied event count.
A successful decode alone does not establish reachability.

## Focused check

Use the absolute object directories from the [realization check](protocol-realize.md).
Here `links` contains its eight modules. The other three prerequisites
are unchanged. Use Bash from the repository root.

~~~bash
set -eu
unset LEAN_PATH LEAN_SRC_PATH
export LEAN_NUM_THREADS=1
mkdir "$out"
export LEAN_PATH="$out:$links:$frame:$projection:$(lake env printenv LEAN_PATH):$protocol"
export PATH="$(lean --print-prefix)/bin:$PATH"
src=tests/framework/protocol
modules=(ProtocolCommits ProtocolCommitLink ProtocolCommitCases ProtocolCommitRecords
         ProtocolLive ProtocolLiveCuts ProtocolCommitAudit)
for m in "${modules[@]}"; do
  lean -j1 -DElab.async=false -R "$src" -o "$out/$m.olean" "$src/$m.lean"
done
leanchecker -v "${modules[@]}"
python3 -IB verification/deterministic/protocol_costs.py
~~~

All seven modules replayed by name and 34 assumption reports used only
standard Lean assumptions. The [audit](../../tests/framework/protocol/ProtocolCommitAudit.lean)
checks the generic rules independently of both programs. It requires
the paths for necessity and excludes the sufficiency proof and decoder
from that argument. The pinned inventory adds 428 lines and 4,536 tokens
for the generic projection and inverse, 144 lines and 1,808 tokens for
links and field counts, and 296 lines and 3,462 tokens for examples,
limits and audit. These are additional development costs.
