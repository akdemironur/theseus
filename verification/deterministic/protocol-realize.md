# Which worker histories can run?

Every complete history accepted by the two public script models has a
race-free execution from program entry to normal return. Conversely,
every terminating execution of either program has one of those histories.
The unit counted here is a **public log** with calls, commits and replies.
Several instruction paths may have the same log.

| Linked program | Operations per worker | Events per worker | Distinct complete logs | Blocks added by the methods | Normal result |
|---|---:|---:|---:|---:|---|
| Protected scalar | 1 | 3 | 20 | 0 | 2 |
| FIFO of capacity one | 2 | 6 | 924 | 6 | Replayed queue length, 0 or 1 |

[The links](../../tests/framework/protocol/ProtocolRealize.lean) prove
`scalar`, `Queue.fifo` and `Queue.result_iff`. The result theorem for the
queue is an equivalence for a specified log **and** integer. Folding the
independent FIFO schedule with its pre-commit cursors proves that each log
determines one answer. The existing [safety links](../../tests/framework/protocol/ProtocolLink.lean)
exclude abnormal final outcomes.

## From an event projection to a path

For a fixed source, model and priced plan, `read_iff` characterizes the
[decoder](protocol-comparison.md) on every prefix. Success with a given log
is equivalent to the correct worker projection and a reachable running
pool with that log. The construction can start both workers early and defer
both joins. On a call it registers the wait. For a commit it acquires the
mutex, executes the checked method, validates the observation and releases
the mutex. A reply uses the saved value without another charge.

[Delivery.resume](../../tests/framework/protocol/ProtocolDelivery.lean)
starts a legal extension from the supplied physical cut. Both workers are
started, the mutex is free and the instruction continuation is empty.
It needs the trace, exact bill, remaining reservation and shared, local and
frame resources. This supports pending calls and undelivered replies.
A worker can still be inside the method on another path with the same
projection. The forward safety proof covers those prefixes too.

[Enumeration](../../tests/framework/protocol/ProtocolEnumeration.lean)
ties the witnesses together in `Run`. Its setup endpoint is the initial
memory of the worker path. The charged store at the end of that path is
the input to both joins and the checked teardown. The bill excludes setup
and teardown. `Closed` requires a finite all-choice segment from a reachable
teardown entry to a normal result. The two [teardown proofs](../../tests/framework/protocol/ProtocolFinish.lean)
recover ownership, retain the live store after cleanup and also derive
the residual segment from any reachable point after both joins. The proof
constructs one path per log. It makes no fairness, infinite-execution or
fixed scheduler fuel claim.

## Counting and controls

[The quota](../../tests/framework/protocol/ProtocolQuota.lean) gives each
worker three events per untouched operation plus two if waiting or one if
a reply is due. Each event consumes exactly one unit from its own worker.
Any word staying within the two quotas decodes. Equality for both workers
characterizes completion. [The shuffle enumeration](../../tests/framework/protocol/ProtocolShuffle.lean)
partitions by first worker and proves membership, absence of duplicates
and Pascal's recurrence. Projecting the decoded list of logs back to
worker words recovers that exact list. Thus the counts are the central
binomial coefficients for 6 and 12 events. The proof avoids separate
simulation of the 944 complete histories.

[Two FIFO paths](../../tests/framework/protocol/ProtocolCases.lean)
share their first eight events. Worker true fails to pop and retains 123.
Worker false inserts 10. Both replies arrive in reverse commit order.
If the next push commits first it fails, then the pop removes 10 and the
result is 0. If the pop commits first the push of 20 succeeds and the
result is 1. The second pair of replies is again reversed.
The same file rules out a wrong final answer, a stale sequence number
despite legal worker counts, and a seventh event for the second worker.

[The audit](../../tests/framework/protocol/ProtocolRealizeAudit.lean)
checks the transitive proof dependencies and all seven imported module
payloads. It excludes prior scheduler witnesses and fixed execution,
separates the generic rules from both implementation links and checks
each implementation separately. Five development mutations failed
elaboration. They withheld the outer frame, discarded an owed reply,
changed 924 to 923, reused a sequence number and changed the empty
result to 1. The first left the obligation `r.frame γ`.

## Added source cost

The [pinned meter](protocol_costs.py) counts every line of the eight new
modules, including theorem statements and controls. These are additional
proof costs. The earlier comparison of two ways to establish bookkeeping
does not charge either arm for this stronger result.

| Group | Physical lines | Lexical tokens |
|---|---:|---:|
| Generic path construction, quotas and enumeration | 661 | 7,437 |
| Teardown and program links | 199 | 2,294 |
| Examples, controls and dependency audit | 134 | 1,673 |
| Total | 994 | 11,404 |

## Focused check

`details` shows the 35 registered modules of the [development job](development/phases.md).
To check just the eight new modules, use Bash with the project toolchain and
compiled [frame](protocol-frame.md) and [projection](protocol-comparison.md)
prerequisites. Supply absolute object directories `frame`, `projection` and
`protocol`, plus an unused output path `out`. The protocol directory includes
the audit helpers. Run from the repository root.

```bash
set -eu
unset LEAN_PATH LEAN_SRC_PATH
python3 -IB verification/deterministic/development/phases.py details 10 release-frame
python3 -IB verification/deterministic/protocol_costs.py
export LEAN_NUM_THREADS=1
mkdir "$out"
export LEAN_PATH="$out:$frame:$projection:$(lake env printenv LEAN_PATH):$protocol"
export PATH="$(lean --print-prefix)/bin:$PATH"
src=tests/framework/protocol
modules=(ProtocolDelivery ProtocolQuota ProtocolShuffle ProtocolEnumeration
         ProtocolFinish ProtocolRealize ProtocolCases ProtocolRealizeAudit)
for m in "${modules[@]}"
do
  lean -j1 -DElab.async=false -R "$src" -o "$out/$m.olean" "$src/$m.lean"
done
(cd "$out" && leanchecker -v "${modules[@]}")
```

The eight new modules elaborated, the dependency audit passed and the
kernel replay acknowledged each module by name.
