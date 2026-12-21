# Inference within the two-worker protocol

The scheduler, trusted wrappers, single mutex, operation contracts and
legal histories are unchanged. There is no fairness premise. The
generated facts are consequences of accepted traces. Operation results,
resource layouts and prices are supplied independently.

## Prefixes and identity

`ProtocolCounters` enumerates 252 unit-coefficient rows of the form
`x − y − z` over distinct positions with a fixed ordering of the last
two. Four survive the initial and update equations. `Law.sound`
proves an accepted row for all traces by induction.

| Quantity | Exact balance |
|---|---|
| Calls | Commitments plus workers waiting |
| Commitments | Returns plus workers owing replies |
| Returns | Sum of the two workers' sequence numbers |
| Initial script length | Commitments plus work still due |

Each worker starts at zero. A waiting operation is still due.
`ProtocolReplay` and `ProtocolIdentity` follow the actual call,
commit and response, keyed by worker and sequence. The extension proof
recovers the old output, operation, committed answer and matching
return across arbitrary legal intervening events. The boundary includes
the workers' control states. A suffix for a different boundary cannot
be spliced into a prefix with the same aggregate counts.

## Machine connection

`ProtocolLoan` keeps the old abstract current while the protected
operation owns the resource. The sealed future records its exact
result. Unlock publishes after checking the observation. `ProtocolStep`
handles each tick. `ProtocolSafety` applies that invariant to paths
and the concurrent weakest precondition. The clients consume public
operation contracts. Concrete providers appear at the links.
Reachability witnesses remain outside the universal proofs.

Charges occur at commitment. The scalar price is zero. FIFO push costs
two slots and pop one, including a failed pop. The existing reservation
bound is separate. `ProtocolTotals` and `ProtocolPaths` prove that
every completed scalar path has two commitments at zero cost. Every
completed FIFO path has four at total cost six. The proofs preserve
race freedom, scheduler choices and the existing final promises.
Controls include waiting, failed operations, duplicates, swapped
answers, altered outputs, lock exclusion, suffix mismatches and the
outside resource.

## Local comparison

| Counter proof | Expanded root body | Reachable declarations in scope | Expanded scoped values |
|---|---:|---:|---:|
| Explicit | 84549 | 19 | 86983 |
| Generated | 71 | 88 | 718987 |

`ProtocolMeasure` counts the root and reachable values in the counter
namespace once per declaration. The new step rule has 71340 body
occurrences and the existing step 67691. The short generated application
has a larger total proof footprint here. Keep the explicit route as
default. These occurrence counts do not measure time or peak memory.

## Focused reproduction

With existing application imports and the audit helpers through
`tests.framework.AuditParts`, compile stems beginning with `Protocol`
in this order. Use `lake env lean -j1`, explicit module-relative outputs
on `LEAN_PATH` and `lake env leanchecker -v` on the 18 module names.

1. `Theseus/Framework` under `-R .` with suffixes
   `Counters Replay Identity Charge Loan Step Safety Totals`.
2. Under `-R tests/framework/protocol` with suffixes
   `Open Link Examples Controls Witness Paths Compare Deps Measure Closure`.
