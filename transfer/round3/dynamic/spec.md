# Gauge

## Selection and provenance

Gauge is the first qualifying dynamically owned candidate selected after
the [third freeze](../../../docs/FrameworkSnapshots.md#third-snapshot) at `6b9d881`. The
header, both native callers and the oracle were written for this trial,
outside the examples tree. This is a self-authored transfer exercise.
The author knew the development corpus, both earlier transfer rounds,
the public class API and the existing proofs. The two-bank design was
chosen with the published storage and scoped allocation rules in mind.
The inputs and predictions precede translation, execution and proof
attempts on Gauge.

These files use no external library or third-party source. The Lean
contract follows the repository's public class format and adapts the
pair of optional nodes and member accounting from Lag. No upstream
license, external release or separate license grant is claimed. Any
provider proofs adapted from earlier Theseus work must be charged in
the new plan.

## Behavior and differences from earlier libraries

Gauge records the last accepted reading in each of two ranges. The
ranges own independently allocated integers. The initial state has no
readings. The mathematical state is a pair in low, high order. Each
component is absent or a pair of an allocation identity and a payload.
The low range is 1 through 49. The high range is 50 through 2147483647.
Every signed 32-bit input is admitted. A reading of zero or less is
rejected without changing either identity, payload or disposal right.

A positive mark acquires one fresh integer initialized with the reading
while all earlier live integers remain live. It retires only the previous
integer in the same range, when present. The selected member receives
the fresh pointer, and the local pointer expires. Even repeated equal
readings in one range require distinct identities. Either component can
be the only live one. When both are live they must have distinct
identities, and either can be older. The query reports whether the
history contains a reading from **each** range. It tests the high member
only when the low member is present.

Lag always shifts a suffix of samples. Echo can cancel adjacent equal
samples and reuse a pointee in place. Ticket and Deposit each manage
one holding. BandLatch also classifies submissions by range, but uses
two fixed array cells and a priority override. Gauge requires a
different lifetime argument for each independently replaceable bank,
including preservation of the untouched allocation in both age orders.
A rejected reading creates no tentative allocation. The destructor
visits low then high regardless of acquisition order.

## Complete interface

`Contract.lean` exposes `Transfer.Dynamic.shape`, `mark` and `covered`.
These are predicted source keys for the ordinary C++20 import.

| Operation | Key | Result | New slots |
|---|---|---|---:|
| Default constructor | `_ZN5GaugeC1Ev` | Two null members | 4 |
| `void mark(int)` | `_ZN5Gauge4markEi` | Unit on acceptance and rejection | 4 accepted, 2 rejected |
| `bool covered() const` | `_ZNK5Gauge7coveredEv` | Both readings present, state unchanged | 1 |
| Destructor | `_ZN5GaugeD1Ev` | Release remaining integers and retire the object | 1 |

The receiver owns its automatic root and both pointer members. A
present member points to the start of its own live scalar integer
with exclusive disposal rights. Each absent member is null. All
objects and other framed resources have disjoint footprints. Operations
preserve unrelated storage and ownership. Copy operations are deleted,
there are no move operations, and clients cannot access member pointers.

Assume the single-threaded successful-allocation profile, live receivers
and sufficient room. All calls then complete normally, without protocol
events or exceptions. No claim covers allocator exhaustion. The scalar
deletes receive a live matching allocation or null. Reads of pointers
during the query have no side effects, and call operands do not conflict.
The results and charges must hold for every admitted evaluation order.
Allocation events are separate observations.

## Finite composition and cleanup

Let n be the next append-only slot at the start of an operation.
Construction reserves n for the root, n + 1 and n + 2 for the members
and n + 3 for the temporary receiver. Each mark reserves a receiver
and a signed argument. A positive mark uses an additional local pointer
at n + 2 and an integer at n + 3. Only the new integer survives the
call among these four slots. The query and destructor each reserve
only a temporary receiver. Retiring storage never restores slot credit.

For any finite sequence with C declarations, P positive marks, R
rejected marks, Q evaluated queries and D destructions, require
n + 4C + 4P + 2R + Q + D ≤ 2³¹ from the initial n. Include all pending
destructors and any other caller storage separately. At every prefix
each live receiver retains exactly the most recent positive mark in
each represented range. On scope exit destroy receivers in reverse
construction order and release every remaining owned integer once.
Every normal return from a closed caller leaves no Gauge allocation
live.

## Independent predictions

`oracle.py` groups accepted readings by receiver and range, numbering
acquisitions globally from zero. Consecutive entries of each group
determine replacement times. The final entry of each group determines
destruction. These ordinals are separate from concrete block numbers.
The oracle reads neither C++ nor Lean files. `sample(values)` supplies
the final query result and lifetime inventory including destruction for
a single receiver. `predict(filename)` accounts for the actual guards,
declarations, early returns and cleanup in each fixed caller.

| Caller | Queries reached | Normal result | Other exits | Total charge |
|---|---|---:|---|---:|
| `dynamic_a.cpp` | false, true | 68 | 23, 24 | 17 |
| `dynamic_b.cpp` | false, true, false | 109 | 37, 47 | 33 |

The first caller installs high 50, rejects zero, then recovers coverage
with low 49. The holdings just before cleanup are low (1, 49) and high
(0, 50). Acquire 0, acquire 1, release 1, release 0.

The second caller observes a low singleton before constructing a peer.
It replaces the peer's high mark and renews the original low mark with
the same value. The last guard reaches both receivers. Bridge retains
low (4, 13) and high (2, 65). Remote retains only high (3, 88). Acquire
0, acquire 1, acquire 2, acquire 3, release 1, acquire 4, release 0,
release 3, release 4, release 2. The last three releases occur during
cleanup. The observed booleans alone do not establish identity or
release order.
