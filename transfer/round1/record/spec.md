# Previous record high

This is the first self-authored array candidate following the Theseus v1
freeze recorded at `3b288d5`. Its header, callers and oracle were written
for this round outside the examples tree. The author had seen the development
libraries and public class rules. This is an informed transfer exercise.
All predictions below precede import, compilation and proof attempts.

## Contract

A RecordPair remembers two consecutive strict record highs. Each new object
starts with the baseline 0 in both positions. For its finite history H of
signed 32-bit int offers, take L to be the maximum of the sequence [0] ++ H.
Take P to be the maximum strictly before the **first** position attaining L
in this sequence, or 0 for an empty prefix. This defines the independent
whole-history oracle in `oracle.py`. A tie leaves the first position intact.
A late value below the leader cannot displace the previous record, even
when it exceeds P. Only the order of offers to this particular lifetime
matters. In a stream shared between objects, use a distinct tag per lifetime.

The symbolic model in `Contract.lean` is (L, P). Its reachable domain is
(0, 0) together with every pair satisfying 0 ≤ P < L ≤ 2147483647. The
public constructor creates (0, 0). For any x in [-2147483648, 2147483647],
`offer(x)` returns void. It updates to (x, L) if x > L and otherwise leaves
both values unchanged. Refusal is a normal return and subsequent calls
remain legal. `prior() const` returns P with no change. No arithmetic on
offered values or sentinel outside the int range is needed. The declared
destructor releases the complete object. Copy construction and assignment
are deleted, and no move operations are provided.

The open source operations use the default declaration, a call on a named
receiver with an int literal, and the const observation on a named
receiver, as in the frozen Class interface. The mathematical domain covers
all fitting x. The selected clients use nonnegative literals. No claim
about arbitrary argument expression syntax follows from these forms.

## Identity and finite resources

The representation uses a fixed two-element int array with the leader at
index 0 and the prior record at index 1. It has no head, length, wraparound,
insertion frontier or external backing store. The only write branch first
copies an existing array element and then overwrites its source. The
boundary is a strict value comparison. This differs from both circular
container layouts and their capacity policies.

A declaration at block count n binds its identifier to a fresh automatic
record at (n, 0). Its single member block at n + 1 holds both cells at
indices 0 and 1, with the member at byte offset 0. The root and this member
form the exclusive footprint for the live object. The active receiver must
resolve to that root. Calls preserve its identity, bindings and unrelated
blocks. Distinct live objects have disjoint footprints. End of scope destroys
objects in reverse declaration order. Each destructor retires its root and
member and preserves unrelated blocks. No operation requests dynamic storage,
exposes an alias, emits an external effect or permits an exceptional result.

The following predictions count new entries in the modeled allocation
table, including retired temporaries. Retired entries do not reduce the
table length.

| Public operation | Source key | Charge | Allocation details |
| --- | --- | ---: | --- |
| Default construction | `_ZN10RecordPairC1Ev` | 3 | Root, member block, receiver |
| Offer, either branch | `_ZN10RecordPair5offerEi` | 2 | Receiver and int parameter |
| Prior | `_ZNK10RecordPair5priorEv` | 1 | Receiver |
| Destruction | `_ZN10RecordPairD1Ev` | 1 | Receiver |

Each call retires its parameters before returning. For any finite legal
composition from block count n with C constructions, U offers, Q queries
and D destructions, require n + 3C + 2U + Q + D ≤ 2^31, including all
pending cleanups in the budget and adding any charges from other code.
Require ordinary runtime scopes, the null slot, valid live receivers,
disjoint resources and consistent lexical cleanup order throughout.
The model promises no behavior for a call after destruction or outside
these resource premises. For the closed callers n starts at 1. After the
result is captured and lexical cleanup finishes no allocations remain live.

## Closed predictions

| Input | Object states immediately before return | Exact answer | Specific wrong answers | Final block count |
| --- | --- | ---: | --- | ---: |
| `record_a.cpp` | scores (37, 16) | 16 | 37 for accepting the tie, 25 for keeping the second-largest distinct value | 14 |
| `record_b.cpp` | active (14, 9), nearby (61, 50) | 9 | 50 for the wrong receiver, 3 for replacing the leader on a smaller offer | 22 |

The first caller checks a tie followed by an intermediate value. The second
refuses the initial zero, establishes a record, then interleaves a second
lifetime with a lower refusal and recovery on the first. It observes the
older receiver while the younger one is still live. Only the listed exact
answer is admissible for each program. All other answers, exceptions and
faults are excluded, and each case requires a separate successful execution
witness.
