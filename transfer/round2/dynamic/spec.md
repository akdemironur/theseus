# Echo

## Selection

This is the first dynamic candidate selected after the
[second freeze](../../../docs/FrameworkSnapshots.md#second-snapshot), recorded at
`df32bcf`. The header and two callers were written for this evaluation,
outside the examples tree. The author knew the existing development
examples, public class interface and first transfer round. The choice,
specification, source and oracle precede any translation, execution or
proof attempt on Echo.

Echo recognizes adjacent equal samples. Each unmatched run owns one
dynamically allocated integer. A new, different sample changes that
integer **in place**, retaining its identity and disposal right. An
equal sample consumes the pair and ends the allocation. The next run
starts with a fresh allocation, even for the same value. For example,
three copies of a value leave the third pending.

The novelty is the mutation policy. Lag always acquired a new node and
shifted its pointer pair. Ticket chose allocation, cancellation or
preservation from the incoming sign. Deposit acquires even for a rejected
proposal. Echo inspects the live payload to determine whether to write it
or release the allocation. Correctness requires a guarded dereference, an
identity-preserving dynamic store and a proof that the **updated** value
controls the next cancellation. No interior pointer escapes. Neither
copying nor assignment of the owner is available.

## Model and operation obligations

`Contract.lean` declares `Transfer.Dynamic.shape`, `record` and `waiting`.
Expected source keys must be checked against the actual imported definitions.

| Public operation | Expected key | Normal result |
|---|---|---|
| `Echo()` | `_ZN4EchoC1Ev` | Empty object |
| `void record(int)` | `_ZN4Echo6recordEi` | Unit |
| `bool waiting() const` | `_ZNK4Echo7waitingEv` | True exactly when a sample is pending |
| `~Echo()` | `_ZN4EchoD1Ev` | Release the pending integer if present, retire the member and object |

Each receiver owns a live record and its private pointer member
`pending`. An empty state has a null member. A pending state `(j,v)`
owns, in addition, the unique live single-integer allocation at the
start of block `j`, with value `v` and exclusive disposal permission.
The member points to that integer. States of different receivers are
disjoint even if their values coincide. The query preserves all state.

The domain includes all signed 32-bit sample values. The input and
stored value may be zero, negative or at a signed endpoint. There is no
arithmetic on samples. A failed equality test keeps the run pending with
the new value. No request is rejected. Under the successful single
allocation profile all operations complete normally without exceptions
or protocol events. Allocation failure lies outside this profile.
Dereferences occur only on the non-null branch before deletion. No path
reads a released integer.

## Exact append-only charges

For a call beginning with next free block `n`, charge `k` requires
`n + k ≤ 2^31`. The next call begins at `n + k`. Retiring a slot
does not refund it.

| Transition | Charge | Result and storage |
|---|---:|---|
| Construction | 3 | Root at `n`, member at `n + 1`, temporary receiver at `n + 2` |
| Empty, record `x` | 4 | Receiver, parameter and local pointer expire. New pending state `(n + 3,x)` |
| Pending `(j,v)`, record `x = v` | 2 | Receiver and parameter expire. Release `j` and clear the member |
| Pending `(j,v)`, record `x ≠ v` | 2 | Receiver and parameter expire. Keep `j`, update to `(j,x)` |
| Observation | 1 | Temporary receiver expires |
| Destruction | 1 | Temporary receiver expires. Release any remaining integer once and retire object storage |

Every admitted evaluation order must preserve unrelated memory and
ownership. For any legal finite sequence, sum charges over actual calls,
including each query reached by short-circuit evaluation. Add one for
each scalar local. Scope exit destroys objects in reverse construction
order. Generated and fixed callers use automatic receivers and supply
no owning pointers.

## Independent predictions

`oracle.py` splits each receiver's input history into disjoint intervals,
ending an interval at the first adjacent equality. It orders the
intervals across receivers by their first sample. Each starts one
allocation, numbered from zero globally. Its end releases that allocation.
Any unfinished interval releases its node on scope exit. These ordinals
are independent of concrete memory slot numbers. The oracle reads no C++
source, proof text or observations.

| Caller | Reached queries | Return | Other exits | Total charge |
|---|---|---:|---|---:|
| `dynamic_a.cpp` | false, true | 73 | 11, 16 | 18 |
| `dynamic_b.cpp` | true, true | 94 | 35 | 23 |

The first caller records 9, then 4, then 4. The matching pair releases
allocation 0. Recording zero starts a new run with allocation 1, released
at the guarded return. The second caller creates two receivers with
equal samples. The original goes through 3 back to 11, keeping allocation
0. The mirror retains allocation 1. Both remain pending through the
short-circuit test. The reward local survives until the return reads it.
Cleanup releases 1 before 0.
