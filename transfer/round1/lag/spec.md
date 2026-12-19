# Lag

This is a self-authored first selection for dynamic ownership after the
framework v1 freeze at `f28396a`. The two callers and the header were
written for this round. No earlier implementation is embedded. A sample
window has two independent owning edges. Unlike the development list, it
has no links between nodes and no recursive cleanup. Unlike the single
owner, an update preserves a previous allocation while retiring another.
At capacity the two member pointers change in one operation, even if the
supplied integer equals the previous value.

## Interface and model

The public model is a pair of optional samples, oldest then latest. Each
sample carries its allocation identity and a signed 32-bit integer. Use
the following states for every prefix of any finite legal history.

* At length zero both positions are empty.
* At length one only latest is occupied.
* At length two or more the window holds the final two samples in input
  order. In the append-only model the older identity is strictly smaller.
  The two live identities must be distinct, even for equal values.

`Transfer.Lag.legal` describes this domain. A realization must give each
occupied position an exclusive live dynamically allocated integer with
exactly that value. The record and both pointer members remain live and
separate from the two possible dynamic allocations. Empty positions use
null. The footprint is disjoint from every other live object.

* Default construction makes the window empty. Copying is deleted.
* `sample(x)` accepts every signed 32-bit integer. With sufficient space,
  it allocates a fresh integer containing x, retires the previous oldest
  if present, transfers the exact previous latest identity and value to
  oldest and retains the new integer as latest. It returns void. Eviction
  is implicit, including for two successive equal values.
* `ready()` preserves the state and returns whether at least two samples
  have been accepted. False is an ordinary boundary result.
* Destruction deletes each occupied allocation exactly once, ends both
  members and the record, and leaves no owned resources. The public calls
  preserve other objects, unrelated values and their ownership. Cleanup
  must hold on every return path.

## Named transitions and resources

The public contract uses `Transfer.Lag.shape`, `sample` and `ready`.
The following keys and charges are predictions before import.

| Operation | C++ key | Fresh slots | Accounting |
| --- | --- | ---: | --- |
| Default construction | `_ZN3LagC1Ev` | 4 | root, oldest member, latest member, receiver |
| Sample | `_ZN3Lag6sampleEi` | 4 | receiver, integer parameter, local pointer, new integer |
| Readiness | `_ZNK3Lag5readyEv` | 1 | receiver |
| Destruction | `_ZN3LagD1Ev` | 1 | receiver |

At construction root r the two member slots are r+1 and r+2. For an
incoming fresh index n the next sample uses identity n+3. Allocation
identities track modeled lifetimes, independent of native address reuse.
During a full-window update there can be three live dynamic integers
before eviction. Only two survive the method. No released slot can be
reused in the model.

For s samples and q queries, including construction and destruction, the
incoming fresh index plus 5 + 4s + q must be at most 2^31. Count other
objects and locals separately. At each prefix leave enough room for
the operations and destructors still owed. The symbolic domain includes
all legal action orders with those resources, without a fixed trace length.
The call interface uses an integer literal and a live mutable receiver,
with a const observation. The proof scope is successful allocation. A
native allocation failure lies outside this resource assumption. Allocation
precedes all writes to the members, so a throwing allocation would leave
the old window untouched. There is no promise of progress under exhaustion.

## Predictions and eligibility

`oracle.py` uses the length of the accepted prefix for readiness and takes
the last two entries of an enumerated history for the ownership prediction.
Its one-based ordinals require no stack, block or pointer representation.
The result is the exact normal integer returned by main. No exceptional
exit, undefined execution or live allocation after return is permitted
under the stated assumptions.

| Program | Readiness in order | Surviving ordinal and value pairs before destruction | Allowed | Reject | Fresh slots including cleanup |
| --- | --- | --- | ---: | ---: | ---: |
| `lag_a.cpp` | false, false | (1, 14) | 17 | 2 | 11 |
| `lag_b.cpp` | true, true | (2, 4), (3, 4) | 23 | 5 | 20 |

The first caller checks the empty and singleton boundaries. The second
preserves an earlier independent integer through three writes, checks
the exact threshold, evicts (1, 9), observes again and returns the
independent integer. Its extra scalar costs one fresh slot. The return
values are the observable native predictions. Identities, contents and
reclamation are additional proof obligations and cannot be inferred
from the return values.

Both programs use signed nonnegative literals in range. They are
single-threaded. Call arguments and receiver selection have no conflicting
side effects, and the order of evaluating them cannot affect the result.
All members are initialized before calls. Successful allocation precedes
the deletion, pointer transfer and final assignment in separate full
expressions. The overwritten pointer to the retired sample is never read.
Only live scalar allocations or null undergo scalar delete. There are no
aliases visible to callers and no concurrent mutation. Every return
leaves the local scope and runs cleanup.
