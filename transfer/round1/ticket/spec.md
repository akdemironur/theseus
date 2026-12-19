# Ticket

## Selection and scope

This is the first self-authored lifetime-sensitive candidate selected
after the framework freeze at `f28396a`. The author knew the development
examples and read the public interface and storage semantics. It is
intended for an external source directory. The header, callers, mathematical
contract and oracle were written before any attempt to import, execute
or prove this candidate.

A ticket can create a new private integer, cancel it or reject a request.
On replacement the old and incoming integers must be live simultaneously
before the old one is freed. The method obtains the new allocation itself
and transfers the disposal right from a temporary local pointer into the
ticket. This extra live identity and the sign-dependent policy distinguish
the operation from resetting an owner to a caller-supplied pointer or
moving an existing owner. Callers cannot supply, borrow or extract pointers.
Both copy operations are deleted. There is no public move operation.

Use the ordinary C++20 import and the successful scalar-allocation
profile. The program is single threaded. Assume room for the stated
charges and a live, uniquely held receiver on each call. No signed
arithmetic on payloads is needed. Both comparisons are defined even at
the signed endpoints. Calls have normal completion and empty exception
and protocol effects. The allocation history is a separate observation.
The contract makes no claim about exceptions from an exhausted allocator.

## Public interface

The three definitions in `Contract.lean` are
`Transfer.Ticket.shape`, `Transfer.Ticket.exchange` and
`Transfer.Ticket.vacant`. The expected record name is `Ticket` with
one private field `held` of type `int*`. These are the expected source
keys before import. Matching the actual linked declaration is a provider
obligation.

| Operation | Key | Result and state |
|---|---|---|
| `Ticket()` | `_ZN6TicketC1Ev` | Live empty ticket |
| `void exchange(int)` | `_ZN6Ticket8exchangeEi` | Unit on every path, update below |
| `bool vacant() const` | `_ZNK6Ticket6vacantEv` | True exactly when empty, state unchanged |
| `~Ticket()` | `_ZN6TicketD1Ev` | Release any remaining integer and retire the ticket |

An abstract holding is empty or a pair of a live allocation identity
and a positive signed integer. The ticket owns its root, its member and
exactly the current pointee, if present. Empty means a null member. A
nonempty member points to the start of its own live single integer with
the stated value and exclusive disposal right. Different tickets own
disjoint footprints even when the payloads coincide.

Every signed 32-bit request is admitted, from −2147483648 through
2147483647. Rejection is an observable preservation policy in the
mathematical model and does not require a false precondition.

* For a negative request, reject it and retain the exact old identity,
  payload, member and disposal right. Acquire and release nothing.
* For zero, release the old integer if present and leave the ticket
  empty. Cancelling an empty ticket has no dynamic effect.
* For a positive request, acquire a distinct live integer initialized
  with the request while retaining the old holding. Release the old
  integer if present, transfer the fresh identity and disposal right
  into the member, and let the local pointer expire. The local pointer
  never owns a second right. Even equal-value replacement retires the
  old identity.

## Resources for finite composition

Let `n` be the next fresh slot at the beginning of an operation.
A charge of `k` advances the next slot to `n + k`. Expiring an object
does not refund a slot. Preserve previously allocated unrelated storage
and all framed resources on every path. All permitted operand orders have
the same effect and total charge.

| Operation | Charge | Storage effect |
|---|---:|---|
| Construction | 3 | Root at `n`, member at `n + 1`, temporary constructor receiver at `n + 2` |
| Rejection or cancellation | 2 | Receiver and signed parameter both retire |
| Positive request | 4 | Receiver and parameter, local pointer at `n + 2`, incoming integer at `n + 3`. Only the last stays live |
| Observation | 1 | Temporary receiver retires |
| Destruction | 1 | Temporary receiver retires, release any integer once and expire member and root at cleanup |

For any legal finite sequence, let `d` count declarations, `q` observations,
`p` positive requests and `z` all other requests. Require the starting
slot plus `4*d + q + 4*p + 2*z` to fit within the inclusive upper bound
`2^31`, including cleanup. Use only live declared tickets. Each prefix
retains exactly one allocation for each ticket whose last nonnegative
request was positive. Every completed scope reclaims its own allocations.
There is no promise about reclaiming allocations belonging to the frame.

## Independent caller predictions

The Python oracle identifies successful acquisitions in global order,
starting from zero. These ordinals are independent of physical block
numbers. The fixed callers use nonnegative signed literals. The negative
branch remains part of the symbolic operation contract.

| Source | Observed vacancy in evaluation order | Exact normal return | Wrong guard exits | Charge |
|---|---|---:|---|---:|
| `ticket_a.cpp` | true, false | 67 | 21, 22 | 16 |
| `ticket_b.cpp` | false, false | 79 | 35 | 22 |

The first caller creates a holding, crosses the zero boundary and
recovers. Its ownership history is acquire 0, release 0, acquire 1,
release 1. Immediately before cleanup the sole holding is (1, 29).

The second caller keeps two tickets live, then replaces the older one
while retaining the peer. All three payloads are 23. The disjunction must
evaluate its second operand. The two holdings before cleanup, in
declaration order, are (2, 23) and (1, 23). The history is acquire 0,
acquire 1, acquire 2, release 0, release 1, release 2. Destruction visits
the peer first. Both callers require an empty final allocation boundary.

`oracle.py` provides `predict(source)` for the file names above,
`ticket_a` and `ticket_b` for positive payload variations, and
`exchange(previous, x, fresh)` for a symbolic request. The last function
uses the previous holding and the total count of earlier acquisitions.
Its output is a new holding and a list of acquisition or release events.
No oracle observation is supplied to operation proof search.
