# Deposit

## Selection

This is the first lifetime-sensitive candidate chosen after the second
framework freeze at `38f8f9b`. It is self-authored with prior knowledge of
the development corpus and first-round applications. The header, two
callers, public model and mathematical oracle were written before
translation, proof or execution of this selection. They live outside the
examples tree.

The private representation is a single owning pointer. Each request
acquires a provisional integer **before** testing the threshold. With a
previous commitment, two distinct integers must coexist during the test.
Acceptance retires the old one. Rejection retires the new one and
preserves the old identity, payload and disposal right. Even an initially
empty rejection must acquire and release a fresh object. This differs from
Ticket's sign-dependent allocation, cancellation and no-op paths, Lag's
rolling pair of holdings, and the development owner operations that
receive or transfer existing pointers. The proof must account for the
temporary allocation on both branches, including rollback with a live
predecessor. The public query alone cannot distinguish equal-valued
allocations. A separate identity-sensitive inventory checks that behavior.

## Public model

`Contract.lean` defines `Transfer.Lifetime.shape`, `submit` and `unfunded`.
The expected class is `Deposit` with one private `int*` named `committed`.
These source keys are predictions for the native importer and must be
checked against the linked definitions.

| Operation | Key | Normal effect |
|---|---|---|
| `Deposit()` | `_ZN7DepositC1Ev` | Start empty with a null member |
| `void submit(int)` | `_ZN7Deposit6submitEi` | Return unit after commitment or rollback |
| `bool unfunded() const` | `_ZNK7Deposit8unfundedEv` | Return true exactly when empty and preserve all holdings |
| `~Deposit()` | `_ZN7DepositD1Ev` | Release the current integer if present and retire member and receiver object |

An abstract state is empty or a pair of a live allocation identity and
a signed amount. Reachable committed amounts range from 10 through
2147483647. The deposit owns its record, its pointer member and exactly
one single dynamically allocated integer when funded. The pointer then
denotes the start of the integer, which contains the committed amount.
Holdings of distinct live deposits are disjoint. Neither copying nor
assignment is available and the API does not expose a pointer.

All signed 32-bit submissions are legal. Let the incoming amount be
`x` and the previous holding be `s`. Each submission obtains a fresh
identity `j` for one integer initialized to `x`.

* For `x >= 10`, release the identity of `s` if present and transfer
  the fresh holding `(j, x)` to the member. Equal amounts still replace
  the old identity.
* For `x <= 9`, release `j` and keep `s` exactly. Rejection is a normal
  operation. No future call can release the rejected proposal again.

Use the ordinary single-threaded C++20 import and the model's successful
scalar allocation profile. The contract assumes a live exclusive receiver,
valid caller storage and room for the charges below. It covers every
permitted evaluation order, preserving unrelated memory and framed
resources. All calls in this profile complete normally.
Allocator exhaustion and concurrency are outside this profile.

## Composition and costs

Let `n` be the next fresh slot at entry. A charge advances this frontier
even when the corresponding storage expires.

| Operation | Charge | Effect on slots |
|---|---:|---|
| Construction | 3 | Root at `n`, member at `n + 1`, retired receiver parameter at `n + 2` |
| Every submission | 4 | Receiver and amount parameters, local pointer at `n + 2`, provisional integer at `n + 3`. Only an accepted integer stays live |
| Observation | 1 | Retire the receiver parameter |
| Destruction | 1 | Retire the receiver parameter and reclaim the deposit's entire remaining footprint |

For arbitrary finite legal composition with `d` declarations and matching
destructions, `u` submissions and `q` evaluated queries, the contribution
is `4*d + 4*u + q`. Include all other interface and scalar costs separately
and require the final frontier to be at most `2^31`. Only live deposits
may receive calls. At each operation boundary, each funded deposit owns
the integer from its most recent accepted submission. Every rejected
proposal and every superseded commitment has already been reclaimed.
Scope exit cleans up in reverse declaration order, including early returns.

## Independent predictions

`oracle.py` assigns an integer ordinal to each acquisition in global order
starting at zero. `submit(previous, cents, fresh)` takes an empty holding
(`None`) or a pair `(ordinal, amount)` and the count of all prior acquisitions.
It returns the new holding and ordered events. Advance the count by one
on every submission. `unfunded` reads a holding, and `retire` gives its
release events. `predict(source)` describes the two handwritten callers.
These predictions use ordinals independent of physical slots.

| Source | Queries in order | Allowed result | Other exits | Charge including cleanup |
|---|---|---:|---|---:|
| `lifetime_a.cpp` | true, false | 57 | 14, 15 | 18 |
| `lifetime_b.cpp` | false, false | 83 | 56 | 26 |

The first caller tests the adjacent values 9 and 10, then rejects zero
while funded. It acquires 0, releases 0, acquires 1, acquires 2, releases
2 and releases 1 on exit. The holding before destruction is `(1, 10)`.

The second interleaves two deposits, rolls back one request and replaces
an equal amount on the other receiver. Both sides of the conjunction
execute and the early return runs both destructors. It acquires 0, 1 and
2, releases 2, acquires 3, releases 1, then releases 0 and 3 in that order.
The holdings in declaration order before cleanup are `(3, 17)` and
`(0, 17)`. Both programs must have an empty final allocation boundary.
The wrong-result controls target 58 and 84 respectively.
