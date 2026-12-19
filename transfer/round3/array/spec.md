# PairFold

This is the first qualifying array candidate after the third framework
freeze at `c4d5dd1`. The header, callers and independent history oracle
were authored for this selection outside the examples tree. The authors
knew the development corpus, both previous transfers and the public
class API. These are predictions made before translation, execution or
proof attempts.

## Grouping samples

Feed positive samples in order. Every two consecutive samples publish a
new sum and begin a fresh pair. A zero closes the current group. If a
single sample is pending, it becomes the new total. With no pending
sample a zero leaves the state unchanged. The initial total is zero.
An unmatched final sample stays pending and a query still reports the
most recently published total. Queries leave the state unchanged.
Destruction discards any pending sample.

The oracle splits each receiver's history at zeroes. It sums successive
groups of two within each run, counting a trailing singleton only when
the run ends with a zero. The last such sum determines the answer.

The ordered pair `(pending, published)` starts at `(0, 0)`. Let M be
1,073,741,823. The open model allows pending values from 0 through M
and published totals from 0 through 2M. A pending zero denotes vacancy.
The contract admits inputs x from 0 through M inclusive. When pending
is zero, feed sets pending to x. Otherwise it publishes pending + x
and resets pending to zero. The largest possible sum is 2,147,483,646,
within the modeled signed 32-bit range. Negative arguments and values
above M fail the public precondition. The C++ method assumes this
precondition and performs no bounds check. All admitted methods return
normally. The two writes that close a pair belong to a single operation
under exclusive ownership. This interface supplies no synchronization.

Both cells occupy the same two-element array. Earlier transfers used
the same capacity for record tracking and priority selection. Here the
first cell holds an unmatched sample and the second stores a computed
sum. A completion consumes the unmatched value and resets the first
cell. The boundary depends on grouping and explicit delimiters. There
is no FIFO order, wraparound, overwrite on full or ranking of samples.

## Ownership and resources

The receiver at a fresh table index n owns its automatic root and one
array member block at n + 1. Both cell identities, caller bindings and
unrelated blocks persist across calls. No interior pointer escapes.
Copy construction and assignment are deleted and there is no move
operation. Live receivers must own disjoint resources. Destruction
retires the member and root, with automatic receivers destroyed in
reverse declaration order. The library acquires no dynamic storage.

| Public operation | Source key | Table slots consumed |
|---|---|---:|
| Construction | `_ZN8PairFoldC1Ev` | 3 |
| Feed, including zero | `_ZN8PairFold4feedEi` | 2 |
| Total, including a discarded read | `_ZNK8PairFold5totalEv` | 1 |
| Destruction | `_ZN8PairFoldD1Ev` | 1 |

Construction consumes the root, member and receiver slots. Other
methods consume their receiver and feed also consumes the integer
parameter. Expired slots provide no refund. For arbitrary finite
histories starting at table size n, reserve n + 3C + 2F + Q + D ≤ 2³¹
for C constructions, F feeds, Q queries and D destructions. Include
pending destructors and charge other code separately. Require ordinary
runtime scopes, the reserved null slot, live matching bindings, valid
ownership and legal lifetime order.

## Fixed callers

The first caller publishes a singleton, observes 31, publishes a
complete pair and leaves the largest permitted sample pending. The
second sends an empty delimiter, then flushes the older receiver
between calls on a younger receiver. It observes 17 on the younger
receiver before returning the older receiver's total. Both intermediate
reads discard their results.

| Caller | States before destruction | Only return | Other excluded results | Final table size from 1 |
|---|---|---:|---|---:|
| `array_a.cpp` | samples (1073741823, 52) | 52 | 31, 53, 1073741823 | 17 |
| `array_b.cpp` | first (0, 23), second (0, 17) | 23 | 0, 17, 24 | 21 |

Both callers retire every receiver before exiting and have
empty dynamic inventories throughout. The contracts require exclusion
of every other result and a separate witness of a normal execution.
