# BandLatch

This is the first array candidate selected after the second framework
freeze at `df32bcf`. The header, callers and history model were written
for this trial outside the examples tree. The author knew the development
libraries, the first transfer and the public class API. These are
predictions made before translation, native execution or proof attempts.

## Public behavior

A BandLatch keeps a base setting and a temporary override. A submission
from 10 through 2147483647 sets the base, even while an override is
active. Submitting 1 through 9 sets the override. Zero or any negative
command clears it, making the latest base visible again. Clearing an
inactive override succeeds. A query before the first command returns
zero. If the override is inactive and no base has ever been supplied,
the query still returns zero. Every command returns normally with no
result. All observations leave the object unchanged.

For each lifetime, let H be the complete sequence of signed 32-bit
commands supplied to that receiver. The independent oracle in
`oracle.py` searches H backwards twice. Let L denote the last command
below 10 and B the last command at least 10. Use zero for either
missing value. The exact query answer is L when 1 ≤ L ≤ 9, and B
otherwise. Negative commands remain in the history as clear requests.

The symbolic state in `Contract.lean` is (L, B). Its domain is the
product of the integer interval [−2147483648, 9] and the set containing
zero and all integers in [10, 2147483647]. Construction starts at (0, 0).
Each submission writes exactly one coordinate, leaving the other
unchanged. The symbolic interface permits all fitting signed arguments.
The selected main programs use nonnegative literals in the public
receiver-call syntax. Copy construction and assignment are deleted,
there is no move operation and clients receive no alias into storage.

Both lanes are in the same fixed two-element array, at indices 0 and 1.
The 9/10 command boundary replaces the capacity and index policies of
the launch circular containers. The layout has the same size as the
first transfer's RecordPair. Its two values here are independent last
submissions in distinct bands. Either can decrease without changing the
other. No command compares against a stored leader or shifts a previous
record. Both branches perform a write. The query itself selects a cell
by testing the low lane, so the branch deciding which stored value is
visible is separate from the branch deciding which cell to change.

## Ownership and finite resources

A declaration at table size n reserves root n and one array member
block at n + 1. The receiver's binding identifies the root. Both array
cells and the root belong exclusively to the live object. Distinct
receivers require disjoint footprints. Each operation preserves these
identities, caller bindings and unrelated resources. Cleanup runs in
reverse construction order, retiring both the root and member of each
owner. No operation allocates dynamic storage. The expected dynamic
inventory is empty throughout. Public operations have no exceptional
outcome, allocation failure path or arithmetic overflow.

| Operation | Source key | New table entries |
|---|---|---:|
| Default construction | `_ZN9BandLatchC1Ev` | 3 |
| Submit in either band | `_ZN9BandLatch6submitEi` | 2 |
| Current in either state | `_ZNK9BandLatch7currentEv` | 1 |
| Destruction | `_ZN9BandLatchD1Ev` | 1 |

Construction pays for the root, member block and receiver. Every other
method pays for its receiver and submit also pays for the integer
argument. Parameters expire at return, with no credit restored to the
table. For any finite sequence with C constructions, S submissions, Q
queries and D destructions, require n + 3C + 2S + Q + D ≤ 2³¹ starting
at size n. Budget for every pending destructor, every discarded query
and other operations in the same execution. Require ordinary runtime
scopes, the reserved null slot, live receivers, matching ownership and
valid lifetime order. Calls on dead objects and executions outside
these premises are excluded.

## Handwritten predictions

The first caller reads while masked, replaces the base with the lowest
valid base and clears the override. The intermediate query returns 9
and is discarded. The second interleaves two lifetimes. It clears an
unused override, installs the largest valid override and reads the
younger receiver while a newer base is masked. Both callers start with
table size 1 and retire all their owners before main exits.

| Caller | Final pairs before destruction | Exact return | Rejected examples | Final table size |
|---|---|---:|---|---:|
| `array_a.cpp` | channel (0, 10) | 10 | 34 if the smaller base is ignored, 9 if clearing fails | 15 |
| `array_b.cpp` | first (0, 10), second (9, 42) | 9 | 42 if the base overrides 9, 10 for the wrong receiver | 22 |

Only the stated answer for each caller is admissible. Each result also
requires independent evidence of a successful execution.
