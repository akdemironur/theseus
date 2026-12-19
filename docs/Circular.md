# Circular buffer laws

The [abstract FIFO](../Theseus/Library/QueueAPI.lean) has no dependency on
the [representation](../Theseus/Library/QueueModel.lean). Both work for
any element type. For the [borrowed queue](../examples/library/queue.hpp)
the intended instantiation is `Int` with all stored values, arguments and
output cells in the signed 32-bit range.

`Fifo.step n xs op` returns an answer and the next logical list. A push
appends when the length is less than `n`. A pop removes the head if there
is one. Both failures leave the list unchanged. The pop request carries
the output cell's value before the call and its reply carries the value
afterwards. A caller can supply a new value or a different cell each time.

`Circular.Represents q n xs` relates the borrowed range of `q.cells` to
`xs`. The range has exactly `n` slots, and `q.capacity` agrees with the
extent. The head is below capacity, the count equals the logical length,
and every logical index `i` reads its value from
`(q.head + i) % n`. The head bound excludes zero capacity. All unused
slots remain in the physical list. `Represents.pack` witnesses this
relation for any initial list and spare cells of positive combined length.

* `slot_injective` gives distinct slots on a single turn. `slot_advance`
  identifies the same physical position after a removal. `slot_wrap`
  includes capacity one.
* `Represents.borrow`, `size`, `push`, `full`, `pop` and `empty` establish
  each reply and the resulting relation. `front` proves the nonempty
  lookup succeeds. The fallback in the total definition of `Buffer.step`
  is therefore unreachable on that branch. `append_frame` preserves every
  other slot, including spare slots.
* `Represents.trace` applies `history_refinement` by induction. It equates
  **all** answers of the physical and logical operations for any finite
  list of requests, and relates the final states. No trace length or
  exploration budget occurs in the proof.

The [arithmetic lemmas](../Theseus/Library/QueueArithmetic.lean) use the
actual `Theseus.integerOp`. With `n ≤ 2^30`, `push_arithmetic` and
`pop_arithmetic` show the intermediate sums, remainders, count changes
and array indices meet the machine checks on their respective success
branches. `remainder` discharges the machine's quotient check before
returning the C++ remainder. The [controls](../tests/QueueModel.lean)
exercise capacity one, wraparound, retention on failure and a model-only
overflow one capacity above the bound.

These theorems relate a mathematical record to a list and evaluate
individual machine operators. Connecting the record to the translated
methods requires separate proofs of memory access, calls and lifetimes.
In particular, an unrestricted mathematical trace supplies no bound
on the machine's cumulative allocation of parameters and temporaries.

```sh
lake build Theseus.Library.QueueArithmetic
lake env lean tests/QueueModel.lean
```
