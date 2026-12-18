# Two-thread message passing

`Theseus.MP` models a single C++20 message-passing pattern. One worker
writes a plain integer and publishes a flag. The other worker reads the
flag once and copies the data only if publication was observed. Main
starts the writer first, starts the reader, then joins them in the same
order. The model assumes successful thread construction and joins.

```cpp
#include <atomic>
#include <thread>

int main() {
    int data = 0;
    int result = 0;
    std::atomic<int> flag{0};
    std::thread writer([&] {
        data = 42;
        flag.store(1, std::memory_order_release);
    });
    std::thread reader([&] {
        if (flag.load(std::memory_order_acquire)) result = data;
    });
    writer.join();
    reader.join();
    return result;
}
```

The payload is a translated `int`. Either memory order may independently
be replaced with `std::memory_order_relaxed`. The two Boolean fields of
`MP.Program` say whether the store is release and the load is acquire.
The separate `observed` argument selects which flag modification supplied
the value of the load. The model never needs to run an actual thread.

| Store | Load | Flag reads zero | Flag reads one |
| --- | --- | --- | --- |
| release | acquire | result stays zero | result becomes the payload |
| release | relaxed | result stays zero | data race |
| relaxed | acquire | result stays zero | data race |
| relaxed | relaxed | result stays zero | data race |

The table describes individual executions. A data race is a UB diagnostic.
Under [N4861, intro.abstract, paragraph 5](https://timsong-cpp.github.io/cppwp/n4861/intro.abstract#5),
one possible execution with UB suffices to remove the implementation's
obligations for that program and input. **Only the release/acquire row can
be checked against native return values.** A missed load in any of the
other rows gives no portable native guarantee. Even publishing a zero
payload can race, since the write and read still conflict.

## How the graph determines the result

1. `Sequenced` orders only events in the same thread. The guarded read
   and result assignment occur only on the true branch. See
   [intro.execution, paragraphs 8–9](https://timsong-cpp.github.io/cppwp/n4861/intro.execution#8).
2. `ModificationOrder` orders the flag initialization before its sole
   subsequent store. `ReadsFrom` chooses the initial zero or the published
   one. `Coherent` excludes a source that the load happens before, and
   excludes a superseded source if the later modification happens before
   the load. These checks specialize the atomic rules in
   [intro.races, paragraphs 14–20](https://timsong-cpp.github.io/cppwp/n4861/intro.races#14)
   to one load and two flag values.
3. `Synchronizes` connects successful construction to the start of each
   worker and worker completion to successful join. The additional
   store-to-load edge requires both memory orders and a load that reads
   from the release store. A relaxed operation preserves atomicity of the
   flag access and supplies no such edge. See
   [thread.thread.constr, paragraph 7](https://timsong-cpp.github.io/cppwp/n4861/thread.thread.constr#7),
   [thread.thread.member, paragraph 4](https://timsong-cpp.github.io/cppwp/n4861/thread.thread.member#4)
   and [atomics.order, paragraphs 1–2](https://timsong-cpp.github.io/cppwp/n4861/atomics.order#1).
4. `HB` is the transitive closure of sequenced-before and synchronizes-with.
   This is happens-before for a fragment without consume operations, per
   [intro.races, paragraph 11](https://timsong-cpp.github.io/cppwp/n4861/intro.races#11).
   A topological numbering proves acyclicity. Two events with different
   ranks can remain unordered. For example, joining the writer after
   starting the reader cannot order the writer's data assignment before
   the reader's data access.
5. `Conflict` lists the possible cross-thread conflicting pairs involving
   a non-atomic operation. Initialization of the atomic object is itself
   non-atomic under
   [atomics.types.operations, paragraph 3](https://timsong-cpp.github.io/cppwp/n4861/atomics.types.operations#3).
   The thread-start edges order initialization before the worker accesses.
   The join edges order the reader's result assignment before main reads
   it. The only pair left is the writer's and reader's access to `data`.
   `DataRace` requires a conflict with no happens-before path in either
   direction. See [intro.races, paragraphs 2 and 21](https://timsong-cpp.github.io/cppwp/n4861/intro.races#21).
6. `Visible` identifies a preceding write to the non-atomic object with no
   intervening write before the read, as required by
   [intro.races, paragraph 13](https://timsong-cpp.github.io/cppwp/n4861/intro.races#13).
   On a miss, main sees the initial result. On a synchronized publication,
   the reader sees the payload and main sees the copy. In both cases,
   main also has the writer's data assignment after the joins. A racing
   execution gives no value to the unsynchronized read.

## Verification

`Permitted` is an inductive judgment with separate rules for a miss, a
synchronized observation and a race. Its premises are graph facts.
`eval` separately computes the result from the observed bit and memory
orders. `outcomes` collects the two choices, removing duplicates when the
payload is zero and publication is synchronized.

| Theorem in `Theseus.MP` | Result |
| --- | --- |
| `HB.rank`, `hb_irrefl` | All graph edges increase the topological rank. No event happens before itself. |
| `coherent`, `data_order_iff` | Both selected load sources satisfy coherence. The data write happens before the data read precisely on an observed release/acquire publication. |
| `joined`, `writer_joined` | Main is ordered after the reader's result assignment when present and the writer's data assignment on both branches. |
| `race_iff`, `release_acquire_safe` | A race occurs exactly on an observed publication with at least one relaxed operation. Release/acquire is race-free. |
| `missed_visible`, `data_visible`, `result_visible` | The ordinary reads on race-free paths have the required visible writes. |
| `eval_sound`, `eval_complete`, `eval_iff`, `permitted_race_iff` | The evaluator and the relational judgment agree for each choice. A race diagnostic requires and follows from a race in the graph. |
| `outcomes_iff`, `release_acquire_outcomes`, `relaxed_outcomes` | The list contains exactly the permitted execution results for the two sources. The last two theorems characterize the rows of the table. |

Run `lake build Theseus.Concurrency` followed by
`lake env lean tests/concurrency.lean`. The test file has 15 executable
guards, 14 proof examples and 18 axiom checks.

The correspondence assumes the frontend recognizes the stated event
pattern, including reference captures, initialization, the single flag
load and the conditional read. It does not cover thread creation failures,
arbitrary interleavings of threaded C++ code, additional flag writes,
other memory orders, fences, mutexes or progress guarantees.
