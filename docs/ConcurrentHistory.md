# Concurrent FIFO histories and ordinary-access ordering

These are two reusable projections of finite executions. One records
operations and client observations, the other records the thread and
mutex events that order ordinary accesses. Each theorem is conditional
on its projection obligations. The machine proof must discharge those
obligations for the C++ execution it claims to verify.

## Source boundary and live resources

[FIFO.Entry](../Theseus/Library/Concurrent/FifoEntry.lean) checks
the translated function bodies for main, both workers, both wrappers
and the guard constructor and destructor. It matches all signatures
and the locations of individual statements. The six primitive names
must be external. [The hand instance](../Theseus/Library/Concurrent/FifoLink.lean)
links [parallel.cpp](../examples/library/parallel.cpp) to the phase-one
header. Substituting a different push value or binding the second output
to the first worker's object invalidates that entry.

Each script command maps to one wrapper call. The
[argument rules](../Theseus/Library/Concurrent/FifoArguments.lean)
recover the translated statement at every index and show that both
operand orders gather the same queue pointer and argument. The wrapper
forwards a scalar copy on push and the original reference on pop.
The scheduler treats the primitive calls and guard lifetime as its own
transitions. The sole live guard in a wrapper scope schedules its one
destructor on return. The protected method runs as ordinary interpreter
instructions, starting at the normalized invocation.

[Setup.pre](../Theseus/Library/Concurrent/SetupPre.lean) starts with
the empty world. It establishes the stack array, abstract empty queue,
two distinct integer cells initialized to 123 and the frame of owners
retained by main. After both joins,
[Setup.cleanup](../Theseus/Library/Concurrent/SetupPost.lean)
uses the abstract size and destruction rules, consumes the returned
resources and proves cleanup in the last live state. `Setup.post`
derives the ordinary return postcondition.

[FIFO.history](../Theseus/Library/Concurrent/FifoHistory.lean)
maps an arbitrary machine contract trace to `Schedule` and `Protocol`.
Invocation identities use worker and sequence. Pop requests carry the
worker's prior output. Prefixes may stop before release or between
release and reply. `FIFO.scripts` and `FIFO.joined` account for every
command and every reply once both scripts have finished.

## Operation identities and ordering

[History](../Theseus/Library/Concurrent/History.lean) indexes each
invocation by worker and per-worker sequence number. The protocol allows
one outstanding call per worker. The scheduler supplies a point within
the call at which the phase-one [FIFO contract](../Theseus/Library/QueueAPI.lean)
applies. A failed operation still requires that point.

* [Protocol.shape and Protocol.thread](../Theseus/Library/Concurrent/HistoryIntervals.lean)
  describe every per-identifier projection and show that same-thread
  successive invocations have an intervening response.
* [Schedule.linearizes](../Theseus/Library/Concurrent/HistoryLinear.lean)
  gives an existential sequential explanation. Every response is
  accounted for exactly once. Only calls that were issued may appear.
  Its order extends caller order and every edge from an observed
  response to a later invocation. `visible_iff` proves that erasing
  all point markers preserves the test. `Placed.pending` discards an
  uncommitted pending call and completes a committed one with its
  recorded answer. This is a witness for each finite prefix and requires
  no future progress assumption.
* [Schedule.conservation](../Theseus/Library/Concurrent/HistoryFIFO.lean)
  starts empty. It assigns each successful push a producer identity.
  Delivered items followed by the remaining queue equal that ordered
  list of accepted items. Deliveries carry their consumer identities
  and exact returned values. Neither producer nor consumer identifiers
  can repeat. `Legal.push`, `Legal.pop` and `Legal.size` expose the
  contract at any position, including an unchanged queue on failure
  and unchanged output on empty pop.
* [Controls](../Theseus/Library/Concurrent/HistoryExamples.lean) check
  an overlapping pair of equal pushes, a pending prefix and a subsequent
  removal. `wrong_fifo` rules out **every** explanation of the history
  in which pushes of 3 then 5 finish in order at capacity two and the
  first pop returns 5. The control quantifies over all final states.

## Ordering shared accesses

[Race.Next](../Theseus/Library/Concurrent/Race.lean) tracks successful
starts and joins, a single mutex, main-thread setup and teardown, and
ordinary protected operations. Worker-local pure and blocked steps
do not generate accesses. Each ordinary event stands for a potential
write to the same footprint. This conservatively includes read/read
and disjoint pairs in the ordering obligation.

[Race.HB](../Theseus/Library/Concurrent/RaceHB.lean) relates occurrences
by position. Its edges use same-thread sequencing, start to worker,
worker to join and earlier unlock to subsequent acquisition. The start
and join edges include the worker's internal sequencing to or from its
endpoint. See N4861 [thread.thread.constr ¶7](https://timsong-cpp.github.io/cppwp/n4861/thread.thread.constr#7),
[thread.thread.member ¶4](https://timsong-cpp.github.io/cppwp/n4861/thread.thread.member#4)
and [thread.mutex.requirements.mutex ¶11](https://timsong-cpp.github.io/cppwp/n4861/thread.mutex.requirements.mutex#11).

`Trace.protected` remembers the release after each previous access
when ownership changes. It derives a path through acquisition by the
next owner. `Trace.ordered` orders all ordinary pairs in each admitted
prefix, including initial and final main accesses. `Trace.raceFree`
therefore excludes unordered conflicting accesses. The discipline assumes
successful nonrecursive synchronization and excludes general atomics,
arbitrary races and scheduler fairness. A guarded two-worker trace is
reachable and safe. A static graph with two unguarded accesses has a
race and cannot be generated by this discipline.

## Reproduction

```sh
lake build Theseus.Library.Concurrent.HistoryExamples Theseus.Library.Concurrent.RaceHB
lake build Theseus.Library.Concurrent.FifoLink Theseus.Library.Concurrent.FifoArguments
lake build Theseus.Library.Concurrent.SetupPre Theseus.Library.Concurrent.SetupPost Theseus.Library.Concurrent.FifoHistory
```

The [opt-in property campaign](../fuzz/Concurrent.md) compares bounded
visible histories with an independent sequentialization checker.
