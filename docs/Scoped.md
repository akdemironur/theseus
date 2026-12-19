# Proving guarded integer updates

The [Stride client](../tests/framework/stride.cpp) starts two workers on
one automatic integer. One worker keeps a guard alive for its whole
body. The other worker creates two guards in separate blocks. All three
calls use the [signed update](../tests/framework/stride.hpp), which
adds two when that sum fits and leaves a larger input unchanged.

Run these checks from the repository root after building Theseus.

```sh
bin=.lake/build/bin/theseus
"$bin" import tests/framework/stride.hpp Theseus/Applications/StrideHeader.lean \
  --name Theseus.Applications.Stride.library --library
"$bin" import tests/framework/stride.cpp Theseus/Applications/StrideProgram.lean \
  --name Theseus.Applications.Stride.program --link tests/framework/stride.hpp \
  --external _Z10enter_roomv --external _Z9exit_roomv \
  --external _Z11launch_tickRi --external _Z11launch_pairRi \
  --external _Z9wait_tickv --external _Z9wait_pairv
lake build Theseus.Applications.ScopedResults
lake env lean tests/framework/Scoped.lean
lake env lean tests/framework/ScopedInterface.lean
```

## Supplying a contract and an ABI

For a new header, import `Theseus.Framework.Operation`, define the signed
transition and prove the following open theorem with the header translation
in scope. Replace `library` and `"stride"` with the new program and function.

```lean
open Theseus Theseus.Framework

def effect (x : Int) := if x ≤ 2147483645 then x + 2 else x

theorem implementation {p : Program} (link : Header.Linked library p) :
    Operation p "stride" effect := by
  cpp_verify using link
```

`Operation` quantifies over canonical live signed referents, frames and
continuations. It requires the return value and the post-state value to
agree. Use `cpp_enter using link`, `cpp_step` and `cpp_resume` to inspect
the remaining statement or arithmetic obligations.

In a separate client module, import `Theseus.Framework.Scheduled`, the
translated caller and the definition of `effect`. Declare the external
interface with unqualified C++ source names. The two sides of a Boolean
index designate the first and second worker respectively.

```lean
open Theseus.Framework Theseus.Framework.Scoped

def runtime : ABI where
  guard := "Token"
  lock := "enter_room"
  unlock := "exit_room"
  start t := if t then "launch_pair" else "launch_tick"
  join t := if t then "wait_pair" else "wait_tick"
  worker t := if t then "twice" else "tick"
  operation := "stride"

def client := cpp_workers% program runtime

theorem caller (spec : Operation program "stride" effect) :
    client.Correct effect (· = 13) := by
  cpp_client
```

The checked entry compares complete main, worker, constructor and destructor
definitions and the guard record against the import, checks key uniqueness
and requires six distinct primitives without local definitions. The caller
requires a unique matching local contract. The closed
[link](../Theseus/Applications/StrideLink.lean) supplies the separately
proved implementation. [Negative tests](../tests/framework/Scoped.lean)
exercise missing and ambiguous contracts, a false answer with a return-site
goal, mismatched primitive names and a shadowed primitive.

## Guarantees and limits

The [thread machine](ThreadMachine.md) assumes the successful primitive
behavior specified by the ABI. This includes the mapping from each external
start routine to the indicated worker on the same reference, one mutex,
and successful joins in source order. C++ definitions of external thread
and mutex primitives are outside the proof. The supported source shape
has one initialized main integer, two starts, two joins, then a final
read. Each worker takes one integer reference. It has either one outer
guard or a sequence of independent guarded blocks. Each guard protects
one call to the same operation. The nonthrowing release commits its result.

The [safety proofs](../Theseus/Applications/WorkerSafety.lean) use
concurrent adequacy and the exclusive indexed integer resource. Main
retains the allocation ticket across all worker calls. Every admitted
running prefix has an enabled transition and a prefix of the commit
values below. A competing worker may be blocked. Neither fairness nor
termination follows from this progress property. At the joins the
history is complete. Every terminating path crosses a live state after
retiring the local with no live blocks left.

| Imported client | Initial | Commit values in release order | Exact normal outcome |
|---|---:|---|---:|
| [Cell](../examples/library/cell.cpp) | 0 | 1, 2 | 2 |
| [Stride](../tests/framework/stride.cpp) | 7 | 9, 11, 13 | 13 |

[Independent witnesses](../Theseus/Applications/ScopedWitness.lean)
check an overlap with either worker acquiring first. The
[exact result proofs](../Theseus/Applications/ScopedResults.lean)
combine existence with universal safety. A separate
[compatibility test](../tests/framework/ScopedInterface.lean) checks the
original Cell theorem types, including the open protected method and
blocked-worker witness. The [opt-in campaign](../fuzz/ScopedClients.md)
checks additional generated layouts and actual native release histories.

The protected integer needs a worker reference frame and a main allocation ticket. Its worker-local Iris assertion is empty. For a worker retaining an independent output cell across calls, see the [FIFO resources](../Theseus/Library/Concurrent/FifoMethod.lean) and [concurrent link](../Theseus/Applications/QueueParallel.lean). That link supplies the new segment-carrying queue implementation to the existing worker contract. It reuses [FIFO refinement](../Theseus/Library/Concurrent/FifoRefinement.lean) on every finite prefix and proves cleanup on termination. The [exact outcome theorem](../Theseus/Applications/QueueResults.lean) preserves both normal results, 0 and 1. FIFO-specific capacity and linearization laws apply to this client. The scalar clients above prove their own exact release projection.
