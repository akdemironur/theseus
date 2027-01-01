# Self-append on a full MiniVector

[The selected wrapper](self_push.cpp) passes the first element by reference. [The container](mini_vector.hpp) keeps a table of pointers to individually allocated objects. The [reviewed statement](Spec.lean) requires a realizable call for every allowed sequence, copy budget and initial destruction count.

For a full vector of length 1 through 1,048,575, allocations enabled without refusal, and a signed 32-bit copy budget b, there are two outcomes.

* If 0 ≤ b ≤ length, copy b + 1 throws 72. The temporary vector enters its destructor, followed by exactly the completed copies in reverse order. All original identities and the table survive. Every new block except the pending exception is gone.
* Otherwise the original elements are destroyed in reverse order, then the emptied temporary vector. The result occupies fresh storage, contains the previous values followed by the first value and has doubled capacity capped at 1,048,576.

The proof includes equal values, spent credits, the saturating counter, caller scopes and unrelated blocks. Objects use the live generation-zero layout in the statement, with automatic vector and plan, dynamic table and scalar allocations. The caller must support ordinary method dispatch and propagation without escaping cleanup. The machine needs room for 28 + 9 times the original length in additional block slots. The guarantee stops on return or delivery of a pending exception. Catch dispatch, later reads, allocation failure, other vector paths and the host binary are outside it.

## Reproduce

Use the [CMake prerequisites](../../docs/Terminal.md) with Clang 22 on PATH. From the checkout, build and install the default SDK into a fresh directory.

```sh
lake build
work=$(mktemp -d)
sdk="$work/sdk"
.lake/build/bin/theseus install "$sdk"
python3 -B "$sdk/examples/minivector/run.py" "$work/vector"
```

The runner creates fresh CMake projects and path-specific regression digests outside each proof bundle. It checks the live selections, then independently rebuilds both proofs from sources and compares the empty-kernel reports. Inspect the original and forward directories under the output, especially verification/self_push/Imported.lean and Spec.lean. These local locks do not convey human approval.

[Proof.lean](Proof.lean) combines [realizability](Witness.lean), [both outcomes](M20Outcomes.lean) and [finite execution with ordered observations](M19Execution.lean). Follow the [wrapper](M18Wrapper.lean), [copy progression](M07Progress.lean), [unwinding](M13Unwind.lean), [publication](M16Commit.lean) and [identity accounting](M16Trace.lean) for details. The example adapts physical memory and execution lemmas from the Theseus Mini study. Each lookup checks this selection. All application lemmas are shipped here and compile separately from the SDK.

The [runner](run.py) changes clear to delete from the front and locks the negation of the unchanged requirement. The [counterexample](Counterexample.lean) follows one permitted execution on two 10s with b = 2. It observes the first copy before the second. Both deletes still occur. The argument uses a checked execution and a contradiction with the required order.

To illustrate the two original outcomes with 10 and 11, compile [demo.cpp](demo.cpp) and self_push.cpp together with a host C++20 compiler. Measure destruction before scope exit. This separate caller is illustrative.
