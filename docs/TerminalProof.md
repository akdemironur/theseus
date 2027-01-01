# Write the proof against the approved statement

Start from the [selected project](Terminal.md). The statement lives in `Spec.lean`. Prove `App.result : App.Claim App.program` in `Proof.lean`. Read the exact conclusion before introducing an invariant. Proof edits may change proof modules only. Keep the review digest outside the project.

## Check the environment before editing

Run `"$sdk/bin/theseus" doctor` from the same shell as the proof commands. On a machine with multiple Clang versions, look at the compiler in the selected compilation entry. Check its location against your trusted Clang 22 installation. Put that installation’s bin directory first on PATH and rerun doctor. The CLI resolves an installed compiler independently and checks that it matches the entry. Keep the original build and lock when fixing your environment.

For a quick check of a Lean name or type without editing the proof, use the installed modules and pinned toolchain.

```sh
LEAN_PATH="$sdk/lib/lean" ELAN_TOOLCHAIN="$(cat "$sdk/lean-toolchain")" lean --stdin <<'LEAN'
import Theseus.SDK
#check ite_eq_left
#check ite_eq_right
#check Theseus.Logic.Segment.sound
LEAN
```

Warnings count as errors during verification. For conditional rewrites on this toolchain use `ite_eq_left` and `ite_eq_right`. Read the first diagnostic before changing an invariant.

## Search

The [loop proof](../examples/pilots/lower_bound/SearchLoop.lean) separates an ordering fact from the execution. The [handwritten result](../examples/pilots/lower_bound/Proof.lean) imports this module. The assisted start with `--contract lower-bound` puts the same loop directly in `Proof.lean` for live editing.

1. For a valid index in a sorted list, prove that its value is below the key exactly when its index precedes `objective`. This handles duplicates and the all-smaller case.
2. Use `cpp_select%` and `cpp_scalar_enter` to connect the actual body, argument order and layout. The six private slots cover the parameters and three locals.
3. At the loop head maintain `lo ≤ objective ∧ objective ≤ hi ∧ hi ≤ xs.length`. Use `hi - lo` as the natural rank. Prove the midpoint is inside the array and that the signed division and updates fit. Both branches strictly decrease the rank.
4. At exit the window has width zero. Restore the caller, account for retired storage and apply segment soundness. Prove admissibility and construct a caller for every allowed sequence and key.

For feedback in the assisted start, insert `cpp_inspect -- @7 before` immediately before `have pos := partition`, with `import Theseus.Framework.Inspect` among the imports. Inspect the goal and source position in a [session](TerminalAPI.md). Remove the checkpoint before final acceptance. Tightening the lower invariant bound to strict inequality fails on a first match at zero.

## Writes and aliasing

The [reverse proof](../examples/pilots/reverse/Proof.lean) uses `Direct.Runs` rules for branches, reads, writes and loops. Carry the current contents, the unchanged cells outside the view and a decreasing measure. `direct_command` and `direct_sweep` can discharge routine steps. The [two-buffer proof](../examples/pilots/buffers/Proof.lean) permits disjoint views or consistent identity. For [overlapping ranges](../examples/pilots/overlap/Proof.lean), use one backing array, an entry snapshot and the correct direction of travel. [Flag sorting](Tasks.md) needs both order and permutation.

For a new specification using the array and frame predicates, expand the included declarations before review. For example, with `sdk` set as in the integration guide, run

```sh
template="$sdk/examples/pilots/reverse/Spec.lean.in"
python3 -B "$sdk/scripts/spec.py" "$template" > proposed.lean
python3 -B "$sdk/scripts/spec.py" "$template" --check proposed.lean
```

The source is [ordinary Lean](../Theseus/Framework/ArrayView.lean). Only named declarations are inserted. Read the expansion, including the non-null block requirement for an empty writable view. The proofs apply the same definitions by Lean conversion. Compare a proposed template against the locked spec with `--check` and review any differences before requesting a new lock.

## Ownership

The [release specification](../examples/pilots/release/Spec.lean) resolves the receiver field, returns its old pointer and clears only that field. It covers null and a single live, generation-zero scalar from `new int` or `new int(x)`. A live direct receiver must have no element array, array site or derived root, and dispatch must leave its identity unchanged. The runtime call needs two free slots. Releasing an uninitialized scalar never reads its contents. The caller can write it or delete it, but must initialize it before reading.

The [ownership bridge](../examples/pilots/release/Ownership.lean) supplies access and a ticket for a live scalar allocation, preserves an arbitrary disjoint frame and transfers those resources at that same return. A null pointer transfers neither. A pointer value alone confers no right to free. The proof includes checks for a borrow, duplicate tickets and reuse.

## Refutation

The [faulty comparison](../examples/pilots/lower_bound/Counterexample.lean) has an allowed input, an actual returning execution and a proof that its observed result contradicts the universal claim. The [runner](../examples/pilots/run.py) checks this in a separate project by locking the negation of the original requirement over the edited body. Failure to find a proof or execution is inconclusive. Never change an approved lock to run a negative test.
