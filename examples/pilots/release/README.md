# What does UniqueInt::release transfer?

```cpp
UniqueInt h(new int);
int* p = h.release();
delete p;
```

At the start of the middle line, the allocation is live and its value is indeterminate. The [method](../../library/unique_int.hpp) reads the pointer, clears the field and returns the original address. No read of `*p` occurs. The caller can write to that cell or delete the allocation. Reading the cell still requires initialization.

## Domain and guarantee

[Spec.lean](Spec.lean) covers a null handle or one generation-zero, single-element allocation from scalar `new`, either initialized or uninitialized. It excludes arrays, interior pointers, reused storage with a later generation and outstanding dependent objects. The receiver must be a live direct `UniqueInt` with a live pointer field resolved from the translation. Its record block has no element array, derived root or array site. The continuation must leave receiver dispatch unchanged. This is a runtime call with room for the receiver parameter and one saved pointer.

Every permitted execution reaches the caller after a finite number of steps with the old pointer and a cleared field. The pointee, other caller storage and scopes survive. A second release on the same object returns null. The theorem starts at method entry. It assumes successful allocation and does not verify the surrounding constructor or a complete caller.

## What the ownership test checks

[Ownership.lean](Ownership.lean) pairs the method execution with a transfer in the same store. For any disjoint frame the caller gets the cleared field, the frame and the existing cell permission and allocation ticket. A null handle carries only the field permission. A borrower can write the cell but cannot free the allocation without its ticket.

The [typed client](../../../tests/terminal/Release.lean) imports the actual [proof](Proof.lean), states these resources explicitly and checks deletion, duplicate ownership and reuse after deletion. It also checks that loading the uninitialized sample would fail. The [counterexample](Counterexample.lean) refutes a method that deletes the allocation before returning the saved address.

Run from a checkout with `sdk` set to the installation directory.

```sh
work=$(mktemp -d)
python3 -B "$sdk/examples/pilots/run.py" release "$work/pilots"
python3 -B tests/terminal/release.py "$sdk" "$work/pilots"
```
