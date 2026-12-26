# Diagnosing a weak loop invariant while the C++ proof is still open

When you (or an automated proof agent) verify a C++ loop, the hardest step is
usually finding an inductive loop invariant. In the
[UTF-8 interface demo](../examples/interface/README.md), Theseus checked a
finite set of C++ inputs first and proved `App.result` before diagnosing the
proof rules. For a loop over arbitrary-length arrays, you **cannot** prove
`App.result` first — finding the invariant *is* the proof.

[`Theseus.Interface.Induction`](../Theseus/Interface/Induction.lean) lets
Theseus **prove that a candidate loop invariant is too weak without assuming or
pre-proving that the C++ program is correct**.

If you have no proposed invariant yet, see [invariant discovery](InvariantDiscovery.md).
It starts with ordinary inputs, proves which observations are insufficient,
and finds formulas for counting and binary search.

## The C++ loop

[`count_equal`](../examples/terminal/search/search.cpp#L15-L24) counts how many
times `key` appears in an array `data[0..size)`:

```cpp
int count_equal(const int* data, int size, int key) {
    int i = 0;
    int count = 0;
    while (i < size) {
        if (data[i] == key)
            ++count;
        ++i;
    }
    return count;
}
```

In [`Model.lean`](../examples/terminal/search/invariant/Model.lean), the
deterministic loop head `(i, count)` is modeled by `scan : Problem Input Head`
with three standard inductive obligations (`Valid scan inv`):

1. **Entry:** the invariant holds at `(i = 0, count = 0)`.
2. **Step:** if the invariant holds at `(i, count)` and `i < size`, it still holds after one iteration.
3. **Exit:** if the invariant holds at `(i, count)` and `i >= size`, then `count` equals the required answer.

`viaInvariant` links those three obligations to the imported C++ loop
conditionally — without claiming `Claim program` is true yet.

## Three invariant attempts on `[7, 4, 7]`, `key = 7`

Consider the input `data = [7, 4, 7]`, `key = 7` (expected count: `2`), while
`App.result` is still **open** (unproved). A candidate invariant is checked on
10 loop-head states — including states a concrete execution never visits,
because an inductive invariant must satisfy `step` and `exit` for *any* state
it admits.

| Attempt | Candidate invariant | What Theseus proves | What it tells you next |
| --- | --- | --- | --- |
| 1. `bounds` | `count ≤ i ≤ size` | **Refuted at `exit`** (`App.boundsFail`): at `i = 3`, allows `count = 0` instead of `2`. | Require the right result when the loop exits. |
| 2. `exitOnly` | `bounds` + *(at exit, `count == expected`)* | **Refuted at `step`** (`App.exitOnlyFails` + `App.exitOnlyFails.exclude`): at `(i = 2, count = 0)`, reading the final `7` reaches `(i = 3, count = 1)`, which immediately exits wrong. | Rule out `(i = 2, count = 0)` *before* the last read — track prefix matches so far. |
| 3. `prefixCount` | `bounds` + `count == matches in data[0..i]` | **`not_refuted`** on all 10 supplied heads (no theorem emitted). | Prove `Valid scan prefixCount` universally and run `theseus replay`. |

### Why Attempt 2 is the key feedback

After reading `[7, 4]`, entry and two loop steps force every valid invariant to
**accept `(i = 2, count = 1)`**. At the same time, `App.exitOnlyFails.exclude`
proves that every valid invariant must **reject `(i = 2, count = 0)`** (because
one step from `(2, 0)` exits with `1 ≠ 2`).

[`App.distinguish`](../examples/terminal/search/invariant/Proof.lean#L21-L26)
combines both facts into a concrete test any future candidate must pass:

- `(i = 2, count = 1)` → **must be accepted**
- `(i = 2, count = 0)` → **must be rejected**

You (or a proof agent) immediately know what state information the invariant
lost: it cannot wait until exit — it must remember how many matches appeared in
the prefix `data[0..i]`.

## The command and JSON output

Put `cpp_check_invariant` directly in `Proof.lean` above the still-open
`theorem result`:

```lean
cpp_check_invariant exitOnlyFails for scan with exitOnly on probes
```

`theseus goals --json` (and `theseus session`) returns the diagnosis under
`proposals`:

```json
{"kind":"invariant","problem":"scan","candidate":"exitOnly","status":"refuted",
 "phase":"step","samples":10,"sample":3,"theorem":"App.exitOnlyFails",
 "input":{"data":[7,4,7],"key":7,"expected":2},
 "constraint":{"ifIncluded":{"i":2,"count":0},"mustInclude":{"i":3,"count":1},
               "exclude":{"i":2,"count":0},"exclusionTheorem":"App.exitOnlyFails.exclude"}}
```

Notice the two distinct failure shapes for `step`:

- A preservation failure alone gives `ifIncluded` → `mustInclude` (you might
  either exclude the predecessor or include the successor).
- When the successor *immediately exits with the wrong answer*, Theseus also
  emits `exclude` and a kernel-checked `exclusionTheorem`
  (`∀ j, Valid scan j → j input ⟨2, 0⟩ = false`).

## Run it yourself

With an [installed Theseus SDK](../README.md#build-the-sdk), stop right at
Attempt 2 to inspect the open project and the exact JSON report an agent sees:

```bash
python3 examples/terminal/search/invariant/run.py --until exitOnly
```

To run all three stages and finish with a full `theseus replay` of the C++
contract, omit `--until`:

```bash
python3 examples/terminal/search/invariant/run.py
```

### Independent replay without `App.result`

Before Attempt 3 (`prefixCount`) even exists, `run.py` copies `Imported.lean`,
`Spec.lean`, `Model.lean`, and the two refutations into a separate `diagnosis/`
directory, verifies that `App.result`, `App.prefixLaws`, and `App.prefixCount`
are **not in the Lean environment**, and replays the compiled modules with
`leanchecker`.

## Scope and limitations

- **Hand-written model and candidates:** the deterministic loop model (`scan`)
  and candidate invariants are currently written by hand; `viaInvariant` proves
  that `Valid scan inv` plus bounds imply the imported C++ contract.
- **Bounded search, exact refutations:** `cpp_check_invariant` only checks the
  supplied probe list. A `not_refuted` result emits no theorem and says nothing
  about unchecked states. Every `refuted` and `exclusionTheorem` result is a
  kernel-checked Lean theorem.
- **No claim about C++ bugs:** refuting a weak invariant does not prove that
  the C++ function is bug-free (or buggy).

See also: [Terminal.md](Terminal.md#diagnose-a-loop-invariant),
[TerminalAPI.md](TerminalAPI.md#invariant-diagnostics), and
[`Theseus/Interface/Induction.lean`](../Theseus/Interface/Induction.lean).
