# Where does `lower_bound` stop when keys repeat?

Search for 7 in `[2, 7, 7]`. The first qualifying element is at index **1**. One extra character makes the same loop return **3**, past both copies of 7.

| Test in [search.cpp](examples/terminal/search/search.cpp) | Midpoints inspected | Return |
|---|---|---|
| `data[mid] < key` | 1, then 0 | **1** |
| `data[mid] <= key` | 1, then 2 | **3** |

```cpp
while (lo < hi) {
    mid = lo + (hi - lo) / 2;
    if (data[mid] < key)
        lo = mid + 1;
    else
        hi = mid;
}
return lo;
```

The elements still to inspect lie in `[lo, hi)`. The answer can still be `hi`. At the first comparison, `data[1]` equals the key. Moving `hi` to 1 keeps that index available as an answer. Moving `lo` to 2 rules it out. The second 7 then pushes `lo` to 3.

## What would count as a correct answer?

Theseus selects a function from a CMake compilation database, translates its Clang syntax tree and checks a Lean proof about that translation. The [search specification](examples/pilots/lower_bound/Spec.lean) states the requirement without choosing an algorithm.

```lean
def allowed (xs : List Int) (_ : Int) : Prop :=
  xs.length ≤ 2147483647 ∧ xs.Pairwise (· ≤ ·)

def objective (xs : List Int) (key : Int) : Nat :=
  xs.findIdx (fun x => decide (key ≤ x))
```

`findIdx` gives the length when nothing qualifies. The full `App.Claim` also requires at least one valid starting state for each allowed input. The [loop proof](examples/pilots/lower_bound/SearchLoop.lean) keeps the answer between `lo` and `hi` inclusive and decreases `hi - lo`. From every valid state, every permitted evaluation order reaches the specified return in finitely many steps. The [result](examples/pilots/lower_bound/Proof.lean) preserves the caller's scopes and all pre-existing memory blocks. Six private slots retire and the model observes no rollback events such as entering a destructor.

## Run both versions

Use a checkout with Elan and the toolchain in `lean-toolchain`, Clang 22 on `PATH` as `clang++-22` or `clang++`, Python 3.10+, CMake 3.20+, Ninja, `sha256sum`, `timeout` and `diff`. The first build needs the pinned Lake dependencies. The example compiles C++20 for x86-64 Linux. Run from the repository root.

```sh
lake build
work=$(mktemp -d)
sdk="$work/sdk"
.lake/build/bin/theseus install "$sdk"
"$sdk/bin/theseus" doctor
python3 -B "$sdk/examples/pilots/run.py" lower_bound "$work/search"
```

The runner prints these results followed by a distinct local digest on each line. In both cases, the independent checker starts with an empty Lean kernel environment and rechecks the declarations the proof depends on.

```text
lower_bound original verified · semantic · empty-kernel
lower_bound mutant refuted · semantic · empty-kernel
```

Read `$work/search/lower_bound/original/pilots/lower_bound/verification/lower_bound/Spec.lean` alongside the imported body. Each regression lock binds its own translation and statement before proof checking. The second proof [checks an execution returning 3](examples/pilots/lower_bound/Counterexample.lean) and derives a contradiction with the original requirement. A timeout, stale receipt or unfinished proof would leave that question open.

## Where the guarantee ends

The caller supplies sorted live integer cells, a length representable as a nonnegative signed 32-bit integer, and room for the private slots. An empty view can start at null. The model uses mathematical integers for cell values and the key. Lean checks the modeled call. The C++ selection, translation, fidelity of the model and choice of requirement still need review. The result says nothing about the emitted machine code. A local regression digest records inputs. Human approval is a separate decision.

For another function, start with the [CMake guide](docs/Terminal.md), then read the [proof guide](docs/TerminalProof.md) and [trust reference](docs/Trust.md). The [other examples](examples/pilots) cover ownership transfer, in-place mutation and aliasing. Run the same script with `all` and a new output directory to check all six pairs.

[Project overview](https://akdemironur.github.io/theseus/) · [Study sources and earlier tools](research/README.md) · [License](LICENSE) · [Third-party notices](THIRD_PARTY_NOTICES.md)
