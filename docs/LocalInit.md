# Resolving the ten local initialization cutoffs

All ten original programs have **one permitted normal result each**.
The [serial measurement](../COVERAGE.md#current-measurements) still counts
54 complete searches and ten node cutoffs for this property. This separate
follow-up on 2026-12-19 used the original generator, oracle, CLI and
`Step` relation at base `2a9744728ddbc15887438aa5a66811c036965116`.
No new semantic disagreement arose.

## Reproduced inputs

All indices are zero-based for `local_initialization`, Ephyra 0.0.1 seed
**20261218**. Replaying each point with zero fresh draws reproduced
status 6, `incomplete nodes` and just the displayed integer at 500,000
nodes and 3,000 fuel. The typed inputs rendered byte-for-byte copies of
the files passed to the CLI during a new 64-draw run.

| Index | Shape, a, k, flag | Observation derived from C++20 | Complete set | Reduced input |
|---:|---|---|---|---|
| 3 | `15 33 1 false` | seen = [33,34,35,36] | {1} | Destructors |
| 12 | `4 46 6 true` | endpoints 46,53 | {99} | Fill |
| 22 | `15 30 2 false` | seen = [30,31,33,34] | {1} | Destructors |
| 24 | `15 16 0 true` | seen = [16,17,18,19] | {1} | Destructors |
| 27 | `15 5 2 true` | seen = [5,6,9,10] | {1} | Destructors |
| 29 | `15 35 1 false` | seen = [35,36,37,38] | {1} | Destructors |
| 35 | `7 30 4 true` | 30 + 0 + 2 + 4 | {36} | Skip |
| 48 | `15 32 4 false` | seen = [32,33,37,38] | {1} | Destructors |
| 53 | `15 41 8 false` | seen = [41,42,50,51] | {1} | Destructors |
| 61 | `15 14 0 true` | seen = [14,15,16,17] | {1} | Destructors |

Each original and all five reductions below have a Lean 4.37.1 proof
of `∀ o, OutcomeOf sample o ↔ o = .normal z` for the actual imported
program. Both directions matter. The theorem supplies reachability and
excludes every other normal value, fault and modeled termination.
The fixed interpreter, GCC 15.2.0 and Clang 22.1.2 at `-std=c++20`
with `-O0` and `-O2` each returned the predicted value in every case.
Those 60 native observations are supporting samples.

## Minimization

For each original I kept the generator shape, reduced `a` to zero,
then reduced `k` and the flag while retaining the exact cutoff diagnostic
and the predicted witness. Each change regenerated the source and its
expected value. I tested every smaller loop bound at zero payload for
both flags. The first two loop rows preserve the original direction and
parity respectively. The last two minimize with the flag changed as well.

| Reduction | Shape, a, k, flag | Set | First complete CLI node limit at fuel 3,000 |
|---|---|---|---:|
| Fill | `4 0 4 true` | {5} | 1,365,285 |
| Skip | `7 0 4 true` | {6} | 2,659,910 |
| Destructors | `15 0 0 false` | {1} | Verified by joins |
| Reverse fill | `4 0 2 false` | {3} | 1,296,645 |
| Skip even | `7 0 4 false` | {4} | 2,339,502 |

Reverse indexing adds a reversible subtraction on every iteration,
so a shorter loop can still exhaust the budget. All eight destructor
cases reduced to the same input with zero payload parameters. Its payloads are
`[0,1,1,2]`. The event check still distinguishes the two middle slots.

A separate small example isolates the repeated destructor calls. It
drops the full trace instrumentation, so the proof of each original
above is essential.

```cpp
void push(int& n, int slot, int base) { n = n * base + slot; }
struct E { int& n; int id; ~E() { push(n, id, 2); } };
int main() {
  int n = 0;
  { E a[3]{{n, 1}, {n, 0}, {n, 0}}; }
  return n;
}
```

The three destructors append 0, 0 and 1 in base two. The complete set
is {1}. The first complete CLI limit is 748,305 nodes. Removing the last
element lowers it to 31,175. Keeping three elements and replacing the
`base` parameter with literal 2 lowers it to 28,603. The three-argument
case admits six argument orders and two operand orders for each of two
arithmetic operations per call. All compute the same result.

## How the exclusions were checked

The [depth-first traversal](../Theseus/Traversal.lean) spends a node on
every visit, even if different orders reach identical states. For the
original loops, raising only the node limit yielded complete CLI results
at **21,845,285** nodes for index 12 and **2,659,910** for index 35.
For every numerical threshold above I checked that one fewer node still
gave status 6 and the threshold itself gave status 0 with the exact set.

Each full trace has 12 calls to `push` with six orders and 56 binary
choices. The unmerged tree has `6^12 × 2^56` terminal paths. The fixed
path is only 2,407 transitions. Increasing fuel cannot remove the repeated
exploration of identical suffixes.

The [Lean checker](../fuzz/LocalInit.lean) proposes segment lengths
along the first execution and groups nearby nested choices. For each
segment it expands **all** unrestricted successors with
[CoreLife.mem_outgoing](../Theseus/CoreRules.lean), retaining early finals.
It requires a nonempty frontier whose members are definitionally equal
as whole states, including code, stack and memory. Only then can one
copy represent their common future. The final row must equal the
specified final state. `paths_iff` and `rows_iff` prove preservation of
reachable outcomes both ways. A bad segment length or too little fuel
can prevent a certificate but cannot justify excluding an outcome.

The trace cases needed 69 segments apiece. No hashes, state projections,
schedule assumptions or interpreter changes enter the proof. On index
12 I separately changed the claimed 99 to 98 and moved the first join
from step 6 to step 7, keeping the next join at 17. The kernel rejected
both row equalities. The successful proofs used only the existing
axiom allowlist. `leanchecker` replayed both modules for all 15 inputs
and replayed index 3 with its imports from a fresh environment.
As elsewhere, the translation and the correspondence
between the model and ISO C++20 require separate review.

## Permitted C++20 results

The [generator](../fuzz/tests/differential/local_init.rs) takes `0 ≤ a ≤ 63`,
`0 ≤ k ≤ 8` and a flag whose integer value is `b`. The increment runs before
the next test even after a `continue`
([stmt.for/1](https://timsong-cpp.github.io/cppwp/n4861/stmt.for#1),
[stmt.cont/1](https://timsong-cpp.github.io/cppwp/n4861/stmt.cont#1)).
Default-initialized local integers can have indeterminate values.
Simple assignment replaces the value without reading it, and the store
precedes the subsequent full-expression
([dcl.init/7](https://timsong-cpp.github.io/cppwp/n4861/dcl.init#7),
[basic.indet/1–2](https://timsong-cpp.github.io/cppwp/n4861/basic.indet#1),
[expr.ass/1–2](https://timsong-cpp.github.io/cppwp/n4861/expr.ass#1),
[intro.execution/9](https://timsong-cpp.github.io/cppwp/n4861/intro.execution#9)).

* **4.** With `L = k+2`, either index `i` or `L−1−i` visits every
  element once in bounds ([expr.sub/1](https://timsong-cpp.github.io/cppwp/n4861/expr.sub#1)).
  The endpoints hold `a` and `a+L−1` in some order. Reading both gives
  `{2a+k+1}`, at most 135. Draw 12 gives `46+53 = 99`.
* **7.** For `i = 0…k`, matching parity skips the write and read of `v`.
  Otherwise `v=i` precedes `n+=v`
  ([expr.mul/4](https://timsong-cpp.github.io/cppwp/n4861/expr.mul#4),
  [expr.ass/6](https://timsong-cpp.github.io/cppwp/n4861/expr.ass#6)).
  The only result is `a + sum(i for i%2 ≠ b)`, at most 83.
  Draw 35 gives `30+0+2+4 = 36`.
* **15.** The array name is visible in its initializer
  ([basic.scope.pdecl/1](https://timsong-cpp.github.io/cppwp/n4861/basic.scope.pdecl#1)).
  Braces sequence each row and its elements in increasing subscript
  order ([dcl.init.aggr/2.1](https://timsong-cpp.github.io/cppwp/n4861/dcl.init.aggr#2.1)
  and [6](https://timsong-cpp.github.io/cppwp/n4861/dcl.init.aggr#6),
  [dcl.init.list/4](https://timsong-cpp.github.io/cppwp/n4861/dcl.init.list#4)).
  Array-to-pointer conversion and subscripting designate storage
  ([conv.array/1](https://timsong-cpp.github.io/cppwp/n4861/conv.array#1)).
  No enclosing array value is loaded. Each payload read is a member of a
  completed earlier element ([basic.life/1](https://timsong-cpp.github.io/cppwp/n4861/basic.life#1)
  and [7](https://timsong-cpp.github.io/cppwp/n4861/basic.life#7)).
  For `d=k+b`, the payloads are `[a,a+1,a+1+d,a+2+d]`, at most 74.
  All members are initialized before the constructor
  body ([class.base.init/13](https://timsong-cpp.github.io/cppwp/n4861/class.base.init#13)).
  Each slot 0 through 3 logs entry and completion. At block exit
  destruction visits 3, 2, 1, 0 while `seen` and `trace` are still live
  ([class.dtor/14](https://timsong-cpp.github.io/cppwp/n4861/class.dtor#14)
  and [15.3](https://timsong-cpp.github.io/cppwp/n4861/class.dtor#15.3)).
  Each destructor stores its payload and logs destruction. All
  [12 events](../fuzz/tests/differential/trace_check.rs) have generation
  one. Call arguments only read values or supply constants, so every
  permitted parameter order gives the same event
  ([expr.call/8](https://timsong-cpp.github.io/cppwp/n4861/expr.call#8)).
  The cursor reads indices 0 through 11 and ends at 12 with both error
  flags clear. All payloads match even when `d=0` makes the middle two
  equal. Thus the result set is `{1}`.

[CWG 1030](https://cplusplus.github.io/CWG/issues/1030.html) (C++11)
already guarantees the braced order above. [CWG 1284](https://cplusplus.github.io/CWG/issues/1284.html)
(CD4, adopted in 2016) removed the blanket early-start note for arrays.
Only completed elements supply values here. Both resolutions predate C++20.

## Manual replay

Run from the repository root on the [campaign profile](Ephyra.md).
The original comparison remains bounded. The separate example uses
the same [Rust renderer](../fuzz/tests/differential/local_init.rs) and
[saved import check](../Theseus/Frontend/Import.lean). It prints its temporary
directory first and keeps the C++, imported term and proof there.
Nothing invokes it from the ordinary checks or `--fuzz`.

```sh
lake build
export EPHYRA_REGRESSIONS_DIR="$(mktemp -d)"
for i in 3 12 22 24 27 29 35 48 53 61; do
  EPHYRA_REPLAY=20261218:$i EPHYRA_TESTS=0 cargo test --locked \
    --manifest-path fuzz/Cargo.toml --test differential -- \
    --exact local_initialization --nocapture --test-threads=1
done

# Substitute any input tuple from either table.
cargo run --quiet --locked --manifest-path fuzz/Cargo.toml --example local_init -- 4 46 6 true
```

For this example, set `case_dir` to the printed directory. Use the
corresponding limit for the other loops.

```sh
.lake/build/bin/theseus --all --fuel 3000 --nodes 21845285 "$case_dir/case.cpp"
LEAN_PATH="$case_dir" LEAN_NUM_THREADS=2 lake env leanchecker -v LocalInit Check
```
