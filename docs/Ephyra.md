# Ephyra correctness campaign, 2026-12-19

**46 of 60 → 60 of 60** generated clients passed translation, symbolic
verification, linking, adequacy, independent execution witnesses and the
dependency audit. Two proof interface gaps accounted for all 14 misses.
The coverage checker also needed repair. No new C++ disagreement or
incorrect frontend, machine or mathematical result was found.

## Paired measurements

The baseline was a clean `2a9744728ddbc15887438aa5a66811c036965116`.
The [two version records](LogicProgress.md#one-off-proof-campaign-2026-12-19)
identify the interfaces. Each seed supplied six draws per family.
Seed **20261218** went from 24/30 to 30/30 and **8731209** from
22/30 to 30/30. Each pair used the same C++ bytes, normalized program,
inputs and independent specification. The first attempt on each interface
counts, with no retries or dropped inputs. The previous loop client used
the available low-level caller rule and the original loop rule.

| Family | Draws | Unique sources | Shapes | Before | After | Outcome witnesses after | Rejections | Extra replays |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| Reference | 12 | 12 | 4 | 11 | 12 | 12 | 10 | 2 |
| Branch | 12 | 12 | 4 | 12 | 12 | 12 | 0 | 0 |
| Framed | 12 | 12 | 4 | 11 | 12 | 12 | 4 | 1 |
| Loop | 12 | 12 | 2 | 0 | 12 | 12 | 2 | 1 |
| Guard | 12 | 11 | 1 | 12 | 12 | 24 | 2 | 1 |
| **Total** | **60** | **59** | **15** | **46** | **60** | **72** | **18** | **5** |

Each row had 12 admissible caller inputs (24 successive call inputs for
framing), 12 checked imports, 12 matching fixed runs, 12 exact complete
`--all` sets, zero incomplete searches, 48 allowed native observations,
12 symbolic contract proofs and 12 linked callers after repair. The guard
with 97 appeared twice. Shapes erase names, constants and spacing.
Extra replays count the three original reductions and two clean minimum
replays separately from draws and five intermediate or final shrink steps.

* **Generated scalar scripts** went from 34/36 to 36/36 using the
  [public tactics](LogicTutorial.md). Branch callers fell below, on and
  above the threshold 4, 7 and 1 times respectively. All 12 symbolic
  branch proofs also exhibit inputs selecting each arm.
* **Counted loops** went from 0/12 to 12/12 using one supplied invariant
  and a shared caller. Five increments used assignment and seven used
  prefix increment. Three loops ran zero times, three once and six three times.
* **Parameterized guard reuse** passed 12/12 on each version. The
  [renderer](../fuzz/proof_guard.py) re-elaborates the Restore proof scripts
  with a symbolic saved value, manual range lemmas and a checked handler
  epilogue. Each import must match by `rfl`. This requires the original
  statement layout, source positions under `case.cpp` and the four-slot
  caller layout in [GuardModel](../Theseus/Logic/GuardModel.lean).
  The measured result describes reuse within this family.
  No original fixture or model-only case counts as a generated proof.

The independent follow-up with **20261219** (three draws per family
plus 13 boundaries) passed 28/28 distinct sources. In table order the
counts were 5, 6, 5, 7 and 5, with 28 complete sets, 112 native samples,
33 witnesses and nine expected rejections. There were no unsupported
inputs, inconclusive comparisons or resource failures in either measured
proof batch.

## Independent predictions and checks

The [specification](../fuzz/proof_campaign.py) uses mathematical integers
before invoking any tool. On x86-64 Linux LP64, signed `int` has 32 bits.
Each reference binds to a live caller local
([dcl.init.ref/5.1.1](https://timsong-cpp.github.io/cppwp/n4861/dcl.init.ref#5.1.1)).
Loads read initialized values, assignment updates that object, and
successive full-expressions order the calls and observations
([conv.lval/3.4](https://timsong-cpp.github.io/cppwp/n4861/conv.lval#3.4),
[expr.ass/1–2](https://timsong-cpp.github.io/cppwp/n4861/expr.ass#1),
[intro.execution/9](https://timsong-cpp.github.io/cppwp/n4861/intro.execution#9)).
We bound every signed intermediate before native comparison
([expr.pre/4](https://timsong-cpp.github.io/cppwp/n4861/expr.pre#4)).

* For the [scalar cases](../fuzz/proof_scalar.py), `2 ≤ n ≤ 20` and
  `1 ≤ k ≤ 7`. The update requires `Fits x` and `x+k ≤ INT_MAX`.
  All writes lie in `[x,x+k]`, including a decrement after adding
  at least one. Prefix yields the updated object and postfix the old
  value ([expr.pre.incr/1–2](https://timsong-cpp.github.io/cppwp/n4861/expr.pre.incr#1),
  [expr.post.incr/1](https://timsong-cpp.github.io/cppwp/n4861/expr.post.incr#1)).
  The final cell is `x+k` and the returned integer is `x+k−1`.
  Thus one call gives `2(n+k)−1 ≤ 53`. Two calls consume `n` then
  `n+k`, preserve a separate live cell containing `k` and give
  `(n+k−1)+(n+2k−1)+(n+2k)+k = 3n+6k−2 ≤ 100`.
* The branch domain is `0 ≤ x ≤ 100`. Exactly one arm runs
  ([stmt.if/1](https://timsong-cpp.github.io/cppwp/n4861/stmt.if#1)).
  Set `y = x+k` below `n`, otherwise `y = x−1`. Thus `0 ≤ y ≤ 107`
  and the return `2y` fits. For the caller `x = n+(k mod 3)−1`,
  the observed sum is `3y ≤ 78`.
* The [loop](../fuzz/proof_loop.py) starts at `0 ≤ n ≤ 249` with
  `0 ≤ k ≤ 3`. While the private copy `r` is positive, each step adds
  one to the referent and subtracts one from `r`, maintaining
  `n+k−r` ([stmt.while/1](https://timsong-cpp.github.io/cppwp/n4861/stmt.while#1)).
  The cell and return reach `n+k ≤ 252`. The caller's count stays
  `k`, giving `n+2k ≤ 255`. The symbolic caller checks both sums.
* The guard uses `1 ≤ n ≤ 126`, excluding fixture value 40. The two
  argument increments give either `(0,1)` or `(1,0)` and leave `i = 2`.
  The callee saves `n`, bumps to `n+1`, then throws or returns it.
  Destruction restores `n` before either caller continuation. Catch
  gives `2n−1` and return gives `2n+3`, both in 1 through 255.
  [D2](../DISAGREEMENTS.md#recurrence-with-a-scope-guard-2026-12-19)
  gives the derivation, N4861 paragraphs and CWG 2599, 1885 and 2466.
  GCC selected the upper value at both settings, Clang and fixed Theseus
  the lower. Complete search and independent Lean witnesses retained both.

The [serial recurrences](../DISAGREEMENTS.md#permitted-choices-revisited-on-2026-12-19)
also cover D3, D12, D34, D37, D62, D67 and D68. All differences were
permitted. The oracle and interpreter remain unchanged. No new D ID
or strict compiler check was warranted.

### Evidence boundary

The campaign used `scripts/logic_import.py`. Replays now use the
[native importer](../Theseus/Frontend/Import.lean).
Each `theseus import` write and check loads the rendered file
twice, normalizes declaration identities and checks Lean equality against
a fresh term. The driver checks the digest, locations, casts, categories
and exception specification. Fixed membership, set equality at 500,000
nodes and fuel 2,000, and GCC and Clang membership are empirical checks.

Separately, Lean checks inhabited domains and caller inputs, the body,
the caller under the contract alone, linking to `VerifiedMain` and
adequacy for every reachable state under `Step p .all`. Live states can
step and final faults and modeled termination are excluded. This is
partial correctness. Each permitted result has a separate `OutcomeOf`
proof by kernel reduction and execution soundness. For every complete
guard walk the [resumption proof](../fuzz/GuardCut.lean) splits the walk
at the pending initialization or exception propagation, checks the
restored load and retired slots, and proves a single destructor entry
with no later events. The [audit](../fuzz/ProofAudit.lean) traverses the
generated modules and separates bounded witnesses from the open and
closed proofs. The original axiom allowlist applies throughout.

Each seed first passed a positive partner. A false return or cell
would force the observing caller's result one higher. Adequacy and the
actual witness contradict both. The omitted guard outcome is refuted by
the alternate witness. Further controls refute the missing bound at
`INT_MAX`, the stale second input, self-disjointness of the frame and
the invariant shifted by one at initialization. Focused tactic probes
check the corresponding obligations. A changed source comment and an
edited declaration ID were rejected independently by the importer.

## Findings and regressions

1. **Postfix return.** Reference and framed draw `8731209:5` both reduced
   from `(n,k) = (11,7)` via `(2,7)` to `(2,1)`, leaving
   `int f(int& x) { return x++; }`. Instead of `Fits (x+1)`,
   `cpp_return` requested `Source.Reads` for a modifying postfix prvalue.
   [Body.retPostInc](../Theseus/Logic/RefBody.lean) now exposes the
   range, store and old-value obligations before the read-only fallback.
   [Regression](../tests/logic_import.py) and both reductions passed.
   The respective caller results were 35 and 73 originally, 5 and 10
   at the minima.
2. **Loop composition.** Assignment draw `20261218:0` shrank from
   `(217,0)` to `(0,0)`. Even a zero-count caller needs the symbolic
   positive-step proof. The old rule demanded a `RefEffect` accepting
   arbitrary representations where `cpp_ref` produced a `RefSpec`
   requiring a canonical cell. [counted_loop_canonical](LogicLoop.md)
   derives that evidence from the live cell. `many_client_at` accepts
   variable initializers. The old public rules remain available.
   [Regression](../tests/LogicInterface.lean), original, minimum and both
   increment implementations passed. All shrink steps rechecked the
   diagnostic, translation, executions and repaired proof.
3. **Coverage accounting.** The old checker rejected the completed
   baseline with `COVERAGE.md is missing the measured value '1,310 audited results'`.
   The dated record listed 829. A small two-run log also isolated how
   earlier rule hits could pad the last run. The [checker](../fuzz/coverage.py)
   now isolates current measurements and the final Rust test run, and
   checks any reported audit count against source. [Regressions](../tests/coverage_check.py)
   cover stale history, mixed traces and truncated logs. Both final log
   formats passed. Prefixing the fresh array log with the replay left
   all 326,801 measured transitions unchanged. The
   [historical record](../COVERAGE.md#historical-measurements) is preserved.

### Infrastructure and limits

An earlier serial attempt timed out under concurrent load on
`large_array_copies` at `20261218:9`. Both Clang compilations and fixed
Theseus timed out. GCC produced 94 twice and complete exploration gave
`{94}`. This run was excluded. Isolated replay, 64 fresh draws with
20261219 and a new full baseline passed. To repeat the isolated checks
from the archived checkout with a built CLI, run

```sh
EPHYRA_REGRESSIONS_DIR=$(mktemp -d) EPHYRA_REPLAY=20261218:9 EPHYRA_TESTS=0 \
  cargo test --manifest-path fuzz/Cargo.toml --locked --test differential -- --exact large_array_copies --nocapture
EPHYRA_REGRESSIONS_DIR=$(mktemp -d) EPHYRA_SEED=20261219 EPHYRA_TESTS=64 \
  cargo test --manifest-path fuzz/Cargo.toml --locked --test differential -- --exact large_array_copies --nocapture
```

During proof development, direct
reduction of longer loop witnesses was expensive. A checked
[projection](../fuzz/Normal.lean) now reduces only the normal integer.
The symbolic catch epilogue alone exhausted 200,000 heartbeats inferring
the intermediate memory for `endCaught`, `jumpScope` and `mainReturn`.
The existing `guard_block` tactic proved that suffix. Both paired versions
use these manually prepared helpers. Neither resource limit counts as
a rejection or an automation gain.

## Reproduction and final checks

Lean 4.37.1, [pinned Iris-Lean](LogicAudit.md), Rust and Cargo 1.100.1,
Ephyra 0.0.1, GCC 15.2.0 and Clang 22.1.2 were used with `-std=c++20`,
`-O0` and `-O2`. [Serial flags](../fuzz/README.md) include the existing
D20 exception. The pinned CLI was byte-identical across revisions.
The [manual instructions](../fuzz/README.md#manual-proof-campaign)
create `$old` and give all three zero-draw reduction commands.
Use a new temporary log directory for each reproduction.

```sh
D=$(mktemp -d)
mkdir "$D/base" "$D/base2" "$D/final"
target="$PWD/fuzz/target"
(cd "$old" && EPHYRA_SEED=20261218 EPHYRA_REGRESSIONS_DIR="$D/base" scripts/check.sh) >"$D/base.check" 2>&1
cp "$old/.lake/build/bin/theseus" "$D/theseus"
(cd "$old" && CARGO_TARGET_DIR="$target" THESEUS="$D/theseus" EPHYRA_REGRESSIONS_DIR="$D/base2" EPHYRA_SEED=20261218 cargo test --manifest-path fuzz/Cargo.toml --locked --test differential -- --nocapture --test-threads=1) >"$D/baseline.log" 2>&1
# Reproduce the archived checker's specific stale inventory diagnostic
python3 "$old/fuzz/coverage.py" --check "$D/baseline.log" 2>&1 | grep -F '1,310 audited results'

lake build
python3 fuzz/proof_campaign.py --check
EPHYRA_SEED=8731209 EPHYRA_TESTS=6 python3 fuzz/proof_campaign.py --before "$old" --jobs 4 >"$D/proof8731209.log" 2>&1
EPHYRA_SEED=20261218 EPHYRA_TESTS=6 python3 fuzz/proof_campaign.py --before "$old" --jobs 3 >"$D/proof20261218.log" 2>&1
EPHYRA_SEED=20261219 EPHYRA_TESTS=3 python3 fuzz/proof_campaign.py --boundaries --jobs 3 >"$D/fresh.log" 2>&1
cargo fmt --manifest-path fuzz/Cargo.toml -- --check
cargo clippy --manifest-path fuzz/Cargo.toml --locked --test differential --example proofs -- -D warnings
LEAN_NUM_THREADS=2 scripts/check.sh >"$D/current.check" 2>&1
cp .lake/build/bin/theseus "$D/final-cli"
LEAN_NUM_THREADS=2 EPHYRA_SEED=20261218 EPHYRA_REGRESSIONS_DIR="$D/final" THESEUS="$D/final-cli" scripts/check.sh --fuzz >"$D/final.log" 2>&1 &&
  python3 fuzz/coverage.py --check "$D/final.log"
```

The first line of each proof log locates its private manifests. The
serial log identifies the separate Cargo log. [Coverage](../COVERAGE.md)
matched both final logs. Baseline and final each measured 136/139
fixed rules in 1,014,998 transitions, 2,749 defined cases and 10,996
native samples. All 148 rule rows agreed. There were 1,271 exact sets.
Ten bounded searches in `local_initialization` exhausted the node budget.
A [separate follow-up](LocalInit.md) proved the complete singleton set
for each original without changing the recorded search counts.
The 204 UB and 13 termination diagnostics remained model-only. The 35
historical strict compiler checks remained opt-in and were skipped.
The ordinary audit went from 1,310 to 1,313 declarations. Nine client
scripts, interface, tutorial, dependencies and
[fresh kernel replay](LogicAudit.md#fresh-kernel-replay) passed.

An isolated source copy without goal directories or Git metadata reused
Lake products and cached dependencies with a fresh Rust target. In a
cleared environment with only `HOME`, `PATH`, `LEAN_NUM_THREADS=2` and
`CARGO_NET_OFFLINE=true`, `lake build`, `python3 scripts/logic_fixtures.py --write`,
the same check without `--write` and `python3 scripts/fixtures.py` passed.
The four [logic sources](../tests/fixtures/logic) regenerated the same
Lean file. These clean replays reproduced the postfix minimum byte for
byte in C++ and Lean and checked both outcomes at the guard minimum.

```sh
EPHYRA_REPLAY=20261218:207 EPHYRA_TESTS=0 python3 fuzz/proof_campaign.py reference
EPHYRA_REPLAY=20261218:245 EPHYRA_TESTS=0 python3 fuzz/proof_campaign.py guard
```

## Storage for generated projects

The dynamic tests and the generated proofs are opt-in. Keep each
campaign's log, regression directory and executable separate. On a host
with a quota on temporary storage, use a disk-backed directory with room
for the generated imports, object files and pinned executables. For example,
set `export TMPDIR=$(mktemp -d "$HOME/theseus-runs.XXXXXXXX")` before
starting the commands in [the campaign guide](../fuzz/README.md). Keep
the directory until replay and reduction are complete.

Two library integration attempts at `f905d9b` and `a7e52c0` exhausted the
temporary filesystem's quota during native builds. The linker reported
OS error 122 even after input reduction. A local initialization case
reduced from `(15,16,0,true)` to `(15,0,0,true)` with the same issue.
Moving the temporary files resolved it. All 41 recorded seed and index
pairs passed in isolation, as did the affected groups with seed 20261218
and again with 623031 at eight draws per property. A separate full serial
run with a fresh regression directory produced the [measured
counts](../COVERAGE.md). The two interrupted runs contributed no
comparisons. A CLI relink during the dynamic inventory check similarly
required replay of `20261218:13` with a pinned binary. The replay and
both 24-draw campaigns with seeds 20261218 and 986519 passed.
