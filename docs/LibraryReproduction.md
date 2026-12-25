# Reproducing the library checks

The [library index](LibraryVerification.md) links the source-level
theorems and their limits. These instructions reproduce the build,
fresh translations and measurements. See [the results](LibraryChecks.md)
for the checks and limits of each library.

## Build from committed sources

Use Bash in a checkout with the [documented prerequisites](Development.md#run-the-regression-suite).
The recorded environment was x86-64 Linux LP64, Lean 4.37.1,
Python 3.14.4, rustc and Cargo 1.100.1, Ephyra 0.0.1, GCC 15.2.0 and
Clang 22.1.2. The native checks use C++20 at `-O0` and `-O2`.
The [ring configuration](Ring.md#checked-boundary) includes the
target and transitive system-header hashes. A different installation
can require fresh import evidence. Keep assertions enabled.

Use a temporary directory outside the checkout with room for several
builds. The commands below share one shell. Each campaign prints the
path to its fresh evidence directory on its first line.

```bash
set -euo pipefail
work=$(mktemp -d)
git clone --quiet --no-hardlinks . "$work/current"
cd "$work/current"
test -z "$(git status --porcelain)"
unset LEAN_PATH CARGO_TARGET_DIR EPHYRA_REPLAY EPHYRA_TESTS EPHYRA_SEED
unset EPHYRA_REGRESSIONS_DIR THESEUS THESEUS_FIFO
export CXX=g++ CLANGXX=clang++-22
(cd third_party/ring-span-lite && sha256sum -c SHA256SUMS)
lake build Iris
lake build theseus Theseus
sha256sum -c --quiet docs/LogicVersion.sha256
cp .lake/build/bin/theseus "$work/theseus"
export THESEUS="$work/theseus"
python3 scripts/library_imports.py
python3 tests/library_probes.py --native
python3 scripts/logic_tutorial.py --clean
scripts/check.sh
```

Lake resolves the [pinned dependencies](../lake-manifest.json).
The clean run started with source checkouts of the exact three dependency
commits, including Iris-Lean `2875e0d`. It reused no compiled project
or dependency modules. The separate historical build reused pinned
dependency builds and compiled the project from a Git archive.
The [upstream pin](LibraryProbes.md#reproduce)
is vendored. The native importer writes into a fresh directory and
independently verifies the committed files. The tutorial builds its own
source tree and tests a changed postcondition.

## Shared inputs

The CLI emits a complete standalone program for every translation unit.
The repository stores the repeated definitions of six families in
[`Theseus/Inputs`](../Theseus/Inputs). The files contain only lists of
functions and records. Most import `Theseus.Syntax` directly.
`RefArray` includes `mini_vector.hpp`, so its data module imports
`Theseus.Inputs.Mini` and appends its own functions and records. Each caller
keeps its own metadata, definitions, constant functions and module link.
It can be compiled without importing the library or another caller.

The [driver](../scripts/library_imports.py) checks the exact common prefix
and record layouts before sharing them. For each header and caller Lean
checks `example : savedProgram = fullTranslation := rfl` from source.
The driver also compares the literal data and program files byte for byte.
A change in the printer or the header that defeats the comparison stops
regeneration. No part of this process is used by the installed SDK.

Use `python3 scripts/library_imports.py --family Queue` to check one
family. Checking `--family RefArray` also translates the MiniVector header
and checks both prefixes against the saved MiniVector data. If that data
has changed, refresh `Mini` first. With `--write` the driver refreshes
the selected family after the equality checks. Review the source identities
and generated changes before updating the source manifest.

## Fresh kernel replay

Run this memory-intensive check separately from generated proofs.
The [audit guide](LogicAudit.md#fresh-kernel-replay) explains the trust
boundary. The temporary path makes the newly compiled audit importable.

```bash
audit_dir=$(mktemp -d)
mkdir -p "$audit_dir/tests"
lake env lean -o "$audit_dir/tests/Audit.olean" tests/Audit.lean
LEAN_PATH="$audit_dir" LEAN_NUM_THREADS=2 lake env leanchecker --fresh -v tests.Audit
```

## Opt-in campaigns

The proof driver builds the generator, imports each client and checks
the linked proof and witnesses. The Rust checks separately measure
the interpreter and scheduler. An incomplete search supplies no
exclusion evidence. No random run is scheduled.

```bash
export LEAN_NUM_THREADS=1
cargo fmt --manifest-path fuzz/Cargo.toml -- --check
cargo clippy --manifest-path fuzz/Cargo.toml --locked --all-targets -- -D warnings
python3 fuzz/proof_campaign.py --check
for seed in 20261218 8731209; do
  EPHYRA_SEED=$seed EPHYRA_TESTS=6 python3 fuzz/proof_campaign.py >"$work/$seed.log" 2>&1
done
EPHYRA_SEED=20261219 EPHYRA_TESTS=3 python3 fuzz/proof_campaign.py --boundaries >"$work/edges.log" 2>&1
first=$(head -n1 "$work/20261218.log")
second=$(head -n1 "$work/8731209.log")
edges=$(head -n1 "$work/edges.log")
python3 fuzz/proof_report.py "$first" "$second" "$edges"
log=$(mktemp)
EPHYRA_REGRESSIONS_DIR=$(mktemp -d) EPHYRA_SEED=20261218 scripts/check.sh --fuzz >"$log" 2>&1
python3 fuzz/coverage.py --check "$log"
git diff --check
test -z "$(git status --porcelain)"
```

For a fresh sample of the twelve sequential library properties and
the two-worker property, run

```bash
(
  export EPHYRA_REGRESSIONS_DIR=$(mktemp -d)
  export EPHYRA_SEED=20261220 EPHYRA_TESTS=4 THESEUS_FIFO="$PWD/fuzz/fifo-runner"
  cargo test --manifest-path fuzz/Cargo.toml --locked --test differential -- --exact \
    queue_traces reverse_slices dynamic_inventory unique_transfers list_traces mini_growth \
    tracked_moves pointer_search cursor_search cursor_trace ring_traces ref_array_exchange \
    --test-threads=1 --nocapture
  cargo test --manifest-path fuzz/Cargo.toml --locked --test concurrent fifo_histories -- \
    --exact --test-threads=1 --nocapture
)
```

## Pair the original five families

Use the original driver from `1e6bdb6` with its own executable. This
comparison starts after the [earlier scalar repairs](Ephyra.md#paired-measurements).
The driver's `--before` flag targets that earlier experiment.
The comparison here matches the same replay points, actual C++ bytes,
shapes, specifications, fixed observations, complete model sets and
witness counts. Each set of native results must satisfy its own oracle.

```bash
mkdir "$work/baseline"
git archive 1e6bdb6 | tar -xf - -C "$work/baseline"
(
  cd "$work/baseline"
  unset THESEUS THESEUS_FIFO
  lake build
  for seed in 20261218 8731209; do
    EPHYRA_SEED=$seed EPHYRA_TESTS=6 python3 fuzz/proof_campaign.py >"$work/old-$seed.log" 2>&1
  done
)
python3 fuzz/proof_report.py "$first" "$second" --baseline \
  "$(head -n1 "$work/old-20261218.log")" "$(head -n1 "$work/old-8731209.log")"
```

## Build and focused results on 2026-12-19

The implementation and public audits were in `96bcec3`. The measurements
use `0bf3078`, which added the regeneration check. The scope clarification
in `2af20e9` changed the hash of `docs/Logic.md` in the version manifest.
The report reader arrived in `dadf17a`. The CLI digest in
the clean run and the working tree was
`112cc4e7db5660ef0bed18446a0c15992c2ba0de37d5c7e7c8c9710d34920ab7`.

* All 3,844 project build jobs completed. All 30 native library imports
  regenerated identically. The five [probe results](LibraryProbes.md)
  matched in all 20 native executions, including 20 and 50 on the
  unchanged upstream source. The clean tutorial checked the two new
  header clients returning 42 and 72, including the stale-score control.
* The ordinary suite passed. It checked 3,985 declarations and 23 proof
  scripts, the exact signatures, dependency boundaries and the existing
  CLI regressions. A new `tests/Audit.olean` passed the same axiom check.
  `leanchecker --fresh -v tests.Audit` then replayed it and its imports
  from an empty kernel environment and exited with status 0. The allowed
  axioms remain `propext`, `Classical.choice` and `Quot.sound`.
* Rust formatting, Clippy with warnings denied and generator, diversity,
  shrink and replay checks for all 16 proof families passed. The complete
  serial comparison at seed 20261218 passed. The [measured rule table](../COVERAGE.md#measured-step-rules),
  outcome counts and proof inventory matched `coverage.py --check`.
* Seed 20261220 gave 48 draws across twelve sequential properties,
  with four distinct draws per property and zero discards. The 84 fixed
  cases brought this to 132 defined cases and 528 native observations.
  There were 59 complete depth-first and 25 complete coalesced
  comparisons. Another 51 depth-first searches reached their node
  limits. Three ring cases used both modes, so the search counts
  overlap. The FIFO property checked eight sources, eight histories,
  124 scheduled prefixes and 32 native observations separately.

## Generated proofs on 2026-12-19

All three campaigns exited successfully. Each of the 309 cases imported,
linked and passed its kernel proof and dependency audit on the first
attempt in this reproduction. No case needed a manual edit, no eligible
input remained unproved and no model-only test is counted here.
The driver generated 221 separate open library callers, including 201
that linked a header. The remaining 88 cases use the original scalar,
loop and guard interfaces. The 1,236 native runs are four observations
per case.

| Seed | Draws | Extra boundaries | Distinct sources | Shapes | Audited | Witnesses | Controls |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 20261218 | 96 | 0 | 96 | 58 | 96 | 105 | 71 |
| 8731209 | 96 | 0 | 96 | 66 | 96 | 103 | 71 |
| 20261219 | 48 | 69 | 117 | 86 | 117 | 131 | 71 |
| Combined | 240 | 69 | 308 | 138 | 309 | 339 | 213 |

Distinct sources count generated C++ files by SHA-256. The same guard
with saved value 97 occurred twice. The [report](../fuzz/proof_report.py)
counts each family's normalized structures separately. The 240 draws
cover 239 sources and 114 shapes. The 69 fixed cases cover 69 sources
and 63 shapes, some shared with the draws.

| Family | Cases | Sources | Shapes | Witnesses | Controls |
| --- | ---: | ---: | ---: | ---: | ---: |
| reference | 17 | 17 | 5 | 17 | 15 |
| branch | 18 | 18 | 4 | 18 | 0 |
| framed | 17 | 17 | 5 | 17 | 6 |
| loop | 19 | 19 | 2 | 19 | 3 |
| guard | 17 | 16 | 1 | 34 | 3 |
| reverse | 20 | 20 | 13 | 20 | 12 |
| queue | 20 | 20 | 18 | 20 | 15 |
| dynamic | 21 | 21 | 12 | 21 | 15 |
| unique | 19 | 19 | 5 | 19 | 15 |
| list | 19 | 19 | 4 | 19 | 15 |
| search | 23 | 23 | 8 | 23 | 21 |
| ring | 20 | 20 | 6 | 20 | 18 |
| refarray | 20 | 20 | 14 | 20 | 24 |
| mini | 19 | 19 | 4 | 19 | 18 |
| history | 19 | 19 | 19 | 19 | 18 |
| fifo | 21 | 21 | 18 | 34 | 15 |

All 288 sequential outcome sets matched exactly, including 78 using
coalescing. The 17 [guard clients](../DISAGREEMENTS.md#d2--two-allowed-argument-orders)
have two witnesses each. The 21 concurrent clients provided 34 scheduled
paths, one per permitted size per case. The four one-command pairs
also matched exhaustive sets totaling 36 histories. Longer scripts
checked selected paths and the symbolic proof. No exhaustive scheduler
claim is made for those scripts. See [D72](../DISAGREEMENTS.md#d72--the-first-worker-launched-can-acquire-the-mutex-last)
for the permitted mutex orders.

The [driver](../fuzz/proof_campaign.py) paired controls with the first
draw of each applicable family. The 114 import rejections cover stale
sources, edited identifiers, headers, nested dependencies and selection
files. The other 99 are checked proof controls. The generated ring proofs
use literal pushes followed by a pop. The [hand proofs](Ring.md) and
[trace checks](../fuzz/tests/differential/ring.rs) additionally cover
named values, observation, drainage, reuse and traversal across wrap.

On the matching five-family corpus, `1e6bdb6` and `0bf3078` each checked
60 draws, 59 sources, 15 shapes, 60 complete model sets, 240 native
observations, 60 proofs, 72 witnesses and 18 controls. Every pair matched
the criteria above. These current cases are already included in the
combined table. The [serial Rust measurements](../COVERAGE.md#current-measurements)
use a separate denominator and retain their incomplete searches.
