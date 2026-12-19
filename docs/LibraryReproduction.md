# Reproducing the library checks

The [library index](LibraryVerification.md) links the source-level
theorems and their limits. These instructions reproduce the build,
fresh translations and measurements. See [the results](LibraryChecks.md)
for the checks and limits of each library.

## Build from committed sources

Use Bash in a checkout with the [documented prerequisites](../README.md#verify-and-reproduce).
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
lake build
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

Use the original driver from `d6a2bdd` with its own executable. This
comparison starts after the [earlier scalar repairs](Ephyra.md#paired-measurements).
The driver's `--before` flag targets that earlier experiment.
The comparison here matches the same replay points, actual C++ bytes,
shapes, specifications, fixed observations, complete model sets and
witness counts. Each set of native results must satisfy its own oracle.

```bash
mkdir "$work/baseline"
git archive d6a2bdd | tar -xf - -C "$work/baseline"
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

The implementation and public audits were in `3aeb319`. The measurements
use `2eba136`, which added the regeneration check. The scope clarification
in `d81e32e` changed the hash of `docs/Logic.md` in the version manifest.
The report reader arrived in `5c7e750`. The CLI digest in
the clean run and the working tree was
`112cc4e7db5660ef0bed18446a0c15992c2ba0de37d5c7e7c8c9710d34920ab7`.

* All 3,844 project build jobs completed. All 30 native library imports
  regenerated identically. The five [probe results](LibraryProbes.md)
  matched in all 20 native executions, including 20 and 50 on the
  unchanged upstream source. The clean tutorial checked the two new
  header clients returning 42 and 72, including the stale-score control.
* The ordinary suite passed. It checked 3,985 declarations and 23 proof
  scripts, the exact signatures, dependency boundaries and the existing
  CLI regressions. Rust formatting, Clippy with warnings denied and
  generator, diversity, shrink and replay checks for all 16 proof
  families passed.
* Seed 20261220 gave 48 draws across twelve sequential properties,
  with four distinct draws per property and zero discards. The 84 fixed
  cases brought this to 132 defined cases and 528 native observations.
  There were 59 complete depth-first and 25 complete coalesced
  comparisons. Another 51 depth-first searches reached their node
  limits. Three ring cases used both modes, so the search counts
  overlap. The FIFO property checked eight sources, eight histories,
  124 scheduled prefixes and 32 native observations separately.

During a separate check of the original workspace, Cargo accepted an
old test executable after the [interrupted build](LibraryChecks.md#interrupted-checks-and-reliable-replay).
`--no-run` passed but `--list` exited on signal 11. The binary had only
8 MiB of disk blocks for a 131,666,080-byte file. After isolating it,
Cargo detected a corrupt incremental dependency graph and rebuilt.
The new 258-test list matched the clean checkout byte for byte.
`tracked_moves` replay `623231:0` and its four fixed cases passed.
This was an infrastructure failure. The clean checkout had its own target
directory throughout.
