# Clean framework reproduction

[The acceptance driver](../scripts/framework_accept.py) is opt-in. It
runs heavy checks one at a time. A full run can take many hours and
needs substantial disk space for two builds, generated modules, native
observations, fresh replay and logs. Use an otherwise idle Linux host
with the [launch toolchain and profile](FrameworkProtocol.md). Check the
[trust boundary](LogicAudit.md) before running either a checkout or its
compiled proof objects.

**Two gates are pending.** The [stage list](../scripts/framework_accept_plan.py)
reserves transfer checking and additional capability campaigns. It does
not yet implement them. Completing the listed stages checks the implemented
subset. An unrestricted run or check returns status 2 until all gates
are implemented and pass.

## Start and resume

Run at the root of a Git checkout with the launch commit in its ancestry
and the reproduction scripts committed. The driver selects HEAD. Use a
new output directory outside that checkout. Keep it at the same absolute
path when resuming. No campaign is scheduled.

```bash
set -euo pipefail
python3 -B scripts/framework_accept.py plan
python3 -B tests/framework_accept.py
work=$(mktemp -d)
run="$work/reproduction"
python3 -B scripts/framework_accept.py run "$run" --through pins
python3 -B scripts/framework_accept.py check "$run" --through pins
```

This first step checks out sources and validates dependencies. It
runs no generator and builds no project. Continue explicitly for the
implemented stages, including the reserved final draw. Keep that seed
unused through development.

```bash
python3 -B scripts/framework_accept.py resume "$run" --through tables
python3 -B scripts/framework_accept.py check "$run" --through tables
cat "$run"/*-tables/comparison.md
```

For full acceptance use `run` without `--through` on a new directory and
`check` without `--through` afterwards. Exit 0 with `--through` means only
the named prefix was required. A failed command, missing successful
stage, changed input or invalid report causes an error. Resolve it before
proceeding. Keep the entire output directory, including failed attempts.

* The default source cache is `.lake/packages` in the starting checkout.
  Alternatively pass `--packages /path/to/packages` to `run`. It must
  contain Git checkouts of `iris`, `batteries` and `Qq` with the manifest
  revisions available. The driver makes independent local clones at the
  exact pins and verifies their origin URLs, clean state and absence of
  compiled objects. It builds with Lake's download cache disabled. Install
  the pinned Lean toolchain, GCC, Clang, Rust, Clippy and rustfmt in
  advance. Cargo runs offline using its local registry and the locked
  source crates. Populate that registry before starting, for example with
  `cargo fetch --locked --manifest-path fuzz/Cargo.toml`.
* The current arm is a detached clean clone. The legacy arm uses a Git
  archive of `8772193d19f1f150ca49e62bc7a63001c370762a`, checked against
  the frozen tree. The original working tree contributes no untracked
  files, previous project builds or generated answers. Both arms verify
  the Lean and Cargo pins and both upstream ring files. The initial
  builds are cold project and dependency builds. Subsequent measurements
  use those dependencies, new output directories and pinned CLI copies.
  OS and installed toolchain caches are outside this comparison.
* The driver records version strings, host resources, the environment,
  input hashes, arguments, exit status, elapsed time, peak child RSS and
  evidence digests in `ledger.json` and the numbered stage directories.
  Each command has a separate log and regression directory. Neither
  campaigns nor kernel replays overlap. Lean defaults to one thread.
  The central fresh replay uses two.
* `check` validates the ledger, current trees, saved commands, raw evidence
  digests and derived counts. It reconstructs the tables for comparison
  with the saved text. It performs no new proof, generator or timing run.
  `resume` performs those same checks on the successful prefix, then
  creates a new attempt directory for each remaining stage. Previous
  successes retain their original timings. Never count them again.
* A stopped stage can be retried only if both trees, including build
  outputs, still match the checkpoint. Ensure no interrupted jobs remain
  active. If a partial build, a source edit or a toolchain change invalidates
  the checkpoint, preserve the evidence and restart in a new directory.
  These local digests detect drift. They do not authenticate a deliberately
  rewritten ledger.

## What the stages check

| Group | Evidence |
|---|---|
| Both builds | Pinned dependency sources, independent Iris and project builds, version manifests and CLI digests |
| Translation and tutorial | Fresh and read-only native imports for every checked-in generated module, byte comparisons, native probes, clean tutorial and both external driver examples on a PATH without Python |
| Ordinary checks | Full deterministic suite, current axiom inventory, contracts, links, controls, source and registration audit |
| Rust and generators | Formatting, Clippy with warnings denied, all 16 generator, shrinker, diversity and replay checks, frozen draw manifest |
| Central replay | New `tests.Audit` object and complete resolved import inventory, including every framework and application module, followed by `leanchecker --fresh` |
| Synthetic replay | Two intentionally conflicting synthetic cases, a fresh root, and rejection of altered or incomplete evidence |
| Differential | Serial `scripts/check.sh --fuzz` with seed 20261218, four exact Rust invocation counts and `fuzz/coverage.py --check` against the full log |
| Fixed comparison | 21 tasks, 27 targets per arm with fresh and repeat elaboration. The meter checks theorem roles, statuses, fresh imports, links and audits. Run and regenerated reports must match |
| Cost and stress | [Two cost scopes](FrameworkCosts.md), calibration, separate infrastructure and supplementary caller costs, and all 40 paired [stress measurements](Stress.md) |
| Original proof campaigns | Seeds 20261218 and 8731209 with six draws per family, 20261219 with three draws and 69 edges. Check all 309 inputs by key and digest, 339 witnesses, 213 controls and 1,236 native observations |
| Framework campaigns | Recheck all 309 frozen rows in six groups, then seed 71849361 with six draws per family. Retain automatic and assisted classes, failed attempts, overlaps, execution modes and the original per-family timings |
| Generated replay | All 618 paired cases and a separate group of 96 fresh cases. Check every submitted module against imports, then a fresh root per group with the common dependency union and one representative. See [GeneratedReplay](GeneratedReplay.md) for the precise distinction |
| Tables | Matched timings by task, mechanical and authored tokens by family, medians and generated outcomes, plus final Git diff and status checks |

The stage checks consume the committed manifests and reports. A changed
inventory requires a new reviewed revision and a new run. Keep prior draws
and timings separate. If the coverage check fails, inspect the serial log
before updating any published measurement. The driver never changes
published tables in the source tree.

## Extending the gate list

Implement the transfer and extension procedures in the public stage plan
after their inputs and eligibility rules are fixed. Each needs explicit
commands, expected cases and controls, independent report validation and
the relevant proof replay. Give separate stages to the first frozen
observations and any later repairs. Add the stages to the ordered plan
and tests, then remove only the corresponding pending item. A historical
checkpoint with a different plan or driver cannot resume as a new run.
