# Checking both installation paths

The [workflow adapter](b1_workflow.py) has a planning command for the build
and all eight package jobs. It assigns one serial job per installation,
including each extra trial and pass if a comparison is promoted to a decision.
The reviewed plan separately supplies the [registry command](b1_registry.md).
All command descriptions come from the trusted revision. The checkers read
supplied evidence as data.

```sh
v=verification/deterministic
python3 -IB "$v/b1_workflow.py" installations "$release" "$snapshot" "$scope" "$root" --pin "$scope_pin"
```

Use the external root and [scope](b1_coverage.md) that own the workflow.
Insert jobs by obligation key in the order of the reviewed series. The
supervisor owns process launch, resource limits, sealing, isolation and failure
records. For every successful job create its output folder exclusively, keep
the authenticated records immutable and retain the SHA-256 of `receipt.json`
outside that folder. Use one system monotonic clock in nanoseconds. The
[workflow receipt](b1_workflow.md) names each prerequisite exactly once.

## Build and registry

[Current build](b1_current_build.py) uses the source inventory and the three
commands in the released current-build stage. Keep the original canonical
[prebuild disk receipt](b1_snapshot.md) as `current-build/prebuild.json`.
Pin it independently before preparing dependencies. Before the first build
child, time `preflight(folder, src)`. It checks the prebuild receipt, source
modes, dependency manifest, tools and absence of existing products.
Create `tmp` and `regressions-0` through `regressions-2` under the folder.

Run the descriptors from `steps(folder)` in order. Preserve each merged raw
stream as `000.log` for Iris, `001.log` for the project and `002.log` for
the version check. Save the descriptors in `commands.json` with additional
fields `startNs`, `endNs`, `peakKiB`, `exit` and `sha256` for the command
interval, peak RSS, exit code and stream digest. Copy the built CLI to
`folder/theseus` as a separate executable. The stage interval covers the
preflight, children and copy. Use `supervisor` to construct its receipt.

Compare the verified `prebuildSha256` with the preparation pin before the
registry runs. After authenticating the registry, `barrier` compares the
source plan, tools, project object inventory and time order. Dependency
object inventories remain separate. The verifier checks the object format
and pinned version prefix as well as the digests. Earlier file absence,
external dependency provenance and the authenticity of binaries depend
on supervised preparation.

## Package records

| Case | Installation order | Selected normal results | Claims with controls | Named modules | Children |
|---|---|---|---:|---:|---:|
| install-a | A | Step 4, refusal 10 for each implementation | 6 | 26 | 39 |
| install-b | B | Transfer 12, recovery 18 | 6 | 24 | 31 |
| install-ab | A, B, Both | AB 7 | 24 | 84 | 111 |
| install-ba | B, A, Both | BA 7 | 24 | 84 | 111 |

These are expected records. Both combined jobs verify both include orders.
The checker follows quoted headers and checks the selected entry against
the installation order. The result 7 alone cannot distinguish them.
Each row has a source-package arm and a plain Lake arm. On each side,
`streams(folder, name)` in [b1_packages.py](b1_packages.py) locates the
raw stdout and stderr files. For each ordered command preserve `name`,
`argv`, `startNs`, `endNs`, `exit`, `stdout` and `stderr`. The last two
are file digests. Keep all failures separately. A successful receipt requires
every child to succeed.

**Source package.** Create `bundles` and stream parents. Use the reviewed
environment at the project root. Follow `steps(folder, case)` to create and
install each source bundle, verify the assembled consumer and collect the
physical occurrences. Each installer uses the same target project. Its first
invocation creates the project. Only the verifier creates `build`.
The supervisor seals the resulting three trees. `check_source` compares
bundle bytes and declarations with the authorized source, rechecks role
visibility, translation readback, claims, raw observations and named replay.

**Plain Lake.** After registry validation the supervisor can call
`stage_sdk(root)` from [b1_plain.py](b1_plain.py) once. Charge this copy
separately. It selects the CLI, toolchain pin, dependency libraries and
project objects in the transitive import closure of the public bundles,
native declarations and audit tools. The current closure has 227 Theseus
modules. It excludes the application namespace and all producer test objects.

For each slot, `expected` derives a source kit from the pinned recipes.
`steps(folder, item)` supplies the exact working directories, environments
and arguments. [The exporter](plain_lake.py) prepares the kit on the producer
side. Compare its file inventory and manifest with `setup(item)` before
executing any copied script. The supervisor must make the producer unavailable
during consumption. `first` copies the providers in order. In a combined
job `add` installs the client and audit inputs. The consumer runs `lake env`
in its own project. It invokes the native translator, Lean and named replay
directly with the approved per-role paths. The observer runs separately.

For plain Lake record `cwd`, `env` and `snapshot` on each step as well.
Snapshot the kit after preparation, the project after each install, and the
full build after verification and observation. The first install's inventory
must be observed before the additional client arrives. `check_plain` uses
local copies of the [audit readers](package-audit/README.md) with only the
support roots and native CLI redirected. It checks all these inventories,
the SDK contents and the nested command costs.

## Interpretation and checks

The workflow matches each case, protocol, trial and pass across both arms.
It compares statement locations, roles, results, include orders, child and
module counts and credit. A change to a previously inspected receipt during
another prerequisite check invalidates the observation. The controller
must keep the whole submission sealed throughout review.

`ownerMs` and `roleMs` partition the same child time. The enclosing intervals
also include that time. Charge each operation once. The additional installation
precedes the only compilation here. This measures copying a client and
attributes its verification work inside a full compilation. A warm incremental
build requires separate evidence. Host isolation, negative installations,
individually fresh replay and complete acceptance remain separate obligations.
No reader grants body credit from an acknowledgement.

```sh
v=verification/deterministic
for x in b1_current_build b1_packages plain_lake b1_plain b1_workflow
do
  python3 -IB -W error "$v/test_$x.py" -v
done
```

The 60 tests cover 9 build, 11 source package, 7 exporter, 16 plain receipt
and 17 workflow cases. They block child processes and use synthetic observations.
The workflow suite also assembles the four real source kits in temporary
directories and compares every installation snapshot with an independent
reconstruction. No compilation or timing claim follows from this test.
