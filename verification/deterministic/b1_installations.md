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
raw stdout and stderr files. Each step supplies `(name, cwd, env, argv)`.
Record the absolute working directory as a string and the exact environment.
Preserve these four fields, `startNs`, `endNs`, `exit`, `stdout` and `stderr`. The last two
are file digests. Keep all failures separately. A successful receipt requires
every child to succeed.

**Prepare two consumer SDKs.** After registry validation call
[`b1_sdk.stage_sdk`](b1_sdk.py) once for each arm, passing
`(root, b1_sdk.PLAIN)` and `(root, b1_sdk.SOURCE)`. Retain the two returned
pins independently and charge both copies as setup. These are fresh copies
of the CLI, toolchain pin, dependency libraries and required project objects
from the reviewed current build. Both use the same support closure from the
public bundles, native declarations and audit tools. Neither contains any
producer test object or application module. Only `source-sdk` adds the files
read by `SourcePackage.pins` and the [observer](package-audit/Occurrences.lean).
Each reader checks its own complete SDK and loads Python audit code solely
from the trusted checkout.

The supervisor must prevent consumer access to the producer, the other SDK
and any earlier trials after creation or export. Check each SDK pin against
`b1_sdk.check_sdk(root, kind)` before use and keep it immutable. The reader
checks recorded files, paths and environments. Filesystem isolation still
requires the supervisor.

Call [`produce`](b1_consumers.py) with the reviewed slot, job, review pin,
independently retained SDK pin and supervisor callback. The callback
`invoke(step, stdout, stderr)` runs one child with the exact descriptor
and returns its exit code. Grant access to the checkout only for steps
marked `producer`. The controller checks command identity and sources
before launch, verifies each created and installed bundle before the next
step, and validates the complete installation before verification. It
checks the SDK again after observation and reopens the result with the
corresponding reader before returning a receipt digest. The supervisor
must keep failed steps, timeouts and validation failures outside the
success ledger. Charge the outer preparation and validation time separately.

**Source package.** The controller creates `bundles` and stream parents. Follow
`b1_packages.steps(folder, case)` with exactly the supplied working
directories, environment dictionaries and argument lists. Only `create-*`
runs at the producer. All `install-*`, `verify` and `occurrences` steps run
in `source-sdk` via `lean -j1 --run`. The explicit `LEAN_PATH` consists of
the four SDK roots in the order required by
[SourcePackage.lean](../../scripts/SourcePackage.lean) and the pinned Lean
library. Use the command supplied for `verify` in the reviewed job. Do not
load the producer's Lake environment during consumption. Each installer
uses the same target project. Its first invocation creates the project.
Only the verifier creates `build`.

For each successful slot seal the object from
`b1_packages.supervisor(folder, case, job, review_pin, lo, hi, records, sdk_pin)`
as `receipt.json`. The `theseus.b1-source-package/2` receipt records the
source SDK pin and working directory and environment per step. The supervisor
seals the bundles, project and build. `check_source` compares bundle bytes
and declarations with the authorized source and checks visibility, native
readback, claims, raw observations and named replay against the consumer SDK.

**Plain Lake.** Use `plain-sdk` for this arm.
For each slot, `expected` derives a source kit from the pinned recipes.
`steps(folder, item)` supplies the exact working directories, environments
and arguments. [The exporter](plain_lake.py) prepares the kit on the producer
side. Compare its file inventory and manifest with `setup(item)` before
executing any copied script. The supervisor must make the producer unavailable
during consumption. `first` copies the providers in order. In a combined
job `add` installs the client and audit inputs. The consumer runs `lake env`
in its own project. It invokes the native translator, Lean and named replay
directly with the approved per-role paths. The observer runs separately.

For plain Lake record `snapshot` on each step as well.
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

In both arms `ownerMs` and `roleMs` partition the same `childMs`. Attribute
each translation write, check and compilation to its package. The four audit
tools, generated scope and aggregate replay are shared. For combined jobs
compare `ownerMs["Both"]` and the separately measured `elapsedNs` for
`install-Both` or `add`. The latter includes copying the audit inputs in
the plain arm. The enclosing verification intervals include all child time.
Charge each operation once. The additional installation
precedes the only compilation here. This measures copying a client and
attributes its verification work inside a full compilation. A warm incremental
build requires separate evidence. Host isolation, negative installations,
individually fresh replay and complete acceptance remain separate obligations.
No reader grants body credit from an acknowledgement.

```sh
v=verification/deterministic
for x in b1_current_build b1_sdk b1_packages plain_lake b1_plain b1_consumers b1_workflow
do
  python3 -IB -W error "$v/test_$x.py" -v
done
```

The 79 tests cover 9 build, 5 SDK, 14 source package, 7 exporter, 17 plain
receipt, 10 consumer and 17 workflow cases. They block child processes
and use synthetic observations. The consumer suite exercises all eight
base bindings against the public source files. It replaces SDK checks and
the two inner verification reports with fixtures. Its controls include a
changed header or source, early installation, unexpected object, observer
write, failed child and timeout. The workflow suite assembles the four
real source kits in temporary directories and compares every installation
snapshot with an independent reconstruction. These tests establish no
compilation or timing result.
