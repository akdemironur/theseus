# One job and its exported Lean files

Run from the project root after installing the requested source modules. Use the
pinned toolchain and a new directory for each run. The worker uses Lean and
leanchecker offline. The launcher checks local file digests with `sha256sum`.
It has no Python or network step.

The [active combined worker](ScopeCombined.lean) reads its result and
history from the selected entry. Use the [offline preparation](active/README.md)
and [active launcher](../../../verification/deterministic/b1_invoke.md#review-and-execution)
for this version. The commands here retain the earlier comparison and
its original pricing.

```sh
export LEAN_NUM_THREADS=1
lake env lean -j1 --run tests/framework/invoke/One.lean award "$out/award"
lake env lean -j1 --run tests/framework/invoke/One.lean erase "$out/erase"
lake env lean -j1 --run tests/framework/invoke/One.lean queue "$out/queue"
lake env lean -j1 --run tests/framework/invoke/One.lean unique "$out/unique"
lake env lean -j1 --run tests/framework/invoke/One.lean combined "$out/combined"
```

The installed imports include Theseus.Framework.InvokePlan, InvokeCell,
InvokeStore, Invoke, InvokeInstall, InvokeCompose and InvokeClient. The normal
project modules supply the Tutorial, Queue and Unique translations. To prepare
the array translation in a separate input directory, run

```sh
.lake/build/bin/theseus import tests/framework/erase.cpp "$inputs/EraseInput.lean" --name InvokeCases.erase --write
.lake/build/bin/theseus import tests/framework/erase.cpp "$inputs/EraseInput.lean" --name InvokeCases.erase
lake env lean -j1 -R "$inputs" -o "$inputs/EraseInput.olean" "$inputs/EraseInput.lean"
export LEAN_PATH="$inputs:${LEAN_PATH:-}"
```

The mixed client uses the original deterministic pair translations, public
client contracts and provider builds on LEAN_PATH. It requires CombinedBindings
for public selection and CombinedTotal and CombinedDeclare for installation,
including OwnerBindings for the owner package. Use the original flat module
names from tests/framework/clients. Its open worker does not import CombinedOpen,
CombinedLinks, CombinedRealization, any private provider or a witness. The
additional Comparison control is deliberately outside those workers.

Each job compiles its source, model if any, and audit in an isolated module
directory. The explicit arm checks the ordinary Lean declarations rendered
from the elaborated commands in a separate directory. The original statements,
proofs and binding terms are in explicit/tests/framework/invoke. Each directory
contains command arguments, environment, elapsed milliseconds, exit codes and
separate logs. The replay command in replay.json must acknowledge every
generated module once. A successful job writes checked.json after both audits
and both replays. The interpreter fuel applies only to the independent witness.
This is focused module replay. The driver assumes installed dependencies and
does not claim a clean build, fresh aggregate replay or paired speedup.

## Contracts and inputs

The expected statements and observations in expected.json were recorded before
the trials. jobs.json identifies each job, its support modules, ordered
workers and audit module. Each audit compares
independently expressed endpoints and follows kernel dependencies. Comparison
also checks signatures against the older explicit proofs. The previous
ConditionsLoop theorem is concrete, so the new open theorem is specialized at
its checked link there. For that comparison only, generate another native
import from tests/framework/erase.cpp named program in Program.lean, then
compile ConditionsLoop.lean with -R tests/framework.

| Job | Public target | Input class and charge |
| --- | --- | --- |
| award | RefSpec for every linked program, 42 | Specification-only, including both signed-fit premises |
| erase | Buffer.Contract, all lengths in range, 17 | Domain-assisted, including suffix invariant, rank and pure list laws |
| queue | Certified push, refusal and wrapped success, 0 | Domain-assisted, including the circular model, projection and mutation laws and the public API |
| unique | Indexed release retaining the target and returning empty ownership, 20 | Domain-assisted, including pointer projection, support and spatial store laws and the public API |
| combined | Open Complete, 7, exactly 19 slots and the two destructor entries in order | Contract-only open consumer over both public operation and lifetime contracts |

These are development closures after tuning. Charge the model and view files
in full, plus all imported laws and the client calculus where applicable.
The combined public calculus handles checked scalar advances, nested
two-owner transfer scopes and final observation in arbitrary sequence.
It verifies each source form against the native initial state, carries
slot counts and the ordered history, and preserves arbitrary earlier blocks.
Its limits are 64 statements and 32 candidate declaration contracts.
The body dispatcher has a 32-binder limit. The guarded store checks success
and refusal through the guarded-method rules. View conjunctions are exposed
to depth 24. The cell rule checks a pointer exchange with an arbitrary frame.

cpp_invoke takes a header, program, selected symbol, witness budget, laws
and public claim. The optional under clause identifies the public interface.
A separate cpp_install worker assembles its fields by type, with no provider
lookup for the selected role. Installation uses already verified sibling
implementations. Unique's move and assignment siblings depend on the old
low-level release effect. Its open selected body excludes that dependency
and the old public release proof. The audit explicitly checks both boundaries.
The mixed consumer variant takes the open statement and links abstract
assumptions to the named provider modules only after checking the consumer.
The normal client command remains available. Unsupported bodies stay in
ordinary Lean through cpp_invoke_body, cpp_enter, cpp_step and cpp_vc_auto.
A failed job cannot establish a counterexample.

## How the launcher checks a job

[One](One.lean) binds the job list, expectations, audit module and three
audit helpers to reviewed bytes before running the workers. Both arms share the
same support and audit sources. The explicit arm replaces each worker’s
command with the exported declarations. The launcher checks the example
profiles without passing an answer or hint to the workers.

The worker must export the expected names and declaration kinds in order.
For example, both Award and Erase produce nine declarations. A complete
Erase report cannot satisfy the Award check. A worker with an open
installation obligation must have a separate installer. The runner
checks the closing report and ordered providers, including the provider
report from the explicit file. In both arms it compares the exact
multiset of matched endpoint names from the typed checks against the
job's roles. The selection is checked through the lookup statement.
Replay must acknowledge every named module exactly once per arm. A
mismatch stops the job before it can issue a success receipt.

To test just the reader, from the repository root use

```sh
set -eu
d=tests/framework/invoke
o=$(mktemp -d)
lean -j1 -DElab.async=false -R "$d" -o "$o/One.olean" "$d/One.lean"
LEAN_PATH="$o" lean -j1 -DElab.async=false -R "$d" "$d/ProfileControls.lean"
```

[ProfileControls](ProfileControls.lean) exercises successful reads and
20 synthetic rejections. It cannot certify a job. The
[independent audit](../../../verification/deterministic/invoke-audit/README.md)
also examines the declarations behind the reports and checks source
attribution and registration. The launcher assumes trusted installed
modules and tools. It is sensitive to the printed export format and
rejects unexpected output.

## Scripted diagnostic and controls

With InvokeDiagnose installed, run

```sh
lake env lean -j1 tests/framework/invoke/Diagnostics.lean > "$out/probe.log"
lake env lean -j1 --run tests/framework/invoke/CheckDiagnostics.lean "$out/probe.log"
```

The classifier receives a source expression and residual state, with no
mutation key. Both trials use the same actual release-and-adopt statement
at examples/library/unique_b.cpp line 12, column 15. Restoring the bound
n + 6 ≤ 2^31 repairs the arithmetic residual. Restoring the single take
registration repairs the operation residual. Each left one goal, with zero
extraneous goals. The repaired trial closes, and the theorem separately
shows cpp_report and cpp_replay on the arithmetic premise. A missing
applicable rule alone cannot prove that a registration is missing outside
this controlled edit. The checker rejects a changed site, cause, excess
count and refutation flag. This scripted result makes no human-usability
claim.

Public repeats the first four callers in a provider-free module. Reach
checks the ordered mixed trace independently. Controls and ControlsCombined
exercise wrong results, stale selection, invalid or absent invariants,
missing providers, leakage, undercharge, missing premises and reversed
destruction. Only Comparison imports earlier comparison proofs.
