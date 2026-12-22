# Public invocation inputs and registrations

[Inspect the earlier worker environments](availability.md) to separate
available declarations from proof dependencies and check which registration
sites have an unchanged source review.

This focused extension of [the framework surface audit](../../../docs/FrameworkSurface.md)
examines the five public [invocation jobs](../../../tests/framework/invoke/README.md).
It reads both completed arms in place. Use trusted local jobs with their original
absolute paths and installed Lean dependencies still available. The first command
uses Lean to read the workers independently. It compiles one small registration
control. The two Python readers can then run on the same records without Lean
proof sessions. The comparison does not execute the public jobs again.

Add `--scope` to each of the three commands for the
[active combined job](../applications/costs/scope.md). Its
[launcher](../../../tests/framework/invoke/active/One.lean) uses
`active/jobs.json`. The open and installation proofs use the selected
entry and constructor. The audit checks equality with the original
contract and excludes dependencies on the earlier literal definitions.
The mode adds two rejection checks for a hidden old dependency and a
provider import into the open proof.

From the repository root set `jobs` to the output directory used by
`tests/framework/invoke/One.lean`. Set `records` to a new external directory.
The five paths are positional in `jobs.json` order.

```sh
tools=verification/deterministic/invoke-audit
python3 -B "$tools/probe.py" "$records" \
  "$jobs/award" "$jobs/erase" "$jobs/queue" "$jobs/unique" "$jobs/combined"
python3 -B "$tools/audit.py" "$records" --report "$records/surface.json"
python3 -B "$tools/tests.py" "$records"
```

The first command prefixes one import to `Probe.lean` for each of the eight
worker modules per arm. Each uses the worker's recorded search path with the
pinned compiler and one thread. The probe follows [the original walker](../../Ranges.lean)
through types, values, private and opaque helpers and constructor dependencies,
including the flat modules used by the pair packages. It records module
imports, source ranges, declaration ownership, duplicate occurrences, active
`cpp_*` labels, application and worker instances, and the project macro,
command, tactic and term handlers visible in each worker environment.

The independent reader checks the statement profile digest, expected job
order, worker visibility, original sources, exported syntax, explicit files,
named roots, endpoint logs and replay inventories. It compares both graphs
including declaration providers, type and value dependency sets, import order
and handler order. These checks cover **47 named roles per arm**. The
handwritten `clear`, `entries` and `contract` definitions are charged as inputs.
Only the first four jobs have a body role. Queue, Unique and Combined have
separate installation workers. In both arms all source commands, rendered
declarations and installation arguments are retained in the report.

| Job | Visible input | Additional audited support |
| --- | --- | --- |
| Award | Signed-fit reference contract | Scalar client and header dispatch |
| Erase | Length bound and zeroed result | Suffix law, rank and list reasoning |
| Queue | Certified push on the circular view | Projection and mutation lemmas, public interface instance, four sibling operations |
| Unique | Release on the owner view | Pointer store law, ledger, ten public operation labels and eight installation arguments |
| Combined | Two public interfaces and lifetime contract | Three public sequence hooks, two literal destructor entries and nine installation arguments |

For Queue the open caller reaches the public interface instance. For Unique
it reaches the ledger and nine of the ten operation labels. The move label is
available but absent from this caller's kernel term. The low-level release
law occurs in installed sibling proofs and is excluded from the new release
body. Combined imports public selection for both orders. Its proof uses the
A-first executable and transported B destructor. The open caller precedes
its witness in the same module. The graph independently excludes the witness
from the caller, operation proofs and universal results.

Each report separates the registration list from the registrations occurring
in a kernel closure. The original source diagnostics run on the invocation
and each expanded declaration, with supporting code reported separately.
Import lines are handled by the module graph because the legacy machine
instruction regex also matches the word `invoke` in module paths.
The combined preamble explicitly names blocks 11 and 6 in the required
history. The support modules include statement patterns, physical state,
frame and cleanup rules. Charge this supporting work in full. A single
command does not establish an author-effort reduction or an unassisted run.

The control registers a private opaque forwarding path to the actual
`Award.safe` theorem. The checker requires rejection with the exact hidden
dependency and accepts an unrelated tag. Seven additional in-memory controls
cover shadowing, a deleted label, changed dispatch order, a leaked provider
import, a wrong declaration owner, a witness in an open caller and unequal
arm dependencies.

The graph covers project declarations. It excludes the standard library,
Lean, Lake and third-party internals as in the original surface audit. The
six generated library modules and flat native modules remain program inputs.
This report does not establish their freshness. It reports shared imported
duplicate occurrences and rejects ambiguous worker payloads, claims and
registrations. The query follows the name-resolved copy for other imports.
Separate raw occurrence audits, fresh kernel replay, axiom checking and
native input validation remain necessary. Registration visibility alone
does not establish that a tactic tried a particular rule. The original
framework surface gate remains separate.
