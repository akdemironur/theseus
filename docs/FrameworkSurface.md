# Auditing the public proof scripts

Run these commands at the project root with a current build. The optional
JSON report contains source digests, line numbers, direct dependencies,
counts of reachable declarations, registrations used and a separate list
of machine details found in supporting rules.

```sh
lake build theseus Theseus
python3 -B scripts/framework_surface.py --report /tmp/theseus-surface.json
python3 -B tests/framework_surface.py
python3 -B tests/framework_audit.py
```

## Coverage

The scanner uses the full comparison plan, its adapters and links, and
the additional caller and link pairs in the cost policy. It also checks
all application theorems invoking `cpp_client`, `cpp_verify`, `cpp_enter`,
`cpp_unwind` or `cpp_boundary`, plus other application entry points
listed by name in the script. The report indexes every `cpp_*` token in
application modules. Invocation counts include occurrences in assisted
proofs. They do not measure first-attempt success.

At the initial audit, the 21 tasks and 27 target rows together with
links and additional examples covered 123 distinct declarations and
58 application invocations. None contained the checked patterns for
literal coordinates, numeric declaration IDs, physical block numbers,
executable syntax construction or machine instructions. Two contextual
matches merit explanation.

* `Rebuild.implementation` uses `Syntax.loop` to identify a cleanup obligation.
* `Restoration.destructor_spec` proves a symbolic reference and frame fact
  using `HasInt` and `putInt`. It still needs a manual resource argument.

The scan also covered 39 fixture files, including 70 common invocations
with both expected successes and expected failures. It records five
lower-level fixtures for source patterns or machine-rule contexts
separately in `rule_tests`. None can contain the common invocations. In
`Scoped.lean`, the synthetic shadow primitive after the client tests is a
parser control. The scanner checks that the client invocations precede it.

With the [call-sequence controls](../tests/framework_series.py) in the
suite, the same 21 tasks and 27 target rows now cover 128 declarations
and 62 public invocations including the additional applications and links.
The scan also checks 44 additional fixture files and 58 registrations.

## Registrations and support

The query imports the built application and framework modules and reuses
the kernel-term walker from `verification/Ranges.lean`. It follows types,
values including opaque and private helpers, and inductive constructors.
For each matched claim and adapter it checks the plan's excluded terms and
transitive module barriers. The independent proof and axiom checks in the
acceptance suite remain necessary.

The initial query found 21 operation labels, two ledger providers, one
initializer and 19 application instances, including automatically derived
instances. It checks each registered dependency tree against original
targets, migrated bodies, linked results and concrete callers. The
`SeekClient` and `Series` interface instances use their generic open
`verify` proofs. These are family-specific schemas. The source scan also
lists local attributes and procedural registrations. The reviewed
`CircularMode` extension selects a local contract for the same program and
dispatches to the circular protocol interpreter. Changes to procedural
hook signatures require review.

Machine details remain in supporting proofs. For example, the
`RestoreDispatch` initializer specializes a layout with addresses 2 and 3,
and `CircularFocus` names blocks 1 and 2. `Series.entry` in `Series/Run.lean` describes the
expected executable shape. Search maps positions in the earlier syntax
schema to imported positions and checks the matched definitions. Literal
labels in that schema therefore remain visible. The report keeps these
dependencies in `support` and their source locations in `details`.
Application-specific work belongs in the cost analysis even when hidden
behind a short proof command.

These are text diagnostics over declaration ranges with comments removed.
A match can be a pattern or projection. Computed constants and elaborator
choices require manual review. Global labels and instances are queried
from Lean, while local attributes and procedural hooks are inventoried
from source. The scanner does not infer the intent of arbitrary Lean
metaprograms. Imported program data is listed separately and checked by
the native import suite. Runtime-generated clients have their own proof
and invocation audits.

The registration control compiles a temporary Lean module containing a
private opaque alias of the original reference implementation proof,
exposes it through a `cpp_operation` theorem and checks that the registered
dependency walk rejects it. An unrelated registered proof must pass.
The companion audit tests an opaque helper, a dependency in a private
type and an excluded module import.
