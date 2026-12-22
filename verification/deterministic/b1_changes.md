# Changed source and getter selections

[The source generator](b1_versions.py) applies the matrix's 11 edits
to A and eight to B. Each library has two histories. Independent steps
start at the original headers and chronological steps retain every
previous edit. One revision has six header files. All three units read
those same files in the single-library or combined inclusion order.

[The reader](b1_changes.py) derives the 152 maintenance roles from the
reviewed public policy. `plan(src, matrix, slots, files, routes)` checks
the four seeds and 38 effective versions. It replays quote-include
probes including misses, checks changes to the root order, tracks the
policy edits and checks the exact input and immediate predecessor in
each arm. All four arms must agree on the version under comparison.
The earlier [five-version demonstration](maintenance/history.md) has
different edits. Its results remain separate. The [signed count](b1_count.md)
and [owner reset](b1_reset.md) proofs check enclosing operations on
selected versions in addition to the getter.

## Four valid replacements

Each row uses the imported single-library program and both aggregate
programs. The headers in the chronological rows include all earlier
edits. Only the final replacement in each row was exercised in this
development check. Counts refer to printed theorem reports and named
kernel acknowledgements, including `InvEvidence`.

| Variant | Actual expression | Layout | Rule for the expanded VC | Reports | Modules |
|---|---|---|---|---:|---:|
| A independent | `value + 0` | Value at 0 | Fallback instance | 24 | 11 |
| A chronological | `value + 0` | Value at 0 | `Version.selectedRead` | 24 | 12 |
| B independent | `*(&ptr)` | Pointer at 0 | Fallback instance | 26 | 11 |
| B chronological | `*(&ptr)` | Tag at 0, pointer at 8 | Fallback instance | 28 | 11 |

A uses the accumulator bound and proves signed addition under both
argument orders. B dereferences the address of the live slot that
stores the pointer. The stored value can be null. For a held object
the resources also contain the target. The wide receiver takes 16
bytes with alignment eight and retains the tag and its ownership.

[The public client](../../tests/framework/maintenance/MaintenanceClient.lean)
uses the getter twice under an arbitrary caller frame with ordinary
continuation and room for two slots. It returns the second observation,
preserves the resources and stable receiver, records two spent slots
and emits no events. Each version links this client three times.
The narrow standalone link is `Version.link`. The wide one is
`Version.Ordered.AtB.link`. The two combined links end in `AtAB.link`
and `AtBA.link` under `Version.Ordered`. They each require a new
operation proof on the actual combined program. The dependency audit
forbids borrowing either the single-library observation or the other
order's link. It checks the current lookup, argument resolution and
member operation. All 12 selections reject the old exact binding.

The getter starts with a supported live receiver. These proofs do not
construct a wide object or prove subsequent destruction. Chronological
A still has a changed comparison operator. Chronological B still has
an empty destructor. Neither defect is repaired by a getter change.

## Rule and evidence checks

The probe on the abbreviation `ReadVC` reports one unresolved goal in
each case. The actual proof unfolds the proposition. A separate probe
supplies the full telescope. The chronological A proof selects the new
local rule there. The audit inspects the proof value for the selected
provider, rejects the other route and follows the dependencies from the
indexed caller. The reader checks the owner, site, status, residual count,
reported rule and exact assumption list. A probe miss alone cannot
refute an obligation.

The twelve translations passed importer readback. Four downstream
checks and 41 generated modules passed named replay. Two earlier drafts
failed during elaboration. One B proof needed an unambiguous address
operation and phase reductions. The wide layout needed a namespace
opening and removal of an unused binder. The first downstream attempts
also exposed split `tests` roots. The passing attempts placed the
diagnostic and audit objects under a single `tests` directory.

The focused checks used one Lean thread and prepared public dependencies.
The successful commands took 7.28 seconds for import writes, 7.28 for
readback, 31.58 for module compilation, 11.03 for the extra audits and
53.45 for named replay. The two failed drafts took 2.03 seconds together
and the two failed path checks 0.48 seconds. These observations exclude
preparing dependencies and provide no paired performance result.

Using [the project lexer](../../scripts/framework_measure.py), the four
occurrences contain 204,323 translated tokens and 21,433 generated
proof and audit tokens. At `b5cc1e0` the generator and reader cost 16,453 tokens
together including the handwritten Lean templates. Tests cost 4,285.
This is assisted development work. The generator targets these public
edits. The 152 ordered measurements, current parent proofs and
cross-arm comparison remain open.

## Live counterexamples

[The failure generator](b1_negative.py) instantiates the same receiver
model with a specific live state. The two corruption edits in each
history have three current selections apiece, one standalone and both
combined orders. The include edit changes the getter in the contributing
header. In the B-only unit this header is direct. In the combined units
it is transitive.

| Library | Value in the supported field | Include edit | Broken replacement |
| --- | --- | --- | --- |
| A | 3 | 4 from `value + 1` | 0 |
| B | Pointer to block 7, whose live cell holds 41 | Null | Null |

A checks signed range and both addition orders. B has a live receiver
at block 1, member at block 3 and a distinct dynamic target. In the
chronological B examples the extra tag is at block 2 and the pointer
has offset eight. The two null returns differ in source position. The
diagnostic reader locates the actual expression, including extra spaces
after `return`. Neither client dereferences a null result.

For every program, `layout` checks field routing and unique selection.
`refuse` rules out the old binding. `live`, `ready`, `inputs` and `issued`
provide a supported state, current load, room and complete ticket issuance.
`wrongTicket` rejects the returned value as evidence of the stored cell.
`disagreement` proves an actual invocation from this state with an
arbitrary stack suffix, together with inequality to the promised result.
`changedClient` applies the public two-read client to the changed result
under its ordinary continuation. The resource and frame guarantees
survive. The old value guarantee fails at this invocation. The example
does not establish entry-point reachability.

Eight effective versions gave 24 successful importer write/read pairs,
24 counterexamples and 24 changed two-read applications. In each version
an additional Lean module traverses the compiled constants and checks
the paths separately. Only the standalone pair may depend on
`Version.different` or its policy application. The audit excludes the
other two selections from each proof and requires the current getter
and the appropriate invocation or indexed client proof. The 264
printed reports use only the three standard axioms. Named checking
acknowledged 82 modules including eight audits.

The translations total 403,306 tokens and generated proofs and audits
54,254. At `8e029af` the three Python sources
total 20,241 tokens including their templates. The two test files total
5,263. The four prior successful replacements still produce identical
source selections and report summaries. These costs omit preparation
of public prerequisites. This development check does not exercise the
enclosing operation, destructor, arm selection or maintenance savings.

The successful commands took 14.56 seconds for writes, 14.66 for readback,
59.29 for elaboration, 27.81 for downstream audits and 107.31 for named
checking. Five failed attempts took 3.93 seconds together. Two superseded
elaborations with redundant simplifier arguments took 3.79 seconds.

## Checking a stored implementation against a new program

[GetterPlan](../../tests/framework/maintenance/GetterPlan.lean) builds
two `Plan.Checked` values on `Pair.a` and `Pair.b`. Each proof supplies
the implementation for any later method and field satisfying the
selection relation. The plan checks the ordered functions, constancy,
record, absence of a foreign method, ordered proof policy, expression
site and lifetime dependency. A uses the complete method site for
trivial finalization. B conservatively keeps its destructor dependency.
Both keep the argument and field substitution.

`carry` applies `Plan.Checked.use` to the current reads. It reconstructs
selection using the current lookup, layout, field slot and identifier,
then instantiates the stored implementation. [The generator](b1_current.py)
installs it in the unchanged two-read client when the plan matches.
Each combined order checks a direct proof against its own program.
A separate direct proof remains available for comparison on each
standalone program.

| Input | History | Checked plan result | Standalone client |
| --- | --- | --- | --- |
| A `reachable-definition` | Independent | Retained after changing the hit assignment | `Current.retained` |
| B `add-local-and-charge` | Independent | Retained after adding a local to reset | `Current.retained` |
| A `flags` | Chronological | Earlier policy changes prevent reuse | `Version.link` |
| B `change-destructor-or-exception` | Chronological | Changed field and two-member layout prevent reuse | `Ordered.AtB.link` |
| B `change-destructor-or-exception` | Independent | Lifetime read changed with identical getter body | `Version.link` |

The original policy is an explicit fallback model. For the new program,
the generated code reads the local rule registry, ordered instances,
priorities, selected instance and import presence. The chronological
A case has the direct rule before local, imported and fallback
instances. Its priority 20,000 models tactic precedence. It also
checks that reversing the candidate list invalidates a receipt even
with an unchanged winner. Other controls repeat a candidate, replace
a method body under the same key and make a previously absent method
available. The retained path must actually depend on revalidation,
coverage and `Maintenance.twice` while excluding the new direct proof.
The independently generated `InvEvidence` checks the full local
module payload and each client path. Header and flag provenance remain
separate checks.

The public generator covers 26 direct-member edit descriptions.
Five were elaborated here. Fifteen native writes and readbacks,
one shared module, 56 case modules and five downstream audits passed.
Named checking acknowledged each of these 62 modules. The successful
files printed 158 standard assumption reports. With the same development
limits the writes took 9.03 seconds, reads 8.98, shared proof 0.82,
case modules 42.16, audits 20.06 and named checks 81.08. Two early
elaboration errors took 1.48 seconds. The lifetime completeness proof
needed the call read and the layout projection needed an explicit type.

The shared Lean proof costs 1,689 tokens, the 15 translations 250,319
and generated proofs and audits 30,513. The four current Python files
cost 24,665 tokens including templates, with 7,013 in their tests.
The counts for older studies use their own source revisions. No savings
are inferred from the presence of a revalidated proof. In particular,
the original policy model does not identify the immediately preceding
trial in a chronological comparison. [Five signed count versions](b1_count.md) check the enclosing operation
separately. The [one-field](b1_reset.md) and [two-field](b1_wide.md)
parents have separate checks. [Five changed destructor bindings](b1_idle.md)
reject the old null-arm post. Cross-arm costs remain open.

## Reproduce a replacement

Run from the repository root with the installed toolchain on `PATH`.
Supply `support` as the ordered public Lean dependency paths for
`BindingRead`, `Observers`, `MaintenanceClient`, `tests.framework.diagnostics.Site`,
`tests.framework.AuditModules` and their dependencies. Merge the two
`tests` subtrees under a single root. The prepared inputs for the
[getter comparison](choice/observer.md), [bindings](warm/ranked.md)
and [diagnostic rules](maintenance/registrations.md) describe these
dependencies. Choose `A` or `B` and `independent` or `chronological`.
The optional edit following the history defaults to `valid-substitute`.
Use `broken-substitute` or `transitive-include` for a counterexample.
For a direct getter use the edit in the table above. With `support` on
`LEAN_PATH`, compile the common dependency and prepend its directory
to `support` before the Python command.

```sh
src=tests/framework/maintenance
out=$(mktemp -d)
LEAN_PATH="$support" lean -j1 -DElab.async=false -R "$src" \
  -o "$out/GetterPlan.olean" "$src/GetterPlan.lean" || exit 1
support="$out:$support"
LEAN_PATH="$support" leanchecker -v GetterPlan || exit 1
```

```sh
v=verification/deterministic
python3 -IB -W error "$v/test_b1_versions.py" -v
python3 -IB -W error "$v/test_b1_changes.py" -v
python3 -IB -W error "$v/test_b1_current.py" -v
export support
python3 -IB - B chronological <<'PY'
import os, shutil, subprocess, sys, tempfile
from pathlib import Path
sys.path.insert(0,"verification/deterministic")
import b1_versions as v, b1_changes as a
case = v.selected({p:Path(p).read_bytes().decode() for p in v.HEADERS},*sys.argv[1:])
work = Path(tempfile.mkdtemp()).resolve()/"job"
a.stage(case,work)
tools = dict(lean=shutil.which("lean"),checker=shutil.which("leanchecker"),
             importer=str(Path(".lake/build/bin/theseus").resolve()))
env = dict(os.environ,LEAN_NUM_THREADS="1",LEAN_PATH=str(work)+":"+os.environ["support"])
for step,argv in a.recipe(case,work,tools):
    result = subprocess.run(argv,cwd=work,env=env,capture_output=True,timeout=235)
    (work/(step+".stdout")).write_bytes(result.stdout)
    (work/(step+".stderr")).write_bytes(result.stderr)
    result.check_returncode()
    a.need(not result.stderr,step)
    text = result.stdout.decode()
    if step in a.roots(case):
        a.output(case,step,text)
    elif step == "kernel":
        a.same(sorted(text.splitlines()),sorted("replaying "+n for n in a.roots(case)),step)
    else:
        unit, = [u for u in case["translations"] if u["module"] == step.split("-")[1]]
        dest = work/(unit["module"]+".lean")
        a.same(text,f"Checked {unit['source']} as {unit['program']} in {dest}\n",step)
        a.native_text(unit,dest.read_text(),case["files"])
print(work)
PY
```

This procedure checks the generated applications. It does not authorize
an execution receipt. The provenance reader checks labels and declaration
digests. The native readback and kernel checks remain essential.
