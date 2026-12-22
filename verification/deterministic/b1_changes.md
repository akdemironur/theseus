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
different edits. Its results remain separate.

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
proof and audit tokens. The generator and reader cost 16,453 tokens
together including the handwritten Lean templates. Tests cost 4,285.
This is assisted development work. The generator targets these public
edits. The 152 ordered measurements, current parent proofs and
cross-arm comparison remain open.

## Reproduce a replacement

Run from the repository root with the installed toolchain on `PATH`.
Supply `support` as the ordered public Lean dependency paths for
`BindingRead`, `Observers`, `MaintenanceClient`, `tests.framework.diagnostics.Site`,
`tests.framework.AuditModules` and their dependencies. Merge the two
`tests` subtrees under a single root. The prepared inputs for the
[getter comparison](choice/observer.md), [bindings](warm/ranked.md)
and [diagnostic rules](maintenance/registrations.md) describe these
dependencies. Choose `A` or `B` and `independent` or `chronological`.

```sh
v=verification/deterministic
python3 -IB -W error "$v/test_b1_versions.py" -v
python3 -IB -W error "$v/test_b1_changes.py" -v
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
