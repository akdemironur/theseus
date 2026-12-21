# A5 occurrence and import shadow

This is a diagnostic for the public A5 scalar reference case. It does not
replace a replay, credit a previously checked term or change any pilot
selection. Run outside serial measurements. Use the original pilot location
and a new directory outside the checkout and pilot. The source and all
evidence readers are local.

```sh
d=verification/deterministic/occurrences
python3 -I -B "$d/run.py" plan
python3 -I -B "$d/run.py" run "$out" --pilot "$pilot"
python3 -I -B "$d/run.py" check "$out" --pilot "$pilot"
python3 -I -B "$d/test.py" "$out"
```

The driver locks the pilot, verifies its serial record, the complete build and
tool snapshots, all seven object hashes against the fresh root, and the
generated audit source. It reads the pilot's own records without following
the paths back to earlier generation. The original commands and raw inventory
are recorded in `reference.json`. They cover 23 cases, 137 module arguments and
2,214 reported constants. These are historical acknowledgements. An
acknowledgement does not establish that a particular proof body was checked.

## Eligibility and experiments

The active sample is `scalar.000-reference`. Both `Body` (provider) and
`Facts` (support) import Init, meta Init, Program and
Theseus.Framework.Reference in that order. The reader compares all import
flags. It resolves the transitive modules in order, including their effective
visibility, object levels and IR files, and checks the same approved build
and search path before and after the run. Only the four relevant pilot
objects are staged. Caller is present for the mismatch control. The only
case-local import of either root is Program.

Each arm runs a new single-threaded Lean process. The tool uses the Lean
4.37.1 checker path through `importModulesCore`, `finalizeImport` with empty
options, private level, zero trust, module mode, no extension initialization,
and `Lean.Kernel.Environment.replay`. Every local payload is compared with
the pinned source object and its returned kernel declaration. The latter
comparison includes the full constant info and exact type and body
expressions. Hashes protect files. They never discharge a check.

* **Isolated** constructs two independent import environments.
* **Immutable base** uses two children of one exact persistent environment.
  It checks the parent before and after each replay, checks sibling absence
  and builds fresh dependency graphs.
* **Shared graph** constructs two independent import environments. The
  second traversal may reuse external edges only after checking exact
  declaration and origin equality in that child's environment. It recomputes
  local edges and all per-root closures and policies.

The checker requires legacy single-part roots with distinct names within
each role, supported safe definitions, theorems or opaque bodies and no
base collisions. It refuses a different profile. Two roles defining
`Theseus.Logic.Fits.eq_1` create **two** checked occurrences, even when the
proof payload is identical. No graph entry for that local name crosses the
boundary. Each role's complete graph follows types, opaque values and
inductive constructors, matching the public audit. The Python reader
reconstructs import order, checks the exact per-role graphs and origins,
and recomputes each root's required and forbidden closure. It verifies
axiom sets by reverse reachability as well. The support-specific requirement
that Campaign.Spec depend on the program and RefSpec is an additional
diagnostic.

The API boundary is kernel replay. All original bytes containing instance,
rule and extension entries must match. No elaborator extensions are activated,
merged or reused. This establishes no result about sharing elaboration or
typeclass search. The imported occurrence inventory covers every reached
name in the effective module data, including duplicate origins. Unselected
object levels, unrelated imports and the other A5 roots receive no new
checking credit. The unchanged full isolated commands remain required.

## Controls and records

A separate process checks the actual Caller mismatch, an otherwise valid
same-type changed proof, stale policy, missing and forbidden dependencies,
and an attempted reference to the inaccessible sibling implementation. It
also submits a malformed body with the original theorem signature. The
isolated replay rejects it, while replay into a child already containing
that name silently keeps the first proof. The checker rejects the collision.
Explicit unsafe and partial probes are absent from the returned environment
and counted as skipped. All mutations are in memory. The negative reader
tests work on copies of the captured records.

Each arm log holds a JSON record per role. Local roots carry a physical
index, policy, disposition and axiom dependencies. Graph nodes contain
name, origin, kind and outgoing names. Imported occurrences contain
module, index, name, kind and disposition. The reverse index in
`axioms.json` gives every visited declaration depending on each axiom.
`identity.json` binds the code, environment and kernel options.
`summary.json` separates measured phases in nanoseconds from process wall
time and peak resident memory. The process cost also includes startup,
compilation and output. The read-only check revalidates records without
issuing new kernel calls.

One development observation covered 2,449 imports and 11,933 resolved parts.
The two graphs contained 310,665 and 248,117 edges and 12 and 11 additional
imported occurrences respectively. The graph arm reused 13,551 external
vertices. All 11 local occurrences were replayed in each arm. Only
`Classical.choice`, `Quot.sound` and `propext` appeared as axioms.

| Arm | Base construction ms | Part inventory ms | Kernel replay and payload checks ms | Graph ms | Root audit ms | Occurrence inventory ms | Process s |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| Isolated | 1936.58 | 93.71 | 32.41 | 1178.54 | 241.53 | 562.98 | 5.115 |
| Immutable base | 510.74 | 93.26 | 30.22 | 1141.41 | 237.83 | 570.66 | 3.552 |
| Shared graph | 1965.98 | 93.95 | 32.85 | 1047.69 | 253.17 | 593.31 | 5.067 |

The two-role process retains its mapped data until exit. Its memory and
timings are not directly comparable to the original seven-module checker.
This single pair in a fixed order provides no speedup or adoption claim.
