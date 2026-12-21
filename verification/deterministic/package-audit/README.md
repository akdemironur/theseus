# Source package evidence reader

This read-only Python check is separate from the offline Lean installer and
verifier in [SourcePackage.lean](../../../scripts/SourcePackage.lean).
It never invokes a compiler, a prover or a package command. The supported
targets are the exact [A, B and Both recipes](../packages). Choose A or B
for an installation containing only that package. Both requires precisely A,
B and Both.

## Workflow

Use Python 3.11 or later. Keep the records outside the installed packages
and verification output. The following example uses a full B verification.
`project` is the consumer directory containing `packages`. `out` is the
directory created by the Lean verifier.

```sh
reader=verification/deterministic/package-audit
python3 -I -B "$reader/check.py" freeze B > "$records/expected.json"
python3 -I -B "$reader/check.py" installed B "$project" \
    --frozen "$records/expected.json" > "$records/install.json"
python3 -I -B "$reader/check.py" verify B "$project" "$out" \
    --frozen "$records/expected.json" > "$records/verify.json"
python3 -I -B "$reader/test.py" B "$project" "$out" \
    --frozen "$records/expected.json"
```

Run `freeze` on the trusted inputs before moving the sources away. Preserve
that JSON in an independently protected record. It contains relative names
and digests. To authorize an A edit, pass `--trusted-source DIR` to
`freeze A` or `freeze Both`. Supply the complete A and, when selected, Both
source trees under their original relative paths. B comes from the unchanged
checkout. A changed install cannot authorize its own new digests. Without
`--frozen` the reader derives the inventory directly from the trusted sources.

Use `select` instead of `verify` only for a directory produced by the Lean
`select` command. It checks the public, native and selector stages and
rejects leftover providers, final claims or replay records. A selection
carries no full-verification verdict. Keep the pinned verifier checkout,
its Lake paths and the original output path in place. Pass
`--prefix PREFIX` for a toolchain outside elan's default location.

## Checks and scope

* The reader compares the approved plans, versioned prerequisites, pins,
  complete package inventories and copied bytes. It independently follows
  quoted C++ includes in first-hit order, checks each native write and
  readback, recomputes the signature table digest, and matches declarations
  across the header and its clients.
* It reconstructs the role schedule, exact arguments, working directories,
  search paths and output directories. It checks monotonic child intervals,
  artifact hashes, ordinary Lean imports and visible earlier modules.
  Public clients precede selectors and providers. Witnesses see the native
  and witness paths only in addition to the pinned Lake search roots.
* It reconstructs the generated scope and theorem checks, validates axiom
  reports and integrated endpoint matches, and reconciles the requested
  replay arguments with every generated object and every acknowledgement.
  The generated audit and four verification helper modules are included.
* The report retains individual file hashes, child timings, proof occurrences
  resolving in other modules and all role assignments. Archive it with the
  command logs. `test.py` alone creates temporary source fixtures. With a
  full verification as above it also mutates data in memory to exercise
  chronology, visibility, artifact, claim, audit and replay failures.

The import reader supports the fixed recipes' ordinary header syntax.
Lean checks actual registration state, terms and dependency closures.
A verifier log records an isolated module acknowledgement. It cannot
establish fresh checking of each declaration body or prove that a duplicate
theorem was replayed. The reader assigns zero additional body credits.
External authentication of the expected inventory and execution records
remains the responsibility of the evidence collector.
