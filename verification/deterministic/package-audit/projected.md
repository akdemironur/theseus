# Read the edited AB projection records

Use Python 3.11 or later at the trusted checkout. Keep the original
[Both build](../packages/README.md), [edit](../edit-package/workflow.md)
and [projection](../edit-package/projection.md) at their recorded absolute
paths. Set `records` to a separate directory outside all four inputs.

```sh
set -eu
reader=verification/deterministic/package-audit
set -- "$work/pair" "$work/check-pair" "$edited" "$projection"
python3 -I -B "$reader/projected.py" "$@" > "$records/projected.json"
python3 -I -B "$reader/test_projected.py" "$@" > "$records/projected-controls.json"
```

Pass `--prefix PREFIX` to both commands for a Lean toolchain outside
elan's default location. Both commands read files and print JSON.
They invoke no package commands or proof tools. For the
[before and after comparison](../edit-package/comparison.md), supply
`--initial` with the original projected caller output. Add `--ordered`
to require completion of the initial check before relinking begins.

## What is checked

* [projected.py](projected.py) uses [the package checks](README.md)
  and [relink.py](relink.py) to reconstruct both installations, the four
  changed files, native inputs, 24 claims, five reused B providers and
  their replay before use. It derives these from the installation and
  logs, independently of any previous JSON report.
* The reader checks six control objects and their replay manifest. It
  compares the original and incompatible source trees, including the
  change from adding one to adding two. It reconstructs the translated
  `PriorA` and `BadClientAB` texts from the corresponding checked inputs
  by changing the declaration names, the affected source digest and the
  one literal at the moved operand site.
* All 19 objects in the opening directory must be independent copies
  from the edited output. The source import closure of `ProjectedOpen`
  contains these objects and the two preceding projected modules.
  The link stage sees the edited proofs and native objects. Only the
  final stage adds the witness and control directories. All stages
  include the new objects directory and the checked verifier paths.
* The reader checks the complete projected inventory, eight current
  source files, completion marker, 11 command lines, search paths,
  serial intervals, exit statuses, artifact hashes and diagnostics.
  It compares the open and installed invocation reports, all nine
  provider arguments and their heads, eight endpoint names and 18
  qualified axiom reports. The three checker logs must acknowledge
  their respective modules exactly once.

The development observation covered 81 files and eight projected
modules. [The controls](test_projected.py) rejected 38 in-memory
mutations including an early provider, a witness directory exposed at
link time, a stale ClientAB object, the BA provider in the AB link,
a wrong axiom owner and missing or duplicated acknowledgements. The test checks the
unchanged data again after the mutations.

## Boundaries

The checkout, local verifier, package objects and integrity of the logs
remain trusted. The reader recognizes these ordinary source import
headers. It cannot authenticate a jointly replaced object and record.
The Lean checks in [ProjectedOpen](../edit-package/ProjectedOpen.lean)
and [ProjectedEdit](../edit-package/ProjectedEdit.lean) establish the
proof dependencies, the missing old field occurrence and the incompatible
result. The Python reader checks the evidence surrounding those proofs.
Its child totals cover the three projected stages only. Replay
acknowledgements yield zero additional body credits.
