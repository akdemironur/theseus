# Relink the projected consumer after the operand edit

This step takes the [edited installation](workflow.md) and the unchanged
[client source](../../../tests/framework/derived/DerivedCombined.lean).
It recomputes the client's local names, receiver identities and expected
history from the current translated entry. No constructor alias, explicit
block list or proof steps are supplied at the invocation. The projection
uses the public operation rules, constructor contract and domain grammar
described in the [original application](../../../tests/framework/derived/README.md).

## Run on a local edit

Use the repository root, the toolchain used to verify Both, and the
absolute path `edited` created by `workflow.sh`. Keep the installed
packages, checked control objects and prior local build in place.
Set `projection` to a new absolute output path with an existing parent.

```bash
set -eu
here=verification/deterministic/edit-package
bash "$here/project.sh" "$edited/tool" "$edited" "$projection"
```

The first argument is the directory containing the local
`SourcePackage.olean` used to prepare the edit. For a separate local
tool build, point it to that directory. The [launcher](project.sh)
checks the control object list with `sha256sum`. The underlying command
uses ordinary Lean with `LEAN_NUM_THREADS=1`, `LEAN_PATH` set to the tool
directory and `PROJECT_EDIT` and `PROJECT_OUT` set to the last two paths.

## Three proof environments

1. [Projection.lean](Projection.lean) checks the installed bundle
   records, the edited package files, verifier paths, 24 claims, five
   B object digests and both prior acknowledgement lists. It copies
   19 checked inputs to `public`. These are the ten public modules and
   common application rules, one binding selector, four native inputs
   and four audit helpers. The only additional paths are the new
   `objects` directory and the pinned verifier libraries.
   [ProjectedOpen](ProjectedOpen.lean) requires the exact imported
   package scope and checks the caller under abstract providers. The
   selector imports both header orders. Only the AB definitions can
   support this proof. The open module contains its generated execution
   witness, whose use in the caller proof is forbidden.
2. The [bridge](../pair/bridge.md) installs all nine arguments with the
   current bindings. The link can see the edited proof and native
   directories. The witness and incompatible edit modules are absent
   from the search path at this stage. The bridge checks conversion to
   `Combined.Declare` under the original binders and rejects ambiguity
   and a changed constructor payload.
3. [ProjectedEdit](ProjectedEdit.lean) relates the method in the
   projected call to the moved field read and checks the old occurrence
   is absent. The universal application reaches the edited addition,
   the transported B destructor and its original local proof. Its
   dependencies exclude the old A, incompatible program, execution
   witness and earlier complete client. The final checks also require
   the independent trace witness and the incompatible change with the
   same caller.

## Development observations

| Stage | Modules | Compilation ms | Named replay ms |
|---|---|---|---|
| Open caller | 3 | 6,616 | 3,879 |
| Installation | 3 | 3,318 | 3,200 |
| Results and edit controls | 2 | 8,253 | 2,670 |

All eight modules received individual acknowledgements across the three
groups. All 18 named assumption reports used the allowed axioms. The
eight checked endpoints include the exact public caller, installed
contract and outcome. Every terminating observation returns 7 after
receiver 11 and source 6 are destroyed, in that order. The complete
contract charges 19 slots. The incompatible change returns 8 and
refutes the claim of 7. The old A header cannot link against the edit.

`inputs.json` records source hashes and the public inventory.
`logs` records exact commands, paths, results and child intervals.
`projected.json` lists the modules after the checks pass. These
observations exclude creation of the packages, the earlier revalidation
of B and the cost of checking the evidence. They use trusted local
artifacts. No speedup follows from these single intervals.
