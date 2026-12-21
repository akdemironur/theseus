# One projected caller across the A edit

The [public invocation](../../../tests/framework/derived/DerivedCombined.lean)
reads the selected AB entry. Its contract uses a public accumulator,
two instances of the owner view, a lifetime implementation and an explicit constructor
premise. It computes the answer, allocation count and ordered destructor
entries. [The installer](../pair/bridge.md) supplies all nine arguments.
The application proves `Complete` at 7 and 19 slots, with receiver 11
destroyed before source 6. The separate trace theorem includes existence.

## Local commands

Start with the verified Both installation in the [package guide](../packages/README.md).
Use its absolute `work` directory, the same checkout and toolchain,
and new absolute destinations. The initial projection needs the local
source package tool before the edit directory exists.

```bash
set -eu
unset LEAN_PATH LEAN_SRC_PATH
export LEAN_NUM_THREADS=1
here=verification/deterministic/edit-package
mkdir "$work/tool"
lake env lean -j1 -R scripts -o "$work/tool/SourcePackage.olean" scripts/SourcePackage.lean
initial="$work/initial-projection"
edited="$work/edited"
final="$work/edited-projection"
bash "$here/project.sh" "$work/tool" "$work/pair" "$work/check-pair" "$initial"
bash "$here/workflow.sh" all "$work/pair" "$work/check-pair" "$edited"
bash "$here/project.sh" "$edited/tool" "$edited" "$final"
```

The first and last invocation use the same Lean [driver](Projection.lean).
Each opens the caller with a 19-object public directory, then links under
the two providers, then loads results and checks separate controls.
[ProjectedOriginal](ProjectedOriginal.lean) binds the increment and
destructor to functions 1 and 15. It requires the field read in the
left operand at line 12, column 13 and rejects a read at the right
operand. [ProjectedEdit](ProjectedEdit.lean) follows the field to the
right operand at column 17. It rejects the old prefix. A second change
adds two and refutes 7 under the identical caller. Both dependency
checks require the installed caller, the physical increment and the
transported destructor proof. They exclude the execution witness from
the universal conclusion.

## Compare the two proof records

The optional Python [reader](../package-audit/projected.md) accepts both
projections. Use `--ordered` when recording the commands above on one
monotonic clock.

```bash
set -eu
reader=verification/deterministic/package-audit
set -- "$work/pair" "$work/check-pair" "$edited" "$final" --initial "$initial"
python3 -IB "$reader/projected.py" "$@" --ordered > "$work/compared.json"
python3 -IB "$reader/test_projected.py" "$@" --ordered > "$work/controls.json"
```

The reader reconstructs both inventories independently, compares all
seven common source files, import graphs, report sequences, opening
objects and the five B proof origins. It checks that the last initial
acknowledgement predates or meets the first command in the relink.
Omitting `--ordered` permits retrospective comparison and records the
observed order in `initialBeforeRelink`. This check covers the recorded
child commands. It cannot date unlogged file preparation or authenticate
the local build.

## Public development comparison

| Input | Reports | Acknowledgements | Open ms | Link ms | Results ms |
|---|---:|---:|---:|---:|---:|
| Original AB | 17 | 8 | 6,642 + 3,959 | 3,288 + 3,283 | 7,862 + 2,614 |
| [Edited AB](projection.md) | 18 | 8 | 6,616 + 3,879 | 3,318 + 3,200 | 8,253 + 2,670 |

Each cell adds child elaboration and named replay intervals. The original
projection was checked retrospectively. The order check rejected that
pair. Only AB, BA, ClientAB and ClientBA changed among the opening
objects. The other fifteen matched byte for byte. The reader rejected
53 data mutations including a substituted prior build and a changed
caller, and tested the adjacent-interval boundary separately.

The five B provider elaborations in the original package build took
13,385 ms. The relink omitted those compilations and spent 6,268 ms
revalidating B. Neither interval counts the projections, remaining
build work or the checks of inputs. They do not establish a net speedup.
All figures are single public observations. The comparison grants no
additional body or acceptance credit.
