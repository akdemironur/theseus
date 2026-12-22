# Inference proofs in callers

A bound or a rank is useful only if the code that runs uses the proof.
These nine roots inspect the proof terms between individual obligations and
the public result. They supplement the earlier [numeric comparisons](b1_infer.md).
The [source catalog](b1_links.py) selects just the import closure of a root.
The figures below count the added Lean files once in their defining group.
They include controls and audits. Token counts use `framework_measure.WORD`
after stripping comments.

| Root | New lines | Tokens | Strongest result |
| --- | ---: | ---: | --- |
| [TurnAudit](../../tests/framework/synthesis/links/TurnAudit.lean) | 425 | 4,109 | Eight reversal operations installed in the original caller. The only outcome is normal 42. |
| [EraseAudit](../../tests/framework/synthesis/links/EraseAudit.lean) | 356 | 3,552 | Eight range operations installed in the original caller. The only outcome is normal 17. |
| [ReturnedAudit](../../tests/framework/synthesis/links/ReturnedAudit.lean) | 542 | 6,920 | The edit relation ends in the store passed to the continuation. The caller still returns 17. |
| [ScanControl](../../tests/framework/synthesis/links/ScanControl.lean) | 223 | 2,765 | Seven object-mode invocations for any matching header link. |
| [ChecksumControl](../../tests/framework/synthesis/links/ChecksumControl.lean) | 74 | 598 | Two proofs of the split-loan invocation at any legal cut. |
| [ScanAudit](../../tests/framework/synthesis/links/ScanAudit.lean) | 549 | 6,187 | Eight object-iterator operations installed in one caller. The only outcome is normal 2. |
| [StrideAudit](../../tests/framework/synthesis/links/StrideAudit.lean) | 799 | 9,892 | Eight reference updates. The caller adds the returned and stored values to obtain 22. |
| [SeriesAudit](../../tests/framework/synthesis/links/SeriesAudit.lean) | 803 | 9,294 | Eight ordered recurrences. The caller retains the bound and returns 74. |
| [ChecksumAudit](../../tests/framework/synthesis/links/ChecksumAudit.lean) | 995 | 12,086 | Eight list operations. With the access change below, the caller returns 34. |
| Total | 4,766 | 55,403 | 75 authored Lean modules |

## Relating the call to the write history

The first erase proof computes the descending updates and uses their
effect on the list in the actual loop. A separate existence theorem for
the scheduled writes could still choose a different final store. The
second proof adds a stronger rule.

* [TraceBuffer](../../tests/framework/synthesis/links/TraceBuffer.lean)
  carries the edit relation through sequencing, blocks, pre-decrement
  and a subscript assignment. The write case obtains the new address
  permission and list image at the store produced by the statement.
* [TraceRule](../../tests/framework/synthesis/links/TraceRule.lean)
  extends this to a ranked loop and a call with both argument orders.
  It accounts for parameter retirement and proves that dropping the
  additional postcondition recovers the old contract.
* [EraseReturned](../../tests/framework/synthesis/links/EraseReturned.lean)
  applies the rules to the selected `clear_all`. Under the original
  allocated range, signed length and two-slot hypotheses, the proof
  gives a zeroed slice, unit result and empty event word. At that same
  output `out` it establishes `Edits m out (scheduled c xs 0 ++ [.spend 2])`.
  Zero length retains the allocated range premise. The script names
  written locations and generations and charges retired slots. The
  statement proof establishes values. Private stack contents and
  expression steps are outside the script.
* [ReturnedCells](../../tests/framework/synthesis/links/ReturnedCells.lean)
  characterizes the touched cells, preserves every outside cell and
  checks the cost. One example keeps both neighbors of a three-element
  slice. An overlapping loan, insufficient payment and a stale
  generation on a nonempty slice fail. The audit checks the restored
  type and direct application of `EraseHelper.caller`. It excludes the
  earlier implementation and witness from the provider proof.

## Other proof boundaries

For all six complete callers the comparisons provide explicit arithmetic,
a direct template, inferred arithmetic, a physical calculation, a
synthesized helper and three deliberate removals with explicit repairs.
Each omission of a rank exposes one obligation. Removing the invariant
or the field laws exposes two. A dependency check for each proof blocks
the other arms. The witness for list execution enters at the audit.

[Reversal](../../tests/framework/synthesis/links/TurnTrace.lean) derives a
frame for the specific reversed memory from an ordered script and a
checked projection. Each step charges a tombstone. A local account of
the node writes, the table and the traversal remain authored. Controls
include a missing receiver, stale generation, reclamation and underpayment.
The helper route derives the endpoint equation by induction.

[Scan](../../tests/framework/synthesis/links/ScanInstall.lean) binds the
two declarations before entering the lifted traversal. The physical
route applies the existing checked physical invocation to new numeric
facts.

The [window caller](../../tests/framework/synthesis/links/scan.cpp)
searches positions 1 and 2 of `[7, 3, 7, 7]` for 7. It skips 3 and
returns the absolute index 2. A search from the start would return 0.
The [public loan](../../tests/framework/synthesis/links/ScanPublic.lean)
splits and rejoins both sides, then accounts for the conversion and
automatic cleanup. The single `cpp_client` application imports the
public operation and the translated executable. The provider proofs
and independent witness come later. The tests consume seven slots
including three on the terminal hit. The invocation consumes eleven
and the contract reserves room for fifteen.

The [history proof](../../tests/framework/synthesis/links/ScanTrace.lean)
keeps the missed elements in reverse order. Restoring their source
order establishes the current suffix and index. Both the manual proof
and [checked induction](../../tests/framework/synthesis/links/ScanHelper.lean)
provide the same law. Controls reject the wrong specialization, mode,
prefix, order and terminal charge. Every linked route rules out 0 using
the independent execution.

[Checksum](../../tests/framework/synthesis/links/ChecksumSplit.lean)
uses an endpoint law to split a returned loan. It preserves the 65,535
length bound and length-plus-three charge. This is the
`ChainCompare.Checksum` judgment.

## Three more executable callers

The [stride caller](../../tests/framework/synthesis/links/progress.cpp)
starts at 2 with limit 9. Three increments of 3 leave 11 in the caller
and return 11. A stale cursor would give 13, clamping would give 18.
The open rule uses two disjoint live integers and requires a signed
threshold at most 2,147,483,645. It spends no slots. The
[effect proof](../../tests/framework/synthesis/links/StrideEffect.lean)
tracks the two selected guard reads and one write per step on the
actual stores. The rejected undercount omits the last test.

The [series caller](../../tests/framework/synthesis/links/series.cpp)
adds the preserved bound 9 to the result 65. Contributions use the old
samples 0, 2, 4, 6 and 8. Updating too early would give 104, stopping
after four iterations would give 49. The linked rule covers natural
bounds up to 50,000 with the original signed arithmetic obligations.
The [two ordered writes](../../tests/framework/synthesis/links/SeriesStep.lean)
use successive actual stores. The frame proof covers both assignments
and the unchanged store when there are zero iterations. The operation
retires three slots.

The [list caller](../../tests/framework/synthesis/links/checksum.cpp)
requires a **visibility change**. The header declares `IntList::head`
private. The [source reader](b1_links.py) inserts only ` public:` after
the class opening brace in a separate caller copy at line 9.
`Recurrence.hpp` and the two original library inputs stay unchanged.
The [link proofs](../../tests/framework/synthesis/links/ChecksumEntry.lean)
check both original functions and record layouts against that imported
caller. This verifies the access variant. The unmodified private
declaration would reject the caller at the C++ level.

The caller pushes 34 and 71, checks the checksum 3 and pops 34.
The [consumer](../../tests/framework/synthesis/links/ChecksumClient.lean)
covers both operand orders and separate live storage for the second
list and output. The operation spends five slots for the two nodes.
The frame proof reconstructs the public writes at the same endpoint
using the traversal's scope, exterior preservation and retirement
facts. The write histories omit private activations and expression
instructions. All three callers have a separate execution witness.
The operation proofs use supplied physical laws, history definitions
and numeric projections.

The three C++ files cost 38, 31 and 87 tokens respectively. The
visibility edit adds two. Their translations cost 1,339, 13,056
and 14,480. Named kernel checks acknowledged the three translations
and all 42 new authored modules. The [individual projections](b1_linked_infer.md)
use separate checks and cost scopes.

## Reproduce the source selection

Run in the project root.

```sh
python3 -IB -W error verification/deterministic/test_b1_links.py -v
python3 -IB - <<'PY'
import sys
sys.path.insert(0, "verification/deterministic")
import b1_links as b
for root in b.GROUPS:
    plan = b.case(root)
    print(root, len(b.inputs(plan)), plan["native"])
    print([m for m in plan["order"] if m in b.LOCAL])
PY
```

The tests construct the development driver's commands without launching
them. Nine plans together identify 505 source and tool files. Resolve
`Program` from `tests/framework/erase.cpp` and the two header translations
specified by `plan["native"]`. For the three added executables use
`stride_unit()`, `series_unit()` and `checksum_unit()` in the source
catalog. Each gives the source at `files[0]`, `definition` and `flags`
for the two importer commands below. For checksum construct the private
caller directory with `b1_linked_infer.overlay(folder, create=True)`
and use `folder/client` as its working directory. Use the original inputs
for the other translations. The ordinary window example is shown below.
Set `objects` to the external output directory.

```bash
cli="$PWD/.lake/build/bin/theseus"
args=(import tests/framework/synthesis/links/scan.cpp "$objects/ScanProgram.lean"
      --name Theseus.Tests.WalkInput.program --link examples/library/search.hpp
      --include examples/library --instantiate examples/library/search_selection.cpp)
"$cli" "${args[@]}" --write
"$cli" "${args[@]}"
```

For a linked executable the reader checks the ordered source digests
even when no declaration sidecar is requested. These changes add 20
Python tokens to the [application inventory](applications/costs/closure.md).

With the public prerequisites in the
catalog order on `LEAN_PATH`, use an empty output directory for the
new modules, prefix it to `LEAN_PATH` and compile in the printed order.
For example, the extra proof after `EraseAudit` uses

```sh
src=tests/framework/synthesis/links
export LEAN_NUM_THREADS=1 LEAN_PATH="$objects:$LEAN_PATH"
set -- TraceBuffer TraceRule EraseReturned ReturnedCells ReturnedAudit
for name do
  lean -j1 -DElab.async=false -R "$src" -o "$objects/$name.olean" "$src/$name.lean" || exit 1
done
leanchecker -v "$@"
```

The window example added twelve authored modules and one generated
translation. All thirteen passed named kernel checking. Four development
attempts needed corrections across the public interface, history and
audit. The successful modules printed 22 assumption reports.

Pinned Lean 4.37.1 elaborated all 21 earlier files. Named checking acknowledged
16 and five in separate batches. Six initial elaborations needed repairs.
The successful files printed 57 assumption reports. One uses no axioms,
and the rest use subsets of `propext`, `Classical.choice` and `Quot.sound`.
These development checks use public prerequisites already built. Some
modules expose several finished terms in the same environment. Separate
arm measurements, visibility checks and charges for the full dependencies
remain necessary. The catalog awards no experimental slots.
