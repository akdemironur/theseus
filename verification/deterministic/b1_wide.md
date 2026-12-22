# Changing the owner layout

The [two-field model](../../tests/framework/maintenance/WideModel.lean)
tracks an arbitrary integer tag and the pointer at byte offsets 0 and
8 in a 16-byte record. The [frame](../../tests/framework/maintenance/WideFrame.lean)
carries the root and both members' owner and cell tickets through an
indexed transfer. The caller's tag need not be zero. The retiring
temporary starts with zero.

## What changes at the call

The [null path](../../tests/framework/maintenance/WideCall.lean)
uses two call slots, three blocks for the local record, two constructor
slots and one destructor slot. The [constructor](../../tests/framework/maintenance/WideInit.lean)
initializes the tag and pointer in order before
[registration](../../tests/framework/maintenance/WidePublish.lean).
After clearing the caller's pointer, the
[destructor](../../tests/framework/maintenance/WideDestroy.lean)
reads the second field, disposes of the target and reclaims members in
reverse order. The result has one destructor entry at the original
block count plus two. The actual endpoint contradicts the old seven-slot
post. The [replacement rules](../../tests/framework/maintenance/WideReplace.lean)
emit no nested event.

| History ending at `change-layout` | Null | Replacement | Subsequent getter | Generated lines / tokens |
|---|---:|---:|---:|---:|
| Independent | 8 | 2 | 1 | 176 / 2,545 |
| Chronological, including saved local | 8 | 3 | 1 | 176 / 2,581 |

[WideBoundary](../../tests/framework/maintenance/WideBoundary.lean)
proves that for **every** supported input the
[old support](../../tests/framework/OwnerDestroy.lean) is impossible
at the same root, even allowing a different local name, member address
or payload. [WideUse](../../tests/framework/maintenance/WideUse.lean)
uses the very same theorem on both imported programs. Its charge
expression counts one plus the length of the checked locals list for
these two cases. Each application requires the actual parent's rule,
the current getter and the new frame. The reader also checks the exact
local paths and their projections.

[The caller](../../tests/framework/maintenance/WideClient.lean)
starts with evaluated arguments and a receiver on the stack for the
next getter. It preserves the outside frame and ordinary continuation
and reads the new pointer with one additional slot. The concrete case
issues resources for two payloads with tag 31. Separate proofs check
the old payload is gone and the tag and other allocation survive.
These are indexed instruction sequences over imported methods. A
complete translated driver, aggregate inclusion and timing remain separate
obligations. [Changing the destructor](b1_idle.md) breaks the old null arm.

## Checking the sources

Read the six public `b1_versions.HEADERS` as UTF-8. In
[the adapter](b1_wide.py), `material(files, item)` consumes
`b1_versions.selected(files, "B", history, "change-layout")` and
returns the standalone native unit and three generated Lean files.
Use a separate directory for each version. Both export `Pair.invB`.

* Compile the flat shared files in `common_reports()` order with
  `ReuseReset` and its prerequisites available. Then provide
  `BindingRead` and `tests.framework.AuditModules`.
* Import the edited standalone header with the recipe's name, roots,
  library mode and declarations. `translation` checks the ordered
  provenance and the entire emitted file's digest.
* Compile `InvB`, `WideParent`, `WideExample` and `WideAudit`, then the
  shared `WideUse` in that same root. Run named kernel checks on the
  supplied modules. The audit requires the selected replacement rule
  and excludes the other one. `observe(files, item, native, proofs,
  logs, consumer)` takes the three generated sources, stdout by module
  and the shared consumer source. The surrounding runner must still
  authenticate the commands, dependencies and outputs.
* Run `python3 -IB -Werror verification/deterministic/test_b1_wide.py -v`
  for process-free source and report mutations.

## Development evidence

Two native writes, 16 initial module checks, the qualified replacement
module and new boundary, then both applications of the uniform consumer
passed named kernel checking. The integrated source set has 41 axiom
reports, each using only `propext`, `Classical.choice` and `Quot.sound`.
An early audit incorrectly expected a definition reduced by the kernel
to remain as a named parent dependency. The audit checks the shape
separately and follows initialization and registration from the parent.
The initial replacement module had an ambiguous namespace warning.
The final spelling qualifies `Replace`. The new consumer used that
corrected module and prepared downstream proofs in both histories.
Independent native readback is outside this result.

The ten shared files, including the consumer, total 1,471 lines and
22,451 comment-stripped tokens. Each generated row includes the parent,
example and dependency audit. These costs exclude prior prerequisites,
translations and the generator. Much of the method reasoning is
hand-authored for this layout. The results give no automatic
representation migration or performance claim.
