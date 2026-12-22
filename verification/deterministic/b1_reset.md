# Reset across five one-field headers

[The shared proof](../../tests/framework/maintenance/ResetPrefix.lean)
derives the null arm and two replacement rules for the indexed
[operation contract](../../tests/framework/edits/ReuseReset.lean).
The [generator](b1_reset.py) selects the method, constructor and
destructor from the declarations for the actual edited
[header](../../examples/deterministic/b/owner.hpp). It reconstructs the
full functions including the current labels. Its separate audit checks
dependencies of the finished theorems and excludes the old parent.

## What survives the edit

For every `a` satisfying `Replay.inputs a`, the null case requires
`Replay.Transfer a p none 7 (Replay.word a.m)`. For every replacement
`(j,n)` with the target and null slot premises of `Replay.Parent`, the
transfer has the indicated charge and no events. These statements
include the ordinary continuation and caller resources. The post's
charge counts additional memory slots. It says nothing about elapsed
time. The new local changes the non-null proof. In both saved versions
`undercharged` exhibits a return with a three-slot post and refutes the
two-slot post on that same memory.

| Public source | Namespace under `OwnerReset.Relocated` | Charge | Proof lines / tokens | Audit lines / tokens |
|---|---|---:|---:|---:|
| Rename | `Now.parent` | 2 | 76 / 750 | 17 / 238 |
| Move | `Now.parent` | 2 | 77 / 771 | 17 / 238 |
| Save | `Now.parent` and `Now.retained` | 3 | 103 / 1101 | 21 / 349 |
| Rename → move | `Past.parent` | 2 | 117 / 1368 | 19 / 290 |
| Rename → move → save | `Now.parent` and `Adjacent.parent` | 3 | 109 + 61 / 1216 + 696 | 26 / 466 |

Rename is the same first input in the two histories. Its initializer
observation changed. Move changes the guard observation. Each has a
proof refuting the old match. The saved header alone can use
`checkedOrigin` on the original program. In the chronological comparison
`Past.origin` records the moved provider. `Adjacent.restore` uses a
matching local read and `Plan.Checked.use` to recover the null arm,
requiring the current surrounding operation and cleanup. The two local
reads of the entire method differ (`Adjacent.distinctFull`). The final
parent uses the new replacement branch. The audit disallows depending
on either completed parent in this assembly.

The shared file costs 301 lines and 4,241 comment-stripped tokens with
[the project tokenizer](../../scripts/framework_measure.py). The table
prices the generated files, including repeated proof text, per root.
The shared rules and templates are hand-authored. These counts exclude
prior support, native output and the driver. They establish no savings
for the [four measurement arms](b1_changes.md).

## Inspect the bindings

From the repository root these process-free tests check the public
sources and rejection paths.

```sh
python3 -IB -Werror verification/deterministic/test_b1_reset.py -v
python3 -IB -Werror verification/deterministic/test_b1_changes.py -v
```

Construct `files` by reading `b1_versions.HEADERS` as UTF-8. Pass
`b1_versions.selected(files, "B", history, edit)` to
`b1_reset.material(files, item, previous)`. Use `previous=None` except
for the last row, which requires the exact fourth input. The result
gives the native recipe and an ordered map of the proof and audit
sources. Keep the roots separate. Only the last consumes the fourth,
with module `InvPrevious` and program `Pair.previous`. Provide
`ReuseReset`, `BindingRead`, `ResetPrefix` and the test audit support.
Run the importer for each standalone header with the recipe's roots,
library mode and declarations. Compile the import, then the returned
sources in order. `translation` checks the provenance envelope and
returns term digests. `output` checks the exact axiom lines per consumer.

Five focused named kernel checks covered 16 module occurrences including
two prepared objects. There were 35 application axiom reports and five
shared reports, each listing `propext`, `Classical.choice` and `Quot.sound`.
The last assembly initially failed at a namespace opening. The corrected
consumer and its audit passed with the same dependencies. Four native
writes and one prepared translation supplied these inputs. See the [two-field proof](b1_wide.md) for the next edit.
[The changed destructor](b1_idle.md) has separate execution proofs.
Independent native readback and the remaining maintenance arms are
outside this result.
