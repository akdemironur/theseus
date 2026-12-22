# Reviewing the six development receipts

[check.py](check.py) reads an existing sample in its original directory.
It never invokes the translator, Lean or a replay job. Use the source
checkout, build, toolchain and support objects from that sample. Give the
catalog path, sample directory, axis, size, arm and trusted support
directory explicitly. The axis, size and arm identify one row below.

The original queue and branch generators are at `7fc7a91` and the prefix
generator is at `78899b4`. Revision `eafc3f9` introduced the reader.
Revision `8550db1` retains all three catalogs and the profile checks.
Use those historical inputs for the original receipts. The [current
catalogs](README.md#catalog-revisions) pin revised source files. A reader
must reject a receipt from another catalog even when its recipe matches.

| Axis | Size | Arm | Expected roots | Required failure |
| --- | ---: | --- | ---: | --- |
| calls | 2 | lazy | 7 | queue answer 23 against 24 |
| live | 2 | lazy | 7 | preserved output against 24 |
| branches | 1 | lazy | 8 | return 1 against 2 |
| branches | 2 | lazy | 8 | return 1 against 2 |
| prefix | 1 | eager | 11 | verified result 24 against 25 |
| prefix | 2 | lazy | 11 | verified result 24 against 25 |

For example, for a [branches](branches/README.md) output directory
`$out` with the support directory `$s`, run from the project root

~~~bash
unset THESEUS_PROJECT
src=verification/deterministic/stress
python3 -I -B -W error "$src/check.py" "$out/catalog.json" "$out/branches-02-lazy" branches 2 lazy --support "$s"
python3 -I -B -W error "$src/test_check.py" "$out/catalog.json" "$out/branches-02-lazy" branches 2 lazy --support "$s"
~~~

The [queue](queue/README.md) and [prefix](prefix/README.md) samples
use the same argument order. Use the directories passed to each original
sample command. The support directory is required for the eager prefix
because its law and dependency modules were copied into the sample.

The reader regenerates the catalog and selected source bytes with the
workspace generator. It derives commands and stage order independently,
checks the recorded environment and support modules, binds both native
translations to the observed Clang 22 byte hashes, and checks the main
and included header hashes plus native readback. It checks the exact file
inventory, artifact and log digests, audit names in order, allowed axioms,
the sole failed command and its specific diagnostic. Truncation, wrong
order, missing evidence or unexpected failure returns a nonzero status.
The summary must match the checked rows and retain both negative controls.
Prefix also requires its wrong-order root and flag.

All six receipts passed. [test_check.py](test_check.py) checked each
original and 16 negative controls per sample. Mutations stayed in memory.
For instance, removing an observed root also removes its recorded name and
updates the log and stage digests. The prescribed inventory still rejects it.

The reader also recognizes three [additional guard depths](paired.md#guard-depths-4-8-and-16)
and [the other eleven inputs](scaling.md) by their pinned native translations.
A proof timeout has a separate check and cannot pass as a completed receipt.
Each tuple requires the generator and catalog revision used for that observation. Other matrix rows and future samples can use their own
runners independently. The reader checks consistency of recorded evidence
and assumes the supplied checkout, tools and support are trusted. Logs
alone cannot establish who ran a command or certify a proof object. No
timing, independent kernel replay or campaign credit follows from a
receipt.
