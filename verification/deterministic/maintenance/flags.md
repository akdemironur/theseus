# Native include flag invalidation

Two independent checks start with the [compiled edit histories](history.md).
Each removes one redundant include directory. Both old translations failed
the native readback. Both new translations passed writing and readback.
Only the generated `-- Flags` line changed in either module. The declaration
tables, program terms and source labels stayed byte-for-byte identical.

| Module | Removed flag | Remaining explicit roots | Stale, write and read times in ms |
|---|---|---|---|
| `HistBind` | `-Iexamples/deterministic` | `examples/deterministic/a` | 191, 540, 550 |
| `HistLayout` | `-Iexamples/deterministic/b` | none | 157, 406, 374 |

The first header still finds `count.hpp` next to `accumulation.hpp`.
The earlier miss for `accumulator.hpp` and the subsequent hit in `a`
are both recorded. The B header has no nested includes. These edits
exercise configuration invalidation even when the selected files agree.
They leave the C++20 language mode and target unchanged.

## Reproduction

Use the existing `versions` directory from the history instructions,
the same built project and the pinned Linux installation with
`/usr/bin/clang++-22`. Choose a new absolute external directory `flags`.
Run from the project root with the same Python interpreter throughout.

```bash
set -eu
tools=verification/deterministic/maintenance
python3 -IB "$tools/flags.py" run "$versions" "$flags"
python3 -IB "$tools/flags.py" check "$versions" "$flags" > "$flags/review.json"
cmp "$flags/flags.json" "$flags/review.json"
python3 -IB "$tools/flags_test.py" "$versions" "$flags" > "$flags/controls.json"
```

The [driver](flags.py) uses private header copies and one Lean worker.
For each module it places the previous translation at the intended
destination, requires exit 1 and the precise stale diagnostic, then
archives the unchanged file under `rejected`. It writes a new translation
under `lean` and repeats the identical read command at the same path.
The two successes must exit 0. The importer checks the generated
module against a second translation using its internal Lean invocation.
The variants retain `Pair.histBind` and `Pair.histLayout`. Keep these files
separate from the originals when resolving module names.

`inputs.json` records the environment, tool paths and SHA-256 values
computed from the installation before and after generation. These include
the importer, Clang, checksum utility, Python, Lean, Lake, selected shared
libraries and the two Theseus objects. The checker recomputes them from
the installation. It reads the ordered commands, diagnostics, elapsed
nanoseconds and output digests, then compares complete file contents.
The [14 in-memory controls](flags_test.py) rejected stale or overwritten
bytes, a changed term, status, arguments, an included source and changes
to the recorded Lean, Clang or importer digest.

The recorded development report had SHA-256
`a140c29d779f9378ba143e681949ddc5c5f98b381f6174a027cfcd1003734978`.
Paths and times are local to each run. The timings are individual
process observations. This control trusts the installed tools and
the recorded execution. It checks native invalidation only and gives
no proof reuse, caller replay or performance credit.
