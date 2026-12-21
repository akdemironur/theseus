# Fixed Phase 11 edit inputs

Use the [pair generator](README.md) output as `ref` and choose a new external
directory `out` whose parent exists. Run from the project root.

```sh
python3 -I -B verification/deterministic/pair/edits.py "$ref" "$out"
```

The driver checks the reference before and after the run. It copies only the
required headers into sibling projects under `out`, with the same relative
paths and toolchain. For each edited copy it runs native library import with
declarations, first writing and then reading the translation. A uses include
roots `examples/deterministic` then `examples/deterministic/a`. B uses
`examples/deterministic/b`. The controls repeat readback from `OldA` or
`OldB` with the original source, keeping the edited program name, destination
and arguments. Each must reject a stale translation and preserve its bytes.

`EditA` and `EditB` expose `Pair.editA` and `Pair.editB` with their declaration
tables. The default run compiles [Compare.lean](../../../tests/framework/edits/Compare.lean)
against the original and edited modules with one Lean thread. It checks import
resolution and the axiom reports. Use `--inputs-only` to omit this comparison.
Further focused consumers can use `LEAN_PATH="$out/oleans:$ref/oleans"` with
`LEAN_NUM_THREADS=1 lake env lean -j1`. Keep their outputs outside both trees.

## What changes

All indices are zero based from the corresponding selected function body.
Both edits preserve declaration tables, layouts, signatures and the observer
at index 2. Lean checks the full affected bodies against explicit replacements,
including source positions. It also proves that the selected parent bodies
have changed.

* **A** changes the hit expression at `[1,1,0,1,0,0]` on line 22 of `count.hpp`
  from `++hits` to `hits = hits + 1`. All four specializations at indices 9–12
  change. Their counter IDs remain `d9`, `d13`, `d17` and `d21`. The guard
  `[1,0]`, comparison `[1,1,0,0]`, miss `[1,1,0,2]`, cursor step `[1,1,1,0]`,
  loop increment `[1,2]` and return `[2,0]` stay fixed. The miss and loop
  increment are both skips. The other functions are unchanged.
* **B** changes only `OwnerCell::reset` at index 4. The branch at `[0,0]`
  retains its entire null arm `[0,0,1]`, local `d4` and skip `[0,0,2]`.
  The replacement path now saves `ptr` in `int* retired` at `[0,1,0]` on
  line 30. It deletes `d5` at `[0,2,0]` on line 31 and assigns the replacement
  at `[0,3,0]` on line 32. Field `d1`, argument `d3` and destructor at index 1
  remain unchanged. The new local needs its own slot and lifetime proof.

`edits.json` records plan selections, reference and artifact hashes, changed
functions, new IDs and command records. Each `logs/<step>` contains
`command.json`, `stdout` and `stderr`. The comparison checks structural scope
only. Bounds, cleanup, exact charge and proof reuse require separate evidence.
