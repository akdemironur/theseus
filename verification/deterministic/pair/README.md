# Reproduce the public pair inputs

Use Python 3.11 or newer, the project's native `theseus` executable and
the existing Lean dependencies including `Theseus.Framework.Occurrence`.
Run from the repository root. The driver creates a private directory
outside the worktree and refuses to reuse a previous one.

```sh
set -eu
parent=$(mktemp -d)
out="$parent/pair"
driver=verification/deterministic/pair/generate.py
python3 -I -B "$driver" run "$out"
python3 -I -B "$driver" check "$out"
```

The version `theseus-pair-v1` uses the sources under
[examples/deterministic](../../../examples/deterministic/README.md).
For each module it invokes the native importer with the declaration
table, the arm's ordered include paths and either `--library` or
`--link`. After `--write` it repeats the import read-only and requires
identical bytes. All compilation is sequential and uses one Lean thread.

| Header module | Program | Linked client modules |
|---|---|---|
| A | Pair.a | ClientStepA, ClientRefuseA |
| B | Pair.b | ClientTransferB, ClientRecoverB |
| AB | Pair.ab | ClientAB |
| BA | Pair.ba | ClientBA |
| Alternative | Pair.alternative | ClientStepAlternative, ClientRefuseAlternative |

Each client root starts with a lowercase `client` under `Pair`, for
example `Pair.clientAB`. Each program has a corresponding
`_declarations` constant. The files in `lean/` compile to root modules in
`oleans/`. [PairBindings.lean](PairBindings.lean) imports them and proves
all eight aggregate links, exact additional mains, record and table
agreement, shifted method and field positions, deleted declarations
without bodies and call positions. `Pair.Bindings.combinedAB.link`
and `Pair.Bindings.combinedBA.link` expose the combined header links.
Swapping the headers fails despite equality of the main bodies.
These checks establish input identity and linkage. Operation behavior
requires separate proofs.

To check more consumers while leaving the generated inputs intact, put
their objects in a sibling directory. For example, with the framework
dependencies of `Shift` already built, run

```sh
mkdir "$parent/proofs"
export LEAN_PATH="$parent/proofs:$out/oleans"
export LEAN_NUM_THREADS=1
lake env lean -j1 -R tests/framework -o "$parent/proofs/Shift.olean" tests/framework/Shift.lean
```

## Evidence

* `inputs.json` records project and native input hashes. `lean-path.json`
  records the module search order checked for shadowing. `bindings.json`
  lists source closures, program hashes and ordered function and record
  names for inspection. Lean checks the actual bindings.
* `logs/` keeps stdout, stderr and command JSON for 26 native imports,
  two negative readbacks and 14 Lean checks. Records include argv, Unix
  start time and monotonic elapsed time in nanoseconds, exit status and
  SHA-256 digests. The final log contains the 19 axiom reports.
* `controls/` contains private copies only. One changes an A binder.
  The other puts the BA program under the AB name and metadata. Each
  native readback must exit 1 with the stale-translation diagnostic
  and leave its copy unchanged.
* `manifest.json` binds the command records and environment.
  `check` validates the recorded files in place against the current
  inputs without rerunning the importer or Lean. To replay the proofs,
  run the generator in another new directory and compare
  `bindings.json`. Timings and absolute command paths are run-specific.
