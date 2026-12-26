# Where can a fix work?

In 2013 the Dart optimizer treated zero as a power of two. The
[upstream fix and regression test](https://github.com/dart-lang/sdk/commit/e174a4c18e170bd4b58e4894e14be493066a805c)
describe invalid code for `x ? 0 : 0`. The optimizer assumed that every
value classified as a power of two could be built by shifting 1 left.

[Open the interactive example](https://akdemironur.github.io/theseus/repair/).

## What is original?

The runner extracts `IsPowerOfTwo`, `ShiftForPowerOfTwo` and the release
`ASSERT` definition from the pinned [Dart headers](../dart/SOURCES.md).
It applies the single upstream correction in a separate project.
The example uses the unsigned 32-bit instantiation. We wrote the small
callers in `callers.cpp` to isolate the choice of a shift and the information
available downstream. The example does not build or verify the Dart VM.

## Reproduce from the Theseus checkout

Use the repository's pinned Lean toolchain and Clang 22. Choose a new output
directory. The driver creates compilation databases, imports the C++ and checks
both the statements and proofs. No upstream downloads are needed.

```sh
LEAN_NUM_THREADS=1 lake build
python3 -B examples/repairability/run.py --cli .lake/build/bin/theseus --out /tmp/theseus-dart-repair
```

* `lab/shifts` rules out all implementations of the shift helper that supply
  a count from 0 through 31 and satisfy the shared-response contract. Even
  the best possible choice must fail on input 0. Counts outside that range
  are undefined in the 32-bit shift.
* `lab/bit` proves the minimum extra message width for the downstream
  Boolean decision on inputs 0, 8 and 3. The sender knows the entry argument
  and the call. The receiver knows the call and the message. The generated
  table sends 1 for 8 and 0 for both 0 and 3. On the old helper's false
  branch the receiver can simply return false.
* `lab/sites/0` through `lab/sites/3` check all four selections from the
  helper and the Boolean decision. Both return values are allowed. Selection
  2 contains a verified example repair and proves every viable selection
  must include the helper. The candidate accepts only 8. It fails on 2.
* `fixed/verification/power` contains a separate all-order theorem for the
  upstream fix. Every unsigned 32-bit input must terminate quietly with
  the answer given by membership in the 32 powers of two. The proof sends
  all eight evaluation schedules of the mask to a common branch and uses
  the arithmetic characterization of powers of two.

The generated repair statements quantify over modeled replacement bodies.
Each must admit a common normal response in the specified contexts with
the declared caller state restored. All allowed executions must meet each
label. See the [contract details](../../docs/Repairability.md) before
applying a result to other programs or interfaces.

## Inspect the saved proof files

The Pages archive contains `caller.cpp`, `fixed.cpp`, the JSON requests and
seven directories named `shifts`, `bit`, `unchanged`, `decision`, `helper`,
`both` and `fixed`. Each holds its translated program, specification, proof
and selected fields from its CLI report. The reports are review aids.
The checked theorem is `App.result : App.Claim App.program`. Machine-local
build paths and caches are omitted. Re-run the driver for fresh translation
checks and contract locks on your machine.

To replay the saved Lean files directly, unpack the archive, set `sdk` to
an installed SDK root and run these commands in the unpacked directory.

```sh
sha256sum -c SHA256SUMS
export ELAN_TOOLCHAIN="$(cat "$sdk/lean-toolchain")"
export LEAN_PATH="$sdk/lib/lean"
for dir in shifts bit unchanged decision helper both fixed; do
  (
    cd "$dir" || exit 1
    export LEAN_PATH="$PWD:$LEAN_PATH"
    for mod in Imported Spec Proof; do
      lean -j1 -DwarningAsError=true -o "$mod.olean" "$mod.lean" || exit 1
    done
    leanchecker Imported Spec Proof
  ) || exit 1
done
```

From the repository root, `python3 -B examples/repairability/evidence.py`
checks the saved assets. Maintainers can use `--capture PATH` with a fresh
run directory to regenerate them.
