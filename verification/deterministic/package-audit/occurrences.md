# Declaration occurrences in the public packages

The Lean observer checked 35 local theorem payloads across three development
outputs. Each belonged to a name declared more than once in the combined
import graph. **No such name was already present in its own module's import
base.** The ordinary replay acknowledgements earn zero body credits.

## Reproduction

Use the original full [verification output](README.md) for an unchanged
[A, B or Both recipe](../packages). Keep the original absolute paths,
matching source checkout, pinned Lake dependencies and elan installation
in place. Use Python 3.11 or later and GNU `sha256sum`. From the repository
root, set `target` to `A`, `B` or `Both`, `out` to the canonical absolute
verification directory and `records` to a separate empty directory.

```sh
set -eu
reader=verification/deterministic/package-audit
report="$records/$target.observation.json"
env -u LEAN_PATH LEAN_NUM_THREADS=1 lake env lean -j1 --run \
    "$reader/Occurrences.lean" "$out" > "$report"
python3 -I -B "$reader/occurrences.py" "$target" "$out" "$report" \
    > "$records/$target.audit.json"
python3 -I -B "$reader/test_occurrences.py" "$target" "$out" "$report" \
    > "$records/$target.controls.json"
sha256sum "$reader/Occurrences.lean" "$reader/check.py" "$reader/occurrences.py" \
    "$reader/test_occurrences.py" "$records/$target."*.json
```

## Results

| Target | Modules | Local slots | Claims and controls | Repeated names | Non-origin lines | Local payloads checked | Partial skips |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| A | 26 | 682 | 6 | 3 | 3 | 6 | 2 |
| B | 24 | 978 | 6 | 4 | 4 | 6 | 0 |
| Both | 84 | 2452 | 24 | 12 | 14 | 23 | 2 |

[Occurrences.lean](Occurrences.lean) identifies each local slot by object
digest, module and zero-based constant index. It checks the private import
order, first owner and resolved body, including external owners. Lean keeps
the first module index while a later compatible theorem can supply the
body. All observed local payloads matched the resolved bodies. Non-origin
lines count later package declarations. The local checks also cover first
owners inside the package and exclude external bodies.

For each repeated theorem the observer loads only the declaring module's
imports at trust level zero. It checks dependencies, rejects self-reference
and submits the exact stored proof at its original type to the kernel.
Replacing the proof with `Nat.zero` gave a type mismatch in all 35 checks.
The branch that freshens a binding when an imported prior exists was unused.

[occurrences.py](occurrences.py) independently reconstructs local import
order, role visibility, artifact hashes, replay requests and acknowledgements.
It matches native definitions, each claim's unique theorem slot and the
aggregate duplicate messages. [The controls](test_occurrences.py) rejected
34 in-memory mutations per target, including a lost owner, a false skip and
invented credit.

| Target | Predicted submissions | Constructors | Recursors | Lean seconds | Python seconds | Controls seconds | Observation SHA-256 prefix |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | --- |
| A | 644 | 19 | 17 | 6.67 | 0.12 | 0.39 | `1cac59624f5a` |
| B | 930 | 24 | 24 | 4.92 | 0.12 | 0.43 | `af51d2c7e2e3` |
| Both | 2343 | 55 | 52 | 17.36 | 0.28 | 1.03 | `e65ea5eb903c` |

These are single process wall times for the three commands on existing
objects. They exclude package creation and verification. The development
pins were Lean 4.37.1 and SHA-256 prefixes `d60b84d0ce48` for the observer,
`88ea11a44e91` for the base reader, `c6a62ef96d81` for the occurrence
reader and `1724252469aa` for its controls. Observation hashes include paths.

## Limits

Lean replay postpones constructor and recursor comparisons and skips partial
definitions. In A and Both the skipped slots in
[AccumulatorClient](../../../tests/framework/clients/AccumulatorClient.lean)
are `Accumulator.Client.Accepted._unsafe_rec` at 142 and
`Accumulator.Client.answer._unsafe_rec` at 150. These are generated helpers
for structural recursion on the list of checks. The corresponding logical
definitions at 157 and 131 are eligible for submission. Neither helper is a
claimed theorem. Both stay in the inventory with zero credit.

The reader trusts Lean for external imports, term equality and kernel
results. Python cannot authenticate a coherent replacement of the objects
and logs. Preserve the full `observationSha256`, source pins and execution
records independently. Predicted dispositions do not establish which bodies
an earlier command checked. Fresh aggregate and individually isolated checks
of every claimed body remain separate acceptance obligations.
