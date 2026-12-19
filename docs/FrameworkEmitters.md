# Cost of generating the comparison proofs

## Accounting boundary

The [matched proof meter](FrameworkMeasurement.md#effort) counts declaration
ranges, the imported syntax reached by those declarations, handwritten
adapters and hints, and shared Lean infrastructure. It explicitly excludes
the separate generated campaign. Its nine body bundles and twelve caller
tasks retain their original scope and family medians. The
[transfer evaluator](FrameworkEvaluation.md) and its joined reports
already count each transfer plan and its emitters. Stress tests, extension
campaigns, transfer cases and fresh draws are outside this supplement.

The [frozen campaign](../fuzz/README.md#combined-comparison) compares
sources, domains, shapes, control results, automatic and assisted proof
classes, and elapsed times. [Generated replay](GeneratedReplay.md)
counts replayed modules and verifies artifact hashes. Neither tally
separates the physical lines and lexical tokens of the emitter source
from the Lean files it generates. This supplemental inventory supplies
that distinction for the 309 paired rows. It awards no proof credit.

## Reproduce from saved results

Run at the checkout root. Supply the three legacy proof output directories
in seed order, then the parent of the six framework campaign groups.
`write` requires a new file. `check` recomputes the full inventory.
Both commands only read results and source files. Neither imports a
generator or runs the archived code.

```sh
python3 -B tests/framework_emitter_cost.py
for mode in write check; do
  python3 -B scripts/framework_emitter_cost.py "$mode" "$out" \
    --legacy "$legacy20261218" "$legacy8731209" "$legacy20261219" \
    --campaign "$campaign" || exit 1
done
```

For archives from other revisions add `--legacy-source DIR` and
`--framework-source DIR` to both calls. Historical launch records carry
the API digest but lack per-emitter hashes. This mode identifies the
supplied files and checks the framework campaign's source pins where
available. It cannot independently attest every original generator byte.
C++ template files are outside the campaign's Python, Rust and Lean pins.
The reader checks every emitted C++ digest against the fixed list.

For the final generated pair use the same detached source for both
drivers and append `--checked` followed by the nine case replay directories
to both calls. This mode revalidates each report, log and output inventory,
requires the matching archive paths and records the replay report digests.
The acceptance driver also verifies the CLI and checkout revisions. An
archive-only result has `replay_bound=false`.

## Reading the report

* `rows` records every family and draw, including the two draws sharing
  the same C++ bytes. Source, typed inputs, prediction and structure must
  match the [fixed list](../verification/draws.tsv). Follow each row's
  `modules` to its checked Lean files and `families[family].source_units`
  to its emitter inputs. Per-row emitter footprints overlap.
* `emitters` counts handwritten Python, Rust, Lean and C++ inputs by
  distinct bytes. The explicit [source list](../scripts/framework_emitter_cost.py)
  includes reused launch renderers, the FIFO tactic, Guard body and cut
  templates, reverse body, array argument templates and two disjoint
  slices of the audit traversal. Other units are whole files. They can
  include unused branches, independent oracles, controls and command
  handling. The breakdown separates borrowed Lean and mixed drivers.
  These conservative file footprints do not estimate handwritten
  mechanical proof tokens. Imported libraries, ordinary headers, CLI,
  compiler, generic meters and standalone validators are outside this list.
* `combined_emitters` counts each source unit once by digest across the
  two arms. `additional_emitters` counts framework units with no identical
  launch unit. A modified file contributes its entire new size. Adding
  another draw within the same recipe incurs zero additional emitter
  units. Do not add family totals or add this inventory to the open proof
  or transfer measurements.
* `generated` counts each positive Lean path once. `uses` repeats
  shared modules for each case in the replay inventory. `distinct`
  deduplicates generated files by content. Module roles describe whole
  files and can mix proofs, facts and controls. `translation_subset`
  includes the original program embedded exactly once in each legacy
  proof and the framework Program and Guard ImplementationInput files.
  `literal_copy_subset` identifies unchanged template copies.
  Both subsets are already included. `cpp` is a separate output count.
  Failed-control sources outside the positive modules appear under
  `excluded` with hashes. No discarded intermediate output is inferred.

The [common tokenizer](../scripts/framework_measure.py) counts physical
lines including comments. Token counts exclude comments and layout and
retain literal payloads. The generator inventory concerns source code,
independent of compiled sizes or kernel term complexity.

## Historical data-only check

The launch archive at `8772193` and comparison at `fadd2f89` matched all
309 cases per arm. Each had 308 distinct C++ inputs and emitted 5,178
lines and 34,879 tokens of C++ across the 309 draws.

| Arm | Emitter units | Lines | Tokens | Positive Lean paths | Lines | Tokens | Replay uses |
|---|---:|---:|---:|---:|---:|---:|---:|
| Legacy | 39 | 6,018 | 72,262 | 842 | 571,520 | 6,350,037 | 856 |
| Framework | 59 | 9,524 | 109,292 | 1,952 | 533,534 | 5,582,801 | 2,144 |

The union contains 76 source units, 12,463 lines and 149,737 tokens.
Imported translations account for 4,863,062 legacy and 4,877,609
framework tokens. The framework output includes 110 exact template
copies and excludes 36 standalone negative controls. These archive
counts predate the final paired replay. Its legacy drivers use the
current audit and can have different costs.
