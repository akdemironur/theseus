# Numeric progress and physical effects in one search invocation

Use `Theseus.Tests.PhysicalScan.generated` from
[PhysicalInvoke](../../tests/framework/synthesis/PhysicalInvoke.lean)
for the selected object iterator over `int4`. It has the same type as
`JointSearch.invoke` and `JointSearch.inferred`. Supply the library link,
window inputs, exact range length, ordinary continuation and capacity
`m.blocks.size + 4 + (4 * xs.length + 3) ≤ 2^31`. The indexed invocation
returns the first matching position or the end, restores the value loan,
preserves the external frame and produces an empty event word.

The [numeric template](../../tests/framework/synthesis/TemplateScan.lean)
uses a supplied footprint and charge function. The original
[physical walk](../../Theseus/Framework/PhysicalWalk.lean) uses remaining
list length for progress. [PhysicalProgress](../../tests/framework/synthesis/PhysicalProgress.lean)
instead carries the following facts in one `While.account` induction.

* [PhysicalScan](../../tests/framework/synthesis/PhysicalScan.lean) projects
  distance travelled, consumed length and slots already spent from the
  same cursor. The generated stride equation enables a back edge. The
  generated step gives strict decrease of input length minus distance.
* [PhysicalSearch](../../tests/framework/PhysicalSearch.lean) supplies
  checked read, write and spend rows. `Physical.Checked.advance` gives
  the actual body and the balance of the two remaining slot bills.
  `Physical.Checked.stop` gives the final guard frame and charge.
  `Matches.cost` proves the table always returns a value, so the zero
  default in `bill` cannot affect a checked traversal.
* The induction retains the ownership history and composes the edits
  with the same terminal store. `walk` exposes the resulting `Frame`,
  `Summary`, `Report`, cleanup, and all-choice operational segment.
  The inferred frame concerns the activation before retirement. The
  invocation uses the indexed history and final frame to return the loan.

For `d` misses the loop spends `4*d + 2` on exhaustion or `4*d + 3` on
a hit. A hit leaves positive rank. Add four activation slots in either
case. `count` uses the generated progression and payment equations,
the terminal flag and `tests_seek` to establish the public slot count.
The initial capacity proof still uses `JointSearch.agrees`. The profile,
projection, physical model, edit laws, links, and entry and return
proofs remain supplied by the developer.

## Checks on the same goal

The [component controls](inference-removal.md) operate before search.
The three proofs share `invoke` and differ only in the numeric input.

| Root | Open propositions before repair | Explicit repair |
| --- | ---: | --- |
| `generated` | 0 | None |
| `manualRank` | 1 | Strict descent from positive pace |
| `manualFields` | 2 | Initial and preserved stride and payment equations |

[PhysicalReject](../../tests/framework/synthesis/PhysicalReject.lean)
adds one slot to just the hit or just the exhausted row. Every miss still
takes the original decision and the other terminal fee is unchanged.
Both modified tables contradict the selected model. `wrongFinal` also
rejects the altered last charge and total at any reported endpoint.

[PhysicalMixedAudit](../../tests/framework/synthesis/PhysicalMixedAudit.lean)
compares all three types with both earlier calls by kernel conversion.
It checks each proof's assembly and transitive dependencies, excluding
earlier completed calls, the old walk, the supplied suffix descent
projection and any disabled generator. A separate check on `count`
requires the two numeric equalities and excludes the old slot proofs.

## Focused reproduction

Use the project toolchain with [physical](physical.md) and
[numeric](inference-removal.md) objects on `LEAN_PATH`. The first
`tests` tree must contain `tests.framework.PhysicalCalls`,
`tests.framework.PhysicalSearch` and `tests.framework.KernelDeps`.
Include `RemoveFacts`, `RemoveMode`, `TemplateFacts` and their dependencies.
In Bash at the repository root, set `out` to a new absolute directory.

```bash
set -eu
mkdir "$out"
export LEAN_NUM_THREADS=1 LEAN_PATH="$out:$LEAN_PATH"
src=tests/framework/synthesis
mods=(Physical{Scan,Progress,Invoke,Reject,MixedAudit})
for m in "${mods[@]}"; do
  lean -j1 -DElab.async=false -R "$src" -o "$out/$m.olean" "$src/$m.lean"
done
leanchecker -v "${mods[@]}"
```

The focused check emitted three residual reports, 13 assumption reports
limited to `propext`, `Classical.choice` and `Quot.sound`, a silent audit
and five replay acknowledgements. The [source meter](../../scripts/framework_measure.py)
counts 1,414, 1,382, 1,159, 818 and 649 tokens in module order, 5,422 in
total. These counts cover the five new sources only. This single site
provides no timing comparison or evidence of transfer to another loop.
