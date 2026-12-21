# Decoding loop plans with total definitions

The array commands turn an imported body and a contract into proof obligations.
Eight Lean helpers used general recursion at elaboration time. They now recurse
over syntax, conjunctions, arithmetic expressions or the height of computed
values. [Mutable inference](../../../Theseus/Framework/MutableInfer.lean) and
[discovery](../../../Theseus/Framework/Discover.lean) share a single reader
for the selected definition. The proof of a call still has to justify the
actual program, every supported branch, permissions, progress and the result.

A name can expand to a deep expression. The decoder computes the height of
the value by reduction, counting each read index and both operator operands.
An inconsistent depth fails elaboration. The bound is independent of the
search limits and of the number of loop iterations. The extra reduction may
cost time or exhaust an elaborator budget. This change supplies no bound on
Lean's own evaluation machinery.

## Compared with the public tree at `192df2a`

| Charged source | Earlier lines / tokens | Current lines / tokens |
|---|---:|---:|
| Read-only inference only | 540 / 6,659 | 558 / 6,791 |
| Read-only pair with all shared support once | 1,208 / 15,352 | 1,226 / 15,484 |
| Five mutable modules | 896 / 10,566 | 924 / 10,777 |
| Discovery modules | 1,821 / 20,697 | 1,793 / 20,174 |
| Support used by discovery, including mutable | 3,064 / 39,211 | 3,092 / 39,422 |
| Complete discovery source list | 4,885 / 59,908 | 4,885 / 59,596 |

Rows overlap. The discovery list contains the shared scalar rules but
excludes the read-only inference command. These charges exclude applications
except for the pair row. They exclude imports, checks, CLI and timing.
Use the [read-only](README.md), [mutable](../../../tests/framework/mutable/README.md)
and [discovery](../../../tests/framework/discovery/README.md) inventories
for application costs. The discovery driver saves the 31-source
`inference.sha256` with the results. The reader rejects a missing list
or a copy of the previous list. A matching list alone cannot authenticate
a run. The public regressions add no evidence to the original blind scores.

## Focused checks

* On six read-only and six mutable commands the emitted text matches
  the existing digests. All seven read-only and eleven mutable rejection
  cases reached their specified diagnostics.
* All 34 discovery commands passed. The same predictions, rejections
  and emitted scripts appeared after excluding timings and normalizing
  the build path in a diagnostic. One case needed the second proposal.
  All nine invalid cases failed with their expected errors. All 34
  optional empty-call extensions also passed.
* Named kernel replay matched 74 changed or downstream modules in five
  groups of 37, 1, 10, 17 and 9. The three translation units with
  overlapping declaration names have separate checker processes.
* [A two-store probe](../../../tests/framework/discovery/depth.cpp)
  saves the original cell, applies 16 additions and reads the updated
  cell before subtracting the saved value. [DepthCheck](../../../tests/framework/discovery/DepthCheck.lean)
  checks the decoded tree, both array versions and the returned index.
  The driver imports the source into its output directory, checks the
  translation and replays both modules separately. This is a syntax
  test only. No native execution or general arithmetic safety is claimed.
* The [source scanner](../../../scripts/proof_tokens.py) checks every
  match, including diagnostics and quoted names in forbidden dependency
  lists. Reviewed exceptions bind UTF-8 bytes, line, column and spelling.
  [Tests](../../../scripts/test_proof_tokens.py) edit the bytes and
  replace or duplicate a quoted name with a direct reference. None
  of the five changed framework files has an exception.

Use the existing command scripts from the three linked inventories for
the individual interfaces. The [discovery driver](../../../tests/framework/discovery/verify.sh)
includes the depth check. For the source scan alone use the following
from the repository root.

```sh
python3 -IB -W error scripts/test_proof_tokens.py -v
```
