# Source dependencies of the eleven public applications

The [earlier inventory](README.md) followed every possible file for an
ambiguous import and stopped at missing generated modules. This calculation
uses Lean to resolve the imports against explicit source paths and charges
the translations and their inputs. The largest correction is in reverse.
The earlier 665,220 unmarked Lean tokens fall to 518,794. The three views
imports had pulled in unrelated proof paths. In the other direction, tree
now has 13,698 generated Lean tokens instead of zero.

## Reproduce the source counts

Use the [measured checkout](../README.md#reproduce-the-source-inventory)
with the pinned Lean, the native importer and Clang 22.
Choose an unused external destination. Inspect the shell file
before use. It creates directories and calls only the native importer.

~~~sh
set -eu
unset THESEUS_PROJECT LEAN_PATH LEAN_SRC_PATH
export CLANGXX=clang++-22 LEAN_NUM_THREADS=1
out=$(mktemp -d)
d=verification/deterministic/applications/costs
python3 -IB "$d/translations.py" "$out/inputs" > "$out/native.sh"
sh "$out/native.sh"
python3 -IB -W error "$d/closure.py" "$out/inputs" --details \
  > "$out/closure.json"
sha256sum "$out/closure.json"
python3 -IB -W error "$d/test_closure.py" "$out/inputs" "$out/closure.json"
~~~

The current detailed JSON has SHA256
`d0c8a1035d343b488762ecce426abf10268ea3ea4ec86ea7c8e66986016acc29`.
The optional `--source-set` check for this observation expects
`cc3811ff4ffd48bb57483440c596a5606623bb8041f7448320cf7331f2795631`.
Drop `--details` for a short summary. The source set includes the files
rejected by scope resolution and the Python files read only for hashing.
The report records their paths separately. Changing a reader can also
change the report digest. The [category reader](categories.md) checks
an additional identity for reuse of the interval review.

Place only the 21 translations in `inputs` under the five named directories.
Keep logs and receipts outside. Both readers check the directory inventory
and reject symlinks, extra files and missing outputs. The tests reopen all
45 generated files and their native inputs and compare the reported names,
paths, inclusion edges and hashes. Changing `pair/AB.lean` while retaining
the old report fails that check. This source analysis used existing matching
translations and parsed their import headers.

## Source selection

[Headers.lean](Headers.lean) parses headers without elaborating the
modules. It looks up each explicit import with Lean's ordered source
search. [The second reader](bindings.py) requires the lexical site,
name, import flags and exact intended file to agree. This covers 1,105
header requests and 2,260 explicit import occurrences in the candidate
set. The selected graph retains 2,253. Ten external module names remain
at the package boundary. Implicit Init imports are excluded.

* The [views job](../../development/catalog.py) binds `Chain` on line 1
  of ChainDescription, `Queue` on line 1 of QueueDescription and `Unique`
  on line 4 of ViewsAudit to the views directory. Only
  `tests/framework/Chain.lean` and `Theseus/Library/IntList/Results.lean`
  drop out of the union. Other rows still import the invocation modules.
* [Comparison](../../../../tests/framework/invoke/Comparison.lean) needs
  `_root_.program` and [PropagationCases](../../../../tests/framework/synthesis/PropagationCases.lean)
  needs `Erase.program`. The edge through `ConditionsLoop.lean` line 2
  therefore has two binding contexts. The two generated files have distinct
  paths and names. Their bodies match the third copy, `InvokeCases.erase`.
  One copy of the physical ConditionsLoop source is charged in the union.
  Likewise the two imports of CtorArguments at lines 3 and 8 of
  [Logic.lean](../../../../Theseus/Logic.lean) count as two occurrences
  and one imported file.
* [The translation table](translations.json) fixes the definitions,
  flags, ordered C++ inputs and digests. [The reader](translations.py)
  follows quoted includes relative to the including file and then in
  include path order. It checks link headers and explicit instantiations.
  Its fragment excludes macro and conditional includes. The 21 missing
  files were generated and checked by 42 serial importer calls. The
  published commands reproduce all 42 argument lists. For the 23 existing
  native files the reader checks source paths, headers and byte identity
  only. These 44 translations cover 43 distinct C++ files. The
  [logic fixtures](../../../../Theseus/Logic/Programs.lean) add one generated
  Lean module and six more C++ files.
* [Python imports](driver_sources.py) follow the two jobs using the public
  development driver. Both reach the same eight local files via top-level
  imports. The declared `driver.py` and `catalog.py` cost 4,310 tokens in
  373 lines. Six imported files add 18,088 tokens in 1,519 lines. This
  includes all 3,605 tokens of [open_stack.py](../../development/open_stack.py)
  and all 3,965 of [replay.py](../../development/replay.py), even though
  the stack-specific checks run only for `finite-open`. A function-local
  import in `load(reader)` is outside both calls. Six other files supply
  only bytes for the catalog's digest check. They would add 52,892 tokens
  in 3,457 lines if counted as source data.

## Whole files and physical overlap

[The report](closure.py) counts the full file at every selected path,
including helper definitions and unrelated proofs within that file.
Declared scope begins with the named evidence, support and C++ inputs.
Expanded scope adds every file with [reviewed intervals](spans.md) for
that task and then follows its dependencies. The last column shows how
this changes unmarked Lean. All amounts are lexical tokens. Individual
rows overlap.

| Task | Unmarked Lean | Generated Lean | C++ | Python | Expanded unmarked Lean |
|---|---:|---:|---:|---:|---:|
| award | 505,642 | 33,895 | 844 | 0 | 642,073 |
| erase | 720,301 | 287,062 | 2,656 | 0 | 723,317 |
| reverse | 518,794 | 61,950 | 1,176 | 22,398 | 518,794 |
| queue | 582,657 | 58,545 | 1,709 | 0 | 719,088 |
| growth | 608,331 | 77,634 | 1,268 | 0 | 608,331 |
| unique | 511,418 | 46,740 | 1,036 | 0 | 645,574 |
| tree | 224,664 | 13,698 | 217 | 22,398 | 224,664 |
| failed-body | 273,398 | 5,437 | 295 | 0 | 273,398 |
| search | 293,520 | 116,616 | 649 | 0 | 293,520 |
| fifo | 405,557 | 26,814 | 1,230 | 0 | 405,557 |
| combined | 503,921 | 200,551 | 1,104 | 0 | 645,543 |
| Union | 1,414,089 | 524,263 | 6,081 | 22,398 | 1,417,105 |

Reverse and tree share the same eight Python files. Their union charges
1,892 lines and 22,398 tokens once. The earlier recount with per-module
source validation recorded 1,792 lines and 21,258 tokens. The new stack
and replay checks increase that scope by 100 lines and 1,140 tokens.
The Lean and C++ totals are unchanged.

The original table recorded 21,180 Python tokens and separately listed
51,067 for digest-only files. Its stated breakdown of 4,310 plus 16,850
adds to 21,160, leaving a 20-token discrepancy in that older account.
The historical report and source set had SHA256
`d8bedcee602ce00210cf2b038981ee34ed0565a7ad6df552005e75fb6d817091` and
`33041e4d3007ddce7eb1d70b6fd98d501d21cbc14ef03a9cdcd2354151923a3b`
respectively. This recount leaves the earlier records intact.

The shared launcher `tests/framework/invoke/One.lean` adds 3,016 tokens
to the declared union. It is already present in expanded scope. Of
1,057 unmarked Lean files, 141 have primary line categories for all their
114,137 tokens. The other 916 contribute 1,302,968 tokens without that
classification. The six generated files in the reviewed set also appear
in the 45 generated files here. The extra 21 translations account for
232,673 tokens of the generated total.

[Ten checks](test_closure.py) include independent reachability and
frequency counts, swapping Program contexts, rejecting each wrong views
path, hiding a link target with a nearer include and charging the whole
Python closure twice. The checked source paths do not establish the
objects or declarations actually used at proof time. Compiler output,
external packages, generator implementation costs, document and data
files and the pricing and post-job audit tools remain separate. This is
a static sensitivity analysis. It grants no trial or economic credit.
