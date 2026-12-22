# Whole-file costs of the eleven public rows

The [reviewed map](../README.md) supplies 182 declaration or audit
locations across the rows. Their **86 distinct files contain 50,946
tokens**. Counting all declared support and every matching project import
raises the unmarked Lean scope to **1,418,264 tokens**. This is a sensitivity
analysis of available sources. Both totals include unrelated declarations.
Missing imports can also hide work. The [resolved inventory](closure.md)
checks those imports with Lean and includes the missing generated inputs.

## Reproduce offline

Run from the [measured checkout](../README.md#reproduce-the-source-inventory).
The only output file is the report in a fresh
temporary directory. Omit `--details` for a short summary on stdout.

```sh
src=verification/deterministic/applications/costs
out=$(mktemp -d)
python3 -I -B -W error "$src/count.py" --details \
  --source-set 246dbc0f666fa605d2ea0eec405e47092b420ca1a2578e9a2599eb179b0fe559 \
  > "$out/inventory.json"
sha256sum "$out/inventory.json"
python3 -I -B -W error "$src/test.py" --report "$out/inventory.json"
```

The detailed report SHA256 is
`0d8ab820ed191953a3d8c6fdd687d26ef4cb2ee68c5204438fdb4f3be56cc89e`.
The [reader](count.py) checks the reviewed map with its own checker and
pins three readers. The source set digest covers sorted measured paths and
their exact byte digests. The report additionally records the reader and
map digests, each literal role reference, source line, subtotal, file,
row membership, import site, candidate path and unresolved name.
The [controls](test.py) compare a duplicate file against the meter,
check a diamond, exercise missing and ambiguous names and independently
reconstruct row reachability and overlap. A one-token overlap mutation
must fail.

## What changes with scope

All columns below count tokens. The first five count **unmarked Lean**
as an upper scope for handwritten material in those available files.
Generated imports are separate.

| Row | Direct | Declared | Unique matches | All matches | Exclusive | Generated in all matches |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| award | 1,205 | 1,335 | 505,642 | 505,642 | 417 | 30,858 |
| erase | 2,218 | 3,445 | 720,301 | 720,301 | 29,404 | 68,087 |
| reverse | 6,815 | 12,430 | 472,432 | 665,220 | 148,981 | 61,950 |
| queue | 2,055 | 5,531 | 582,657 | 582,657 | 919 | 55,508 |
| growth | 6,683 | 13,708 | 608,331 | 608,331 | 338,496 | 77,634 |
| unique | 1,868 | 4,488 | 511,418 | 511,418 | 2,581 | 43,703 |
| tree | 3,084 | 7,089 | 224,664 | 224,664 | 7,089 | 0 |
| failed-body | 4,208 | 16,442 | 273,398 | 273,398 | 14,358 | 5,437 |
| search | 5,521 | 9,006 | 293,520 | 293,520 | 44,162 | 116,616 |
| fifo | 10,321 | 23,382 | 405,557 | 405,557 | 34,383 | 26,814 |
| combined | 9,374 | 17,176 | 503,921 | 503,921 | 2,706 | 4,321 |
| Row union | 50,946 | 111,626 | 1,394,048 | 1,415,248 | 623,496 | 291,590 |

* **Direct** takes every file named by a row's evidence roles, including
  launch where present, diagnostics and audits. A witness and an operation
  in one file contribute once to that row. Across rows the operation
  role covers 13,983 tokens, client 8,132, link 7,214, outcome 5,076,
  witness 4,586, audit 8,245, diagnostic 12,375 and launch 3,155.
  Those role totals overlap.
* **Declared** adds row support, C++ sources, clients and headers of
  measured types. **Unique matches** follows only single-candidate project
  imports from those files. **All matches** follows every candidate.
  `directImports` in the report follows every candidate from direct files
  alone, reaching 1,386,762 distinct unmarked Lean tokens.
* **Exclusive** counts files reached by one row in all matches. The other
  517 unmarked Lean files contribute 791,752 tokens once. Of these, 83
  files with 173,507 tokens occur in every row. Summing all matches across
  rows would count 3,879,381 extra unmarked and 199,338 extra generated
  tokens. Even direct sums repeat 2,406 tokens because four rows use both
  [Public](../../../../tests/framework/invoke/Public.lean) and
  [Controls](../../../../tests/framework/invoke/Controls.lean).
* Roots listed separately as shared in the map enter the full totals below.
  Only [One](../../../../tests/framework/invoke/One.lean), with 228 lines
  and 3,016 tokens, lies outside the row import union. A file's presence
  in multiple scopes indicates common source, without establishing reuse
  of an installed proof or entitlement to a shared cost category.

| Available source class | Declared files | Declared lines | Declared tokens | With imports, files | With imports, lines | With imports, tokens |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Unmarked Lean | 144 | 10,387 | 120,123 | 1,059 | 109,377 | 1,418,264 |
| Marked generated Lean | 5 | 11,161 | 119,458 | 24 | 28,027 | 291,590 |
| C++ source and headers | 30 | 706 | 4,486 | 30 | 706 | 4,486 |
| Python support | 2 | 373 | 4,310 | 2 | 373 | 4,310 |

## Changes since the earlier inventories

In [CombinedMethods](../../../../tests/framework/clients/CombinedMethods.lean#L106),
`observerBA` now proves the header link directly at `getBA.link`. This
removes a dependency on the old combined entry body. The file grows by seven tokens
to 1,441 in 137 lines. Both erase and combined import it transitively,
so each row adds seven tokens and the union adds seven once. Direct,
declared, exclusive and generated totals are unchanged. The preceding
union was 1,418,257 unmarked Lean tokens. Its source set digest was
`40f2c29f02435f595c520e0fd430722dfb34b11e06a741f6617f110efc660865`
and the detailed report SHA256 was
`3747256b8808031af0d327f7531c2a9ede3465f060f26060d284fe3d8b1ef1d2`.

The earlier invocation profile checks added 113 lines and 1,469 tokens
of shared setup to 1,416,788 unmarked tokens. The task evidence and
the C++ sources stayed the same.

Before the Mini extraction the full unmarked Lean union was 1,417,099
tokens in 109,280 lines. The source set digest was
`40ee3608880edb8b0c3d2a9e18029006e8e22f2edb7a10a82f36a67de53f4973`
and the detailed report SHA256 was
`9e7729d301243ca7f157f1745abc855af3fb8f6b9cf468228cafc60f3a3db942`.
Only growth imports the two changed files. The loop and final append
now share `Scan.leaveFailure` while proving their own unwind destinations.
[Iteration](../../../../Theseus/Applications/Growth/Iteration.lean)
adds 92 tokens including the helper and
[Append](../../../../Theseus/Applications/Growth/Append.lean) drops 403.
Growth falls from 608,642 to 608,331 tokens including imports. The union
also drops 311 tokens and 16 lines. Direct, declared and generated counts
and the other ten rows are unchanged.

At `d8ccc57` the full unmarked Lean union was 1,417,077 tokens in
109,273 lines. The source set digest was
`f5843b9183caa47717ffac21e73e5489f9e6becae3a68ac3e53dad67abf36a83`
and the detailed report SHA256 was
`e13b51f3a3bdb998bff9a3fbb35d953925d73edc045cd7bd3bc3f30e5e6d094b`.
[LifetimeComposition](../../../../Theseus/Framework/LifetimeComposition.lean)
now imports [SegmentCut](../../../../Theseus/Logic/SegmentCut.lean) for
`Segment.prefix` and `Segment.factor`. The import graph for growth and
failed-body no longer includes `GuardModel` or the generated `Programs`.
Each row drops 8,255 unmarked and 7,780 generated Lean tokens.

Queue and FIFO still reach [Guard](../../../../Theseus/Logic/Guard.lean)
through [FifoCleanup](../../../../Theseus/Library/Concurrent/FifoCleanup.lean).
Moving the lemmas removes 382 tokens from Guard and adds 404 in SegmentCut.
The union therefore grows by 22 unmarked tokens, with no change to generated
totals, direct or declared prices, or evidence locations.

At `310c2a5` the full unmarked Lean union was 1,417,593 tokens in
109,290 lines. The source set digest was
`e6f55992a44bcd459ad40f13abc7ab9dfbee8ec633b4901569808629c9047786`
and the detailed report SHA256 was
`b8a00b98b0a223ffa517b6ebd1df15a5b0f3d28eb3518b7dc3410ed7672c6ad0`.
Three imported files account for the decrease of 516 tokens and 17 lines
from `310c2a5` to `d8ccc57`.
All direct and declared prices are unchanged.

| Changed import | Rows reaching it | Tokens removed once |
| --- | --- | ---: |
| [QueueActions](../../../../Theseus/Applications/QueueActions.lean) | award, erase, queue, unique, fifo | 30 |
| [ChainTurn](../../../../Theseus/Applications/ChainTurn.lean) | erase, reverse | 169 |
| [SeekClient.Calls](../../../../Theseus/Applications/SeekClient/Calls.lean) | search | 317 |

Restoring only those three earlier file digests in the `d8ccc57` source set
reproduces the `310c2a5` digest. No row reaches `CircularMode` or `CircularRead`, so the
Ring edits have no effect on this inventory.

At `6acbe30` the source set was
`ea2c96504602482148f6acd2019e940c0b7bfe54a6f153eb6979e652bea6ddb0`
and the detailed report SHA256 was
`4e08bdfe9d57666951024d404b19462574512ff39724de72dbeeb4acc2b028fb`.
Between `6acbe30` and `310c2a5`, two of the 202 map inputs changed.
All 182 evidence locations and all direct prices stayed the same.

* Removing `partial` from `exposeFacts` in
  [InvokeStore](../../../../Theseus/Framework/InvokeStore.lean) removes
  one Lean token. Queue declares the file. Award, erase, queue, unique
  and combined reach it through unique imports. Reverse also reaches it
  when following all matches. The full union therefore falls by one
  token from 1,417,594 and the excess from repeated counting falls by five.
* The [development catalog](../../development/catalog.py) extends
  `PHASE_ONLY` for direct views and synthesis modules. Reverse and tree
  both declare this Python input. The union adds ten lines and 57 tokens
  to the 359 lines and 4,237 tokens recorded after the earlier matching
  extension at `ad67756`. The fixed panel is unchanged.

The [traversal reader](../../traversals/count.py) supplies closure and
whole-file lexical counting. It uses the [meter](../../../../scripts/framework_measure.py)
comment stripping and token pattern, including quoted payloads. Lines
include blanks and comments. A whole path contributes once to a union,
equivalent here to deduplicating physical path and line pairs. The 915
additional unmarked and 19 additional generated files reached by imports
are reported as `importedOnly`. Explicit generator headers in the first
five lines mark 23 native imports and one Python-generated fixture.
Other files can contain generated material. Native source hashes in
comments are recorded without re-importing or authenticating them.

## Boundaries and remaining work

This reader extends the traversal scanner's canonical edges with literal
single-module imports after comment removal. It searches canonical
`Theseus` and `tests.framework` paths and the explicit public flat-module
directories in `FLAT`. It never consults compiled objects or infers path
precedence. Three ambiguous names affect reverse. `Chain` has framework
and views candidates. `Queue` and `Unique` have invoke and views candidates.
Following both adds 192,788 tokens to that row but only 21,200 to the
unmarked union. Neither scope establishes actual module resolution.

In this initial inventory twenty distinct project names have no source in those locations. Thirteen
appear in [PairBindings](../../pair/PairBindings.lean). The remaining
seven are `Program`, `EraseInput`, `StrideSource`, `RecurrenceSource`,
`TreeLibrary`, `TreeProgram` and `TreeShared`. See the
[development inputs](../../development/catalog.py),
[invoke guide](../../../../tests/framework/invoke/README.md) and
[tree guide](../../../../tests/framework/tree/README.md). Thus the tree's
zero reflects unavailable generated files. Whole-file counting also
exposes `EraseInput` on award via Public. Ten external package imports
are recorded by name. Dependencies beyond these boundaries, C++ include
search, Python import closure, 21 pinned documentation or data files,
compiler output and generated proof terms remain unpriced here.
The [resolved report](closure.md) includes the generated translations,
their source files and the Python imports used by the two driver jobs.

Exact mechanical and authored subtotals remain null. They require
reviewed span assignments, a complete support and generation inventory
and actual dependency checks. The report gives no paired reduction,
build, timing, transfer, blinded diagnosis or acceptance evidence.
