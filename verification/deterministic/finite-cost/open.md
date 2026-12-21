# Open stack client and provider

The [open caller](../../../tests/framework/finite-open/OpenClient.lean) has
the entry statement and a public interface over an arbitrary program.
Its source closure contains neither the implementation bodies nor an
execution witness for this stack. The [provider](../../../tests/framework/finite-open/OpenProvider.lean)
sees the header and the model without the client's target. This split
adds **533 authored tokens** against the earlier [automatic exact
outcome](../../../tests/framework/finite-automatic/README.md), including
the projection and additional link machinery. The 36 method obligations,
nine calls and target value are unchanged. The [proof audits](rows.md)
match each live body and call to the list model and C++ source.

## Reproduce the source check

Use the project root. Set `native` to the directory with the two original
native imports `StackHeader.lean` and `StackProgram.lean` from the
[stack instructions](README.md). Set `entry` to the file `OpenEntry.lean`
emitted by [ProjectEntry](../../../tests/framework/finite-open/ProjectEntry.lean)
from that program. Both arguments name real paths. No proof, compilation
or translation command runs in either reader.

```sh
d=verification/deterministic/finite-cost
python3 -IB -W error "$d/open.py" "$native" "$entry"
python3 -IB -W error "$d/test_open.py" "$native" "$entry"
```

[open.sha256](open.sha256) pins the additions, including the projected
entry, and binds [the original inventory](inputs.sha256). The earlier
modules serve as comparison data. The open proof graph rejects imports
of those proofs. The checker compares the main block with the projection,
ignoring layout while keeping quoted strings intact. The reported
`bodyAtoms` counts each quoted string as one for equality checking.
All prices instead use the project's lexical counter, including the
contents of strings. The [new assignments](open-sites.json) use the
[original convention](README.md#prices) and are reconciled with both
the span reader and project meter.

## Boundaries and inputs

* [OpenModel](../../../tests/framework/finite-open/OpenModel.lean) is the
  original model minus the answer definition. The provider's only change
  is its model import. The generated declaration header, all bodies and
  stamps must match the pinned translation. The old table reader derives
  the client result 20,120,111 from the modeled replies.
* The caller supplies that value as the target. Its statement requires
  the exact initial state. [ParametricClient](../../../tests/framework/finite-open/ParametricClient.lean)
  registers one scoped rule to use that entry premise in `Main.begin`.
  The ordinary finite planner still chooses public operations. The scope
  activation costs ten hint tokens and the macro 33 adapter tokens.
  Generic proof rules remain available through `FiniteAPI`, and the
  advertised interface includes the model and its public encoding.
* `ProjectEntry` runs separately. Its selector costs 94 tokens. Its emitter
  costs 58 and explicitly names the input program and output declaration.
  The selector checks a unique integer main with no parameters or module
  initializer. The [entry link](../../../tests/framework/finite-open/EntryLink.lean)
  requires the exact header prefix and sole additional function, uniqueness
  and equality of initial dispatch. Only the [link](../../../tests/framework/finite-open/OpenLink.lean)
  brings the provider, full program and open caller together.
* [OpenWitness](../../../tests/framework/finite-open/OpenWitness.lean)
  drops the model import. It states the same numeric target directly and
  retains fuel 1024. The [exact outcome](../../../tests/framework/finite-open/OpenOutcome.lean)
  changes only the imports of the earlier automatic root. It still uses
  [FiniteOutcome](../../../Theseus/Framework/FiniteOutcome.lean) with
  the linked safety result and independent witness.
* [OpenAudit](../../../tests/framework/finite-open/OpenAudit.lean) checks
  module availability, proof dependencies, installation arguments and
  registered inputs in Lean. The static reader checks the source graph,
  prior registration inventory, new registration lines, invocation texts
  and the anchor points of that audit. No application-specific tactic
  branch was found in the generic helpers. The generator's two source
  bindings are fully charged. The synthetic controls perturb transitive
  imports, helper or answer exposure, scoped registration, projection,
  proof sites, link evidence, charges and the source seal.
* The downstream [EntryAudit](../../../tests/framework/finite-open/EntryAudit.lean)
  imports exactly `StackProgram`, `ProjectEntry` and `OpenAudit`. It
  checks the projected body and three rejection cases for duplicate,
  missing and wrongly typed entries. It excludes the projector and
  its command from the five positive proofs. Neither the earlier
  `OpenAudit` closure nor the public caller imports the projector.
  The static checks also reject a dropped direct import, premature
  exposure of the projector, altered rejection cases and missing
  dependency exclusions.

## Charged source

M counts proof, adapter and hint tokens. U also counts specifications,
models, representation, invariants and domain laws. Total adds setup and
audit. Lines are whole physical lines. Both comparison routes pay for all
eight finite engine files, including `FiniteOutcome`. No sharing deduction
or earlier user proof is applied.

| Scope | M | U | Total | Lines |
|---|---:|---:|---:|---:|
| OpenModel | 0 | 283 | 299 | 43 |
| OpenProvider | 8 | 31 | 50 | 12 |
| OpenClient | 18 | 83 | 99 | 18 |
| OpenLink | 6 | 17 | 35 | 12 |
| OpenWitness | 10 | 23 | 37 | 12 |
| OpenOutcome | 4 | 24 | 40 | 11 |
| Six positive modules | 46 | 461 | 560 | 108 |
| ParametricClient | 33 | 33 | 55 | 13 |
| EntryLink | 94 | 305 | 355 | 32 |
| ProjectEntry | 152 | 152 | 156 | 20 |
| Eight finite engine files | 4043 | 5515 | 5888 | 534 |
| Positive with all listed support | 4368 | 6466 | 7014 | 707 |
| Previous automatic positive with support | 4077 | 5933 | 6413 | 639 |
| OpenClientControls and OpenControls | 597 | 692 | 718 | 86 |
| OpenAudit | 4 | 4 | 1323 | 100 |
| Open union before EntryAudit | 4969 | 7162 | 9055 | 893 |
| EntryAudit alone | 71 | 105 | 284 | 41 |
| Open union with support, controls and both audits | 5040 | 7267 | 9339 | 934 |

The added audit charges 64 proof tokens for the four checks, 34 model
tokens for the altered entry, seven hint tokens for limits, 159 audit
tokens and 20 setup tokens. These downstream costs leave the positive
comparison unchanged.

For the whole project Lean imports excluding generated files, the provider
costs 176,974 tokens, the caller 175,942, and their overlap 175,079. The
second increment is 863 for adding the caller or 1,895 for adding the
provider. Both orders reach 177,837. The full positive closure including
the projector costs 179,711. Including controls, the first audit and
the native CLI reaches 231,510 tokens across 129 files. Adding
`EntryAudit` brings this to 231,794 across 130 files. The three
[downstream inspections](rows.md) add 4,825 tokens across three
files when charged to audit. The three generated Lean files
cost another 15,339 tokens, including 3,433 for the projected entry.

The static prices omit external packages, the C++ and accounting tools,
proof terms, object bytes, execution and prior repair costs. Source pins
and text checks cannot certify arbitrary elaborator behavior. The old
invocation recognizer still returns false for both extended commands.
The earlier resource failure and subsequent retirement proof remain
part of the [development history](../../../tests/framework/finite/README.md).
This comparison confers no fresh-run, first-attempt, speed or transfer
credit.
