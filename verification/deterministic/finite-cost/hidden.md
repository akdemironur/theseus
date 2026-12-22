# Source cost of hiding the stack representation

[StackConsumer](../../../tests/framework/finite-hidden/StackConsumer.lean) sees the projected main block and a contract. The public model still specifies the initial raw word, capacity, replies and behavior on failure. [HiddenTable](../../../tests/framework/finite-hidden/HiddenTable.lean) existentially quantifies the state inventory and its coding once for all operations. The caller uses initiality and closure of that same table. [StackRepresentation](../../../tests/framework/finite-hidden/StackRepresentation.lean) supplies the concrete choices to the provider and installation.

The new exact-result route costs **1,844 additional authored tokens** over the [open route](open.md) with the same support boundary. The seven application modules alone use five fewer authored tokens. Most of the extra work is in the table interface and proof automation. This comparison covers one stack library.

## Reproduce

Use the project root and the same two arguments as for [open.py](open.py). Set `native` to the directory containing the two public translations StackHeader.lean and StackProgram.lean. Set `entry` to the OpenEntry.lean emitted by ProjectEntry. Both scripts only read sources.

```sh
d=verification/deterministic/finite-cost
python3 -IB -W error "$d/hidden.py" "$native" "$entry"
python3 -IB -W error "$d/test_hidden.py" "$native" "$entry"
```

The reader retains the earlier inventories and prices. It additionally pins 14 hidden modules, five row checks and PublicEntry using the digest of their SHA256 lines sorted by repository path. It reuses PublicEntry's assignments from [public_cost.py](public_cost.py). The other new ranges in [hidden.py](hidden.py) specify an inclusive last line, category and site. The output records both endpoints, site, category and token count for every interval. ClientRows has only setup and audit, so its authored bill is empty. All nonempty authored bills and the union are cross-checked with the project meter.

The reader compares the split contract, state list and encoding against the pinned OpenModel, checks both nine-call expectation lists against the same headers, projected call sites and model, and computes the 36 expected row routes using [rows.py](rows.py). It checks static imports, invocation sites and audit anchors. Mutation controls cover direct and indirect leakage, wrong table updates, exposed coding, changes to the expected replies and proof checks, and unpriced or relabeled intervals.

## Reviewed source

M counts proof, adapter and hint tokens. U adds specification, model, representation, invariant and domain tokens. Total also includes setup and audit. These are physical source-file unions with no deduction for shared code. Each comparison route pays for the same eight finite framework files, EntryLink, ProjectEntry and OpenWitness. Reused OpenWitness appears once in each positive route. Hidden machinery comprises HiddenTable, HiddenClient and HiddenInstall. PublicEntry includes even its unused projector and emitter. No new proof is charged to the older route.

| Scope | M | U | Total | Lines |
|---|---:|---:|---:|---:|
| StackContract | 0 | 219 | 235 | 37 |
| StackRepresentation | 0 | 82 | 98 | 15 |
| StackLibrary | 8 | 31 | 54 | 12 |
| StackConsumer | 7 | 53 | 74 | 16 |
| HiddenLink | 13 | 24 | 46 | 12 |
| OpenWitness | 10 | 23 | 37 | 12 |
| HiddenOutcome | 4 | 24 | 44 | 11 |
| Seven positive modules | 42 | 456 | 588 | 115 |
| Earlier six positive modules | 46 | 461 | 560 | 108 |
| Hidden machinery | 1,228 | 1,531 | 1,628 | 171 |
| PublicEntry | 243 | 351 | 394 | 48 |
| Shared support including witness | 4,299 | 5,995 | 6,436 | 598 |
| Earlier positive with support | 4,368 | 6,466 | 7,014 | 707 |
| **Hidden positive with support** | **5,802** | **8,310** | **9,009** | **920** |
| Difference | +1,434 | +1,844 | +1,995 | +213 |
| HiddenSequences alone | 48 | 513 | 584 | 57 |
| Positive with support and sequences | 5,850 | 8,823 | 9,593 | 977 |
| StackIsolation and HiddenControls | 534 | 723 | 932 | 110 |
| StackCalls and HiddenAudit | 12 | 12 | 3,585 | 266 |
| All reviewed hidden files and support | 6,396 | 9,558 | 14,110 | 1,353 |
| ProviderRows alone | 4 | 4 | 1,668 | 141 |
| LinkedRows alone | 42 | 52 | 228 | 30 |
| Five row checks including LinkedRows | 58 | 68 | 4,988 | 439 |
| Both reviewed branches and row checks, deduplicated | 7,195 | 10,898 | 22,001 | 2,128 |

The public contract pays four representation tokens for the initial raw word. The separate representation pays 27 for the encoding, 46 for the represented domain and nine to install them. The caller's answer is supplied. [HiddenSequences](../../../tests/framework/finite-hidden/HiddenSequences.lean) is reported separately because it proves an additional general law over arbitrary sequences. The exact outcome root does not import it.

[LinkedRows](../../../tests/framework/finite-rows/LinkedRows.lean) now imports both EntryAudit and HiddenAudit, together with the supporting row checks, StackIsolation and ProjectEntry. Both compiled branches must be available for this final check. Its agreement theorem uses the two classifications at the concrete program. The dependency checks are charged downstream. [ProviderRows.inspect](../../../tests/framework/finite-rows/ProviderRows.lean) is invoked twice. The original invocation prints all rows and runs rejection controls. The silent invocation in LinkedRows supplies the hidden operations theorem and its own model. It visits all 36 direct body proofs, checking header selection, link, state transition, reply and branch path before the silent return. Both use the same expected rows. There is no second row log. The static reader checks both call sites and the inspection code. Successful elaboration of LinkedRows is separate evidence.

Exposing the inspection and adding its second invocation cost another 45 source tokens across the two downstream files, including four hint tokens for the heartbeat limit. The positive and sequence costs are unchanged.

## Whole import sensitivity

Counting every project Lean file reached by literal imports, the hidden provider costs 177,297 tokens, the caller 177,510 and the overlap 175,300. Adding the caller costs 2,210 or adding the provider costs 1,997. Both orders reach 179,507. Including the exact outcome and projector reaches 181,706 across 105 files. The hidden audit with projector and native CLI reaches 236,565 across 135 files. The combined audit with CLI reaches 244,456 across 150 files. These are alternative scopes. Do not add them to the reviewed spans.

The two native C++ files cost 296 tokens together. StackHeader, StackProgram and OpenEntry cost 4,227, 7,679 and 3,433 generated tokens respectively. External packages, Python tooling, timing, compiled terms, prior attempts and repair costs are outside the quoted totals. Static checks cannot attest execution, replay, or proof dependencies. This comparison grants no acceptance, first-attempt or transfer credit.
