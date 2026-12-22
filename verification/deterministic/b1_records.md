# Can one declaration record serve two proof steps?

[The shared dependency rule](pair/shared.md) records the declaration,
the ordered lookup and the facts a proof read. For B, the declaration
used to move the destructor to AB is also needed to justify a saved
operation on the edited implementation. These comparisons isolate the
cost of providing those reads through a common fact.

## Moving the declaration

[Four generated proofs](b1_record_map.py) use the imported A, B, AB
and BA definitions. They hold the shifted action, field positions,
target name and type fixed. The direct arm supplies a binding. The
shared arm projects it from the recorded fact. A duplicate at the end
of the function table preserves the first lookup but changes the ordered
read. Another control loses a previously absent declaration. For B,
changing only the destructor body also rules out the realization.

## Reconstructing the changed parent

[The revalidation producer](b1_record_reuse.py) rebuilds the updated
count and owner proofs using `Plan.Checked.use`. Both branches remain
in each parent. The new decisions include the current fuel policy.
Controls reject an exhausted search and an invalid absence fact.
The B comparison also generates transport and checks which declaration
the two readers consumed. In the specialized arm the extra transport
producer runs after the parent. It cannot supply a premise to that parent.

[The overlay](pair/edits.py) changes exactly one span per public
header. Two modules can use the same relative include path with different
contents. Only write and read of EditA and EditB change working directory.
The reader reconstructs the edited files and their ordered hashes, checks
the directory and looks up those hashes by module. Original modules
continue to require the original hashes. The input list and file digests
come from reviewed source. A receipt cannot choose its own replacements.
Both changed header copies add 443 tokens together in each affected job.

## One mutation at both consumers

[Two ordered jobs](b1_record_change.py) apply `Pair.Rejection.leaky`
to both consumers. Each proves refusal at both the transport and replay
steps. Each also constructs a second pair of proofs with the same types.
The audit follows the argument of the actual binding or projection call.
It accepts each pair and rejects both ways of crossing the copies.
For the shared arm the rejection proofs must also consume the same
`ReadRole.sourceB`. Statement equality alone would miss this distinction.

## Development observations

The [projection code](b1_records.py) generates a separate Lean file
for the binding producer. The table gives lexical tokens of the generated
positive module and producer separately. The last column counts assumption
reports across both arms, including the controls.

| Site | Direct | Shared | Producer direct / shared | Reports |
|---|---:|---:|---:|---:|
| A to BA | 352 | 354 | 44 / 79 | 10 |
| B to AB | 337 | 339 | 44 / 79 | 12 |
| Count edit | 815 | 911 | none | 7 |
| Reset edit | 972 | 1,127 | 44 / 79 | 13 |
| Same destructor at both sites | 555 | 717 | 44 / 79 | 22 |

All 50 generated modules passed elaboration and named kernel replay in
ten separate output directories with development prerequisites. Their
64 assumption reports and the declaration audits passed. Both pairs of
native write and read reproduced the exact changed translations and
rejected the original header digests. The positive module grew at every
site. Full job prices also include prerequisites, generated support,
review, translations, archive and tools. These counts support retaining
the specialized routes. They do not estimate a speedup or an edit saving.

From the project root these process-free tests check command selection,
proof sources, isolation, pricing, receipts and synthetic failures.

```sh
python3 -IB -W error verification/deterministic/test_b1_records.py -v
python3 -IB -W error verification/deterministic/test_b1_record_change.py -v
```
