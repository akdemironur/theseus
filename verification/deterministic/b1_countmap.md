# Declaration maps and scheduler counters

The comparison in each row changes the input proof while retaining the
same linking module for the two arms of each site. Pricing only that
link would hide all differences in method.

## Declaration maps

[The map proof](b1_map.py) takes a full explicit substitution or applies
`Assembly.align` and `Embeds.method`. Both arms use A, B, AB, BA and both
clients. They require an injective map covering all 37 local identifiers,
the two header embeddings, preservation of absent declarations and the
selected method under `Header.Linked`. A moves to BA slot 6. B moves
to AB slot 15. Controls change a receiver, collide fields, restore an
old layout, swap same-typed arguments or omit the destructor body.
The control for a missing choice uses the method and free-function
example. This comparison ends at declaration realization.

## Counters

[Both routes](b1_counters.py) prove the four equations for calls,
commits, returns and sequence numbers. The explicit proof uses trace
induction. The generated proof enumerates 252 candidate relations and
checks the increments and induction. Both cover every prefix from boot
under the supported two-worker scheduler, with the same adequacy proof
and without extra fairness assumptions. The scripts have two operations
for Cell and four for FIFO. Separate witnesses include a failed pop.
Publication counts once even after the reply.

## Development observations

| Site | Direct input | Compared input | Common link | Direct all | Compared all | Reports |
|---|---:|---:|---:|---:|---:|---:|
| A | 861 | 533 | 444 | 441624 | 441297 | 30 |
| B | 587 | 529 | 444 | 441183 | 441126 | 30 |
| Cell | 867 | 1694 | 431 | 365318 | 366157 | 16 |
| FIFO | 867 | 1694 | 451 | 527873 | 528712 | 16 |

The first three numeric columns count lexical tokens in the generated
input and linking modules. The last two source columns also charge
translations, prerequisites, controls, audits and inspected templates
separately for each arm. At these two sites the mapping procedure reduces
input size and the counter derivation increases it. Each of the eight
projections replayed four modules by name. The reader checked 92
assumption reports. These observations use prepared dependencies and
give no timing or promotion credit.

Run `python3 -IB -W error verification/deterministic/test_b1_countmap.py -v`
for four process-free tests. The [resolver](b1_resolver.md) retains the
four serial owners in each comparison.
