# Released checks in the B1 command table

The resolver has three readers for 34 serial stages in the released
inventory. They preserve the position of each key, including the gaps
between them. The current build has [its own reader](b1_current_build.py).
All four consume a supervisor stamp for each job. The stamp covers the
approved command, time interval, exit and receipt digest. A valid verdict
has `acceptance = false`. The enclosing driver must establish the revision,
tool identity, source isolation and order, then combine all verdicts.

| Reader | Jobs | Outer commands | Boundary |
|---|---:|---:|---|
| [Public checks](b1_publicroots.py) | 6 | 39 | Translations, tutorial, ordinary suite, central and synthetic replay, differential suite |
| [Generated groups](b1_morelegacy.py) | 24 | 32 | Generator controls, three original groups, two framework groups, their reports, individual and aggregate replay |
| [Prices](b1_legacyprice.py) | 4 | 12 | Two meters, source effort and paired stress |

These are recipe counts. A command may own many inner processes. Each
reservation identifies a first command or a stable prefix where output
paths depend on earlier generation. For such a prefix, `dispatch` expands
the complete argument list using authenticated producer records from the
same revision, tree and review. Readers reconstruct that list, bind each
log to its original bytes, check non-overlapping command intervals and
retain wall time, CPU and peak memory. The outer command and the inner
measurement are separate observations.

## Generated artifacts

[The inventory reader](b1_drawread.py) joins each group to the specified
generation and checks source and object hashes, names, imports and
kernel acknowledgements. Aggregate scope includes one representative
case. Counting every contributor to the aggregate as separately replayed
from an empty environment would overstate the evidence. Both the
original and additional groups keep their own schedules. They cannot
fill a new mode reservation.

## Costs

[The report reader](b1_priceview.py) checks the reviewed projection
of the original meter and its source inputs. For term costs it keeps
query construction, compares the retained query and consumes its saved
output. It excludes driver execution and the query writer. The legacy
meter needs the corresponding canonical executable and objects. The
other meter and the effort comparison need the canonical source input.
The paired stress reader covers four axes, five sizes and two passes.
Its provider and client cases cannot fill the separate B1 stress slots.

## Process-free controls

```sh
for suite in publicroots morelegacy legacyprice coverage resolver resolver_public
do
  python3 -IB -W error "verification/deterministic/test_b1_$suite.py" -v || exit 1
done
```

The three new suites passed 10, 9 and 11 tests respectively. The coverage
and two resolver suites passed 11, 14 and 1. They use public recipe data
and invented receipts. Controls include a changed log with identical
decoded lines, a changed producer log, a changed object, an omitted
replay option, a reversed search path and a changed term dependency. The tests
establish these reader properties only. Live artifact layouts and the
remaining stage implementations still require independent validation.
