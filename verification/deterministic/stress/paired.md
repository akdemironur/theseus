# Two proofs of the same stress inputs

[The original samples](README.md) each supplied one proof strategy.
[pair.py](pair.py) builds the other proof against the same imported
definitions. Both strategies establish the open Queue caller under its
public specification, the signed reference procedure for every valid
input, or the completed member certificate with the same seven-slot
budget. Both links establish the same program result. The independent
walks give 23 in the Queue cases, 1 in the guard cases and 24 after
constructor failure.

Each cell shows **eager / planned**. Invocation tokens include `:= by`
and the full plan at its use site. The comparison uses the value of
`Stress.provider` for guards and `Stress.caller` elsewhere.

| Input | Invocation tokens | Distinct scoped expressions | Depth | Binder depth | Proof.olean bytes |
|---|---:|---:|---:|---:|---:|
| Calls 2 | 4 / 16 | 1,131 / 1,124 | 53 / 53 | 3 / 3 | 56,560 / 56,240 |
| Live 2 | 4 / 18 | 1,456 / 1,449 | 61 / 61 | 3 / 3 | 68,048 / 67,728 |
| Guards 1 | 6 / 17 | 505 / 505 | 27 / 27 | 6 / 6 | 76,040 / 76,040 |
| Guards 2 | 6 / 30 | 702 / 702 | 32 / 32 | 7 / 7 | 99,648 / 99,616 |
| Members 1 | 4 / 17 | 3,570 / 3,596 | 272 / 272 | 9 / 9 | 211,720 / 213,048 |
| Members 2 | 4 / 27 | 4,746 / 4,797 | 350 / 350 | 9 / 9 | 267,456 / 269,608 |

| Input | Expanded occurrences | Sampled proof heartbeats |
|---|---:|---:|
| Calls 2 | 12,377 / 12,359 | 5,105.111 / 1,956.099 |
| Live 2 | 21,723 / 21,705 | 5,750.000 / 2,859.259 |
| Guards 1 | 3,593 / 3,593 | 2,072.796 / 1,305.803 |
| Guards 2 | 5,955 / 5,955 | 3,181.108 / 1,849.033 |
| Members 1 | 1,277,069,721,623 / 1,262,312,753,245 | 23,365.107 / 23,109.200 |
| Members 2 | 148,902,837,566,833 / 148,831,677,248,013 | 47,538.671 / 46,952.459 |

**Keep eager as the default.** Every explicit invocation grew. Both
member proofs have fewer expanded occurrences yet more distinct
subexpressions and larger files. Each planned route adds a support
module. The heartbeat samples cover elaboration with the planner
already compiled. They omit plan generation, support compilation,
link, audit and kernel costs. The two arms ran at different times on
a shared host. A single observation per cell cannot establish a speedup.

## What was checked

The input reader checks the original catalog, receipt, observations and
module digests. Both recipes must agree on the C++ source and header,
specification, answer, root names, link, witness and any separate caller.
The new proof path contains only the corresponding program or library
objects and needed support. Other local modules enter at link and audit.
The prior proof path stays outside the import path.

[Judgments.lean](Judgments.lean) reads both payloads directly, requiring
one occurrence of each selected name per module, identical universe
parameters, closed types and structural equality of the statements. A
comparison of the one-member and two-member proofs illustrates why the
local definition matters. Both types refer to `Stress.expected`. Comparing
the body of that definition rejects the changed destructor inventory.
The same input object check separately prevents interchanging two
`Stress.program` constants with different bodies.

Across the six jobs 44 theorem statements were compared directly and
eight theorem occurrences came from unchanged caller or witness objects.
Two local specifications were compared by value. The audit required
the same 52 named axiom reports and the public dependency checks.
The kernel acknowledged `Proof`, `Link` and `Audit` in each case.
Only these 18 added module occurrences receive replay credit here.

| Input | Added arm | Proof seconds | Proof peak KiB | Kernel seconds | Kernel peak KiB | Resolved modules |
|---|---|---:|---:|---:|---:|---:|
| Calls 2 | eager | 0.804 | 1,426,312 | 1.808 | 1,162,620 | 2,894 |
| Live 2 | eager | 0.829 | 1,430,356 | 1.808 | 1,162,464 | 2,894 |
| Guards 1 | eager | 0.628 | 1,417,872 | 2.585 | 1,139,848 | 2,827 |
| Guards 2 | eager | 0.703 | 1,419,896 | 2.560 | 1,140,172 | 2,827 |
| Members 1 | planned | 2.335 | 1,470,244 | 2.310 | 1,144,320 | 2,836 |
| Members 2 | eager | 4.219 | 1,476,172 | 2.887 | 1,144,048 | 2,835 |

## Guard depths 4, 8 and 16

The additional public samples use the [updated catalog](README.md#catalog-revisions).
Both proofs preserve the same universal signed result and reference update.
The paths either skip an enclosing branch or reach a safe increment below
one. Both links and the separate witness yield one. Each pair checked eight
axiom reports per arm, six changed theorem statements by structural
comparison and the common caller and witness by object identity. The
kernel acknowledged eight modules in the planned path and the three
additional modules in the eager path. Each original receipt passed
21 checks, including the audit omission and wrong-result controls.

| Guards | Plan nodes | Tokens eager / planned | Distinct | Expanded | Depth / binder depth | Object bytes eager / planned | Sampled proof heartbeats eager / planned |
|---|---:|---:|---:|---:|---:|---:|---:|
| 4 | 19 | 6 / 48 | 1,078 | 10,447 | 42 / 9 | 150,032 / 149,936 | 4,987.981 / 3,141.390 |
| 8 | 35 | 6 / 84 | 1,878 | 21,159 | 62 / 13 | 267,520 / 267,296 | 9,633.851 / 6,592.137 |
| 16 | 67 | 6 / 156 | 3,670 | 49,495 | 102 / 21 | 568,576 / 568,096 | 23,660.838 / 18,466.507 |

The two strategies have the same term counts and depths in each row.
The larger plan saves sampled elaboration work in these observations,
with an extra support module and longer invocations. The eager default
stands. To reproduce, use the [planned sample](branches/README.md) and
[observation](README.md) commands with the selected depth and a distinct
output path, then the focused command below with `axis=branches` and
`arm=lazy`. Use the same native inputs and support for each pair.

## Focused command

From the repository root use the original directories described in the
[receipt guide](receipts.md). Set `observed` to the corresponding
[measurement](README.md) directory, `record` to an unused external path
and `axis size arm` to the **original** selection. The additional arm
has a 240 second limit per stage, one Lean thread and the existing
25 million heartbeat ceiling on compilation.

~~~bash
src=verification/deterministic/stress
unset THESEUS_PROJECT LEAN_PATH LEAN_SRC_PATH
export LEAN_NUM_THREADS=1
params=(--record "$record" --observation "$observed/report.json"
        "$catalog" "$sample" "$axis" "$size" "$arm" --support "$support")
python3 -IB -W error "$src/pair.py" "${params[@]}"
python3 -IB -W error "$src/test_pair.py" "${params[@]}"
~~~

The [reader tests](test_pair.py) need only the retained outputs. They
reconcile both term scans, closure inventories, kernel acknowledgements,
proof profiles and compiled object sizes. Controls cover switched inputs,
identical strategies, changed statements, spliced objects, missing checks,
altered charges and false acceptance flags. [Further inputs](scaling.md) cover both Queue axes through 16 and
constructor rollback through eight. Independent trials and separate
search and reconstruction costs remain open.
