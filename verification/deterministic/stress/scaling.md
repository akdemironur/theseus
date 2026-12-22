# Queue and rollback scaling

The [first comparisons](paired.md) have nine paired inputs including
five guard depths. Ten more now have both proof routes. The last
reserved input is a constructor with 16 completed members. Both original methods reached the 240-second ceiling.
[Grouping and cuts](prefix/grouped.md) later verified that input. This leaves **19 of 20** paired
inputs in this development series. All observations are single points.
The earlier and additional arms below are reported **eager / planned**.
A single value means both agree.

## Queue calls

The contract gives the same open caller for 1, 4, 8 and 16 guarded pushes
of 7 into a queue with 16 slots. Each must succeed. The linked result is
23. The plan removes seven distinct expressions, 18 expanded occurrences
and 320 serialized bytes in each of these four proofs. Invocation cost
grows from 14 to 44 tokens against four in the eager arm.

## Queue live scalars

The queue stays empty. Following a failed pop, the oldest live scalar
survives and the program returns 23. For 1, 4, 8 and 16 locals the
same three differences as for pushes persist. The number of expressions
grows faster. At 16 the plan needs 46 invocation tokens and 7,684
distinct scoped expressions.

## Constructor rollback

The 4- and 8-member proofs establish the exact exception and member
trace, the handler result 24, slot and storage claims, and rejection
of both a wrong result and a wrong order. At eight, planning adds 193
distinct expressions and 6,896 bytes. The larger planned proof compilation
also took longer in this observation. The earlier [two-member case](prefix/README.md)
details the shared logical specification. At 16, translation and both
input modules succeeded. The planned proof process reached the cap
before returning a proof object. The [cutoff reader](test_timeout.py)
checks the six completed predecessors, exact command and recorded
timeout, with no later object, success report or wrong-result credit.
See the [separate follow-up](prefix/grouped.md).

## What the measurements cover

Each new comparison uses the same C++ sources, exact translations, imported
library and program objects, common witness and public statements. The first
arm is the planned one. Its directories supplied seven named acknowledgements
per case. The eager reconstruction added only `Proof`, `Link` and `Audit`
with three acknowledgements. A [separate reader](test_pair.py) checked the logs of 68 theorem
comparisons plus the two `Stress.expected` definition comparisons. The [controls](test_check.py)
include moving the diagnostic one column while retaining the message.
For Queue the checked position follows the last instruction of the
regenerated `Wrong.lean`.

All counts below use `Stress.caller`. Depth and binder depth coincide
between methods. The serialized size is the entire `Proof.olean`.
Expanded occurrences count repeated edges with full multiplicity.
They are computed over the shared proof graph.

| Input | Plan nodes | Tokens | Distinct | Depth | Binders | Bytes |
|---|---:|---:|---:|---:|---:|---:|
| calls-1 | 4 | 4 / 14 | 1006 / 999 | 51 | 3 | 52328 / 52008 |
| calls-4 | 7 | 4 / 20 | 1380 / 1373 | 57 | 3 | 64984 / 64664 |
| calls-8 | 11 | 4 / 28 | 1880 / 1873 | 65 | 3 | 81912 / 81592 |
| calls-16 | 19 | 4 / 44 | 2878 / 2871 | 83 | 3 | 115688 / 115368 |
| live-1 | 5 | 4 / 16 | 1199 / 1192 | 58 | 3 | 59560 / 59240 |
| live-4 | 8 | 4 / 22 | 2036 / 2029 | 67 | 3 | 86848 / 86528 |
| live-8 | 12 | 4 / 30 | 3506 / 3499 | 79 | 3 | 134352 / 134032 |
| live-16 | 20 | 4 / 46 | 7691 / 7684 | 105 | 3 | 269176 / 268856 |
| prefix-4 | 8 | 4 / 47 | 7113 / 7213 | 504 | 9 | 380376 / 384168 |
| prefix-8 | 16 | 4 / 87 | 11907 / 12100 | 812 | 9 | 612840 / 619736 |

| Input | Expanded occurrences | Sampled proof heartbeats | Resolved imports |
|---|---:|---:|---:|
| calls-1 | 8689 / 8671 | 3893.832 / 1532.694 | 2894 / 2895 |
| calls-4 | 20821 / 20803 | 7534.514 / 2631.066 | 2894 / 2895 |
| calls-8 | 41981 / 41963 | 12429.794 / 4011.003 | 2894 / 2895 |
| calls-16 | 101389 / 101371 | 22355.871 / 6896.072 | 2894 / 2895 |
| live-1 | 14411 / 14393 | 4771.457 / 2151.223 | 2894 / 2895 |
| live-4 | 41449 / 41431 | 7938.4 / 4507.879 | 2894 / 2895 |
| live-8 | 106069 / 106051 | 13219.784 / 8705.032 | 2894 / 2895 |
| live-16 | 374061 / 374043 | 27307.367 / 20602.174 | 2894 / 2895 |
| prefix-4 | 4522153696596956641 / 4522152285956548309 | 135353.425 / 134069.022 | 2835 / 2836 |
| prefix-8 | 7102321267399532209489094625 / 7102321267398963230075681493 | 560802.982 / 557710.488 | 2835 / 2836 |

Proof seconds refer to a single invocation including startup and
elaboration. The [profile reader](profiles.md) sums the eligible
heartbeat samples. The kernel seconds and peak resident sizes cover
different module lists, three for eager and seven for planned. No inference
about a kernel speedup follows from those columns. Projection of shared
imports and separation of search from reconstruction remain open.
These observations retain the eager default.

| Input | Proof seconds | Proof peak KiB | Named replay seconds | Replay peak KiB |
|---|---:|---:|---:|---:|
| calls-1 | 0.729 / 0.565 | 1426220 / 1424340 | 1.908 / 3.691 | 1162576 / 1164660 |
| calls-4 | 0.954 / 0.665 | 1428236 / 1426784 | 1.958 / 3.865 | 1162524 / 1168200 |
| calls-8 | 1.305 / 0.715 | 1432588 / 1428928 | 1.858 / 4.167 | 1162772 / 1175756 |
| calls-16 | 1.933 / 1.016 | 1444928 / 1434984 | 1.858 / 4.695 | 1162444 / 1363436 |
| live-1 | 0.779 / 0.615 | 1428660 / 1426256 | 1.883 / 3.74 | 1162352 / 1165644 |
| live-4 | 1.03 / 0.766 | 1436432 / 1434800 | 1.882 / 3.916 | 1162472 / 1171084 |
| live-8 | 1.356 / 1.116 | 1453260 / 1448192 | 1.883 / 3.79 | 1162564 / 1167112 |
| live-16 | 2.386 / 2.068 | 1514548 / 1512716 | 1.908 / 3.89 | 1162828 / 1173840 |
| prefix-4 | 11.672 / 11.688 | 1489064 / 1489548 | 5.372 / 7.38 | 1146260 / 1149988 |
| prefix-8 | 47.849 / 50.566 | 1530192 / 1541068 | 18.123 / 20.305 | 1151380 / 1186920 |

## Inspect one input

The exact observer tool pins apply to `3b25c7e`. Keep each observation with
the sources and tools used to make it. Generate the catalog and support
objects following the [Queue](queue/README.md) or [constructor](prefix/README.md)
instructions. Use absolute external paths. For each completed new input
choose the corresponding `axis` and `size` and unused `sample`, `observed`
and `pair` directories. The commands below use Bash.

~~~bash
src=verification/deterministic/stress
export LEAN_NUM_THREADS=1
unset THESEUS_PROJECT LEAN_PATH LEAN_SRC_PATH
axis=calls
size=4
family=queue
if [[ $axis == prefix ]]; then family=prefix; fi
input=("$catalog" "$sample" "$axis" "$size" lazy --support "$support")
python3 -IB -W error "$src/$family/sample.py" "${input[@]}"
python3 -IB -W error "$src/test_check.py" "${input[@]}"
python3 -IB -W error "$src/observe.py" --record "$observed" "${input[@]}"
python3 -IB -W error "$src/test_observe.py" "$observed"
out=(--record "$pair" --observation "$observed/report.json")
python3 -IB -W error "$src/pair.py" "${out[@]}" "${input[@]}"
python3 -IB -W error "$src/test_pair.py" "${out[@]}" "${input[@]}"
~~~

The [phase selector](../development/phases.md) also accepts existing
receipts. The additional ten groups passed 22 receipt tests, two
measurement tests and three comparison tests each.
