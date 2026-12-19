# Development stress results

The [stress experiment](Stress.md) isolated two obstacles to automatic
verification. At depth two a proof rule could not return from a nested
block. Repeated queue calls eventually exceeded the process time limit.
The tables retain the original runs. These are development diagnostics
on shared hardware. They count repeated executions of the same generated
proofs separately and carry no transfer or handwritten effort credit.

## Queue

Both the source and the generated commands were byte-identical across
the revisions. Each open caller uses 29 specification tokens, four invocation
tokens and no hints. The linked proof, audit, independent witness, wrong
answer controls and both replays must all pass. A timeout stops that row.
Timing units are seconds. Each pair gives the first invocation and then a
warm repeat, each in a fresh project directory with no proof output reused.

| Axis | N | Source tokens | Before | First improved run | Improved replay |
|---|---:|---:|---|---|---|
| live | 1 | 54 | 0.815 / 0.866 | 0.816 / 0.766 | 0.815 / 0.816 |
| live | 2 | 59 | 0.916 / 0.966 | 0.815 / 0.866 | 0.866 / 0.866 |
| live | 4 | 69 | 1.267 / 1.217 | 1.016 / 1.016 | 1.016 / 1.066 |
| live | 8 | 89 | 1.867 / 2.321 | 1.517 / 1.467 | 1.466 / 1.467 |
| live | 16 | 129 | 51.659 / 55.778 | 2.770 / 2.720 | 2.619 / 2.469 |
| calls | 1 | 50 | 0.816 / 0.765 | 0.765 / 0.765 | 0.765 / 0.765 |
| calls | 2 | 63 | 0.866 / 0.866 | 0.866 / 0.816 | 0.966 / 0.866 |
| calls | 4 | 89 | 1.167 / 1.166 | 1.016 / 1.016 | 1.066 / 1.066 |
| calls | 8 | 141 | 45.149 / 47.304 | 1.467 / 1.316 | 1.417 / 1.517 |
| calls | 16 | 245 | proof timeout 240.001 / proof timeout 240.001 | import timeout 240.320 / 2.969 | 2.218 / 2.168 |

The original revision `15fe5c5` verified 18 of 20 rows. Both 16-call
proofs timed out. Eight calls succeeded on both tries. A separate
nine-call run reproduced the timeout in the same proof stage at 240.001 s.
With the state reduction from `d6d0add` the identical nine-call proof
took 1.467 s and all checks passed. This extra case is outside the sweep.

The first improved sweep verified 19 of 20 rows. During host memory
pressure the 16-call source import reached the time limit before its first
proof could start. The warm repeat passed. Retrying that import alone
finished in 0.60 s and emitted exactly the same bytes as the warm repeat.
One subsequent replay completed the individual cases but detected a
change to the meter source before finishing the report. That replay
failed validation and contributes no timings to the table. The next
repeat used pinned copies of the scripts. All 20 rows passed. These
repetitions give no bound on worst-case import or verification time.

## Proof cost

Each cell compares the original run with the pinned improved repeat.
HB is the sampled heartbeat count rounded to whole units. Memory is peak
proof process RSS in MiB. Bytes count the proof module. Replay time is
a separate kernel pass on that module. End-to-end time includes all
measurement stages that actually ran. A dash indicates no sample.

| Case | HB | MiB | Bytes | Replay s | End-to-end s |
|---|---:|---:|---:|---:|---:|
| live-01-first | 4961 / 4771 | 1367 / 1360 | 58824 / 59560 | 1.066 / 1.066 | 13.717 / 13.719 |
| live-01-warm | 4961 / 4771 | 1367 / 1360 | 58824 / 59560 | 1.016 / 1.016 | 14.224 / 13.419 |
| live-02-first | 6225 / 5750 | 1368 / 1362 | 66952 / 68048 | 1.016 / 1.016 | 13.970 / 13.418 |
| live-02-warm | 6225 / 5750 | 1369 / 1362 | 66952 / 68048 | 1.116 / 1.016 | 15.325 / 13.419 |
| live-04-first | 9172 / 7938 | 1374 / 1368 | 85032 / 86848 | 1.066 / 1.016 | 15.529 / 14.070 |
| live-04-warm | 9172 / 7938 | 1374 / 1368 | 85032 / 86848 | 1.066 / 1.016 | 14.725 / 14.070 |
| live-08-first | 19870 / 13220 | 1391 / 1384 | 131136 / 134352 | 1.066 / 1.066 | 16.072 / 14.871 |
| live-08-warm | 19870 / 13220 | 1391 / 1384 | 131136 / 134352 | 1.216 / 1.016 | 17.081 / 15.021 |
| live-16-first | 948983 / 27307 | 1505 / 1444 | 263280 / 269176 | 1.016 / 1.116 | 108.914 / 17.478 |
| live-16-warm | 948983 / 27307 | 1505 / 1444 | 263280 / 269176 | 1.116 / 1.066 | 116.093 / 16.877 |
| calls-01-first | 3945 / 3894 | 1363 / 1358 | 51560 / 52328 | 1.016 / 1.066 | 13.920 / 13.517 |
| calls-01-warm | 3945 / 3894 | 1363 / 1358 | 51560 / 52328 | 1.066 / 1.066 | 14.021 / 14.220 |
| calls-02-first | 5186 / 5105 | 1365 / 1358 | 55496 / 56560 | 1.116 / 1.116 | 14.774 / 14.872 |
| calls-02-warm | 5186 / 5105 | 1365 / 1358 | 55496 / 56560 | 1.066 / 1.116 | 14.120 / 14.973 |
| calls-04-first | 8276 / 7535 | 1367 / 1360 | 63368 / 64984 | 1.066 / 1.166 | 15.326 / 15.325 |
| calls-04-warm | 8276 / 7535 | 1367 / 1360 | 63368 / 64984 | 1.117 / 1.116 | 15.677 / 15.224 |
| calls-08-first | 829359 / 12430 | 1462 / 1364 | 79112 / 81912 | 1.016 / 1.066 | 95.397 / 16.575 |
| calls-08-warm | 829359 / 12430 | 1462 / 1364 | 79112 / 81912 | 1.167 / 1.166 | 97.949 / 16.877 |
| calls-16-first | — / 22356 | — / 1377 | — / 115688 | — / 1.066 | 242.699 / 19.883 |
| calls-16-warm | — / 22356 | — / 1377 | — / 115688 | — / 1.066 | 243.453 / 19.232 |

## Nested update

The two-level `--spot` regression on `45547ed` stopped after 0.615 s
with the hypothesis `x < 2` and an unresolved `Source.Body` for a block
containing the second guard. After the fallthrough rule in `15fe5c5`,
the same proof took 0.866 s and all checks passed. A separate `--smoke`
run passed eight of eight endpoints. Sixteen updates and sixteen nested
guards took 1.217 s and 2.318 s respectively in the primary open proof.

## Reproduction

Use the [commands](Stress.md#reproduction) with the driver and meter from
`bc8b570` and `THESEUS_PROJECT` pointing to separate built exports of
the two revisions. Use `--borrowed` for each sweep and `--neighbor` for
the nine-call diagnostic. The historical timeout and unresolved proof
return a nonzero status on both measurement and validation.

Each diagnostic ran one case at a time with one Lean worker, a
25-million-heartbeat command limit and a 240 s stage limit. The host was
a 20-logical-CPU Core i9-10850K with 30 GiB RAM, Lean 4.37.1, Ubuntu
Clang 22.1.2 and Python 3.14.4. Other development jobs were running.
The development exports rebuilt the changed modules and shared compiled
dependencies. Clean dependency and project build times and isolated
acceptance runs are separate measurements.

### Constructor failure

A separate development attempt on a partially constructed record was
interrupted after rapid memory growth. No peak was recorded for that
process. Reducing the trace to the first lookup of the receiver after
19 steps reproduced the growth with a single reflexivity goal for
`fieldOwner m none`. A watchdog stopped that check at 2,749,900 KiB.
The reduced prefix alone used 1,397,796 KiB. The repair instantiates
missing constructor arguments before asking the kernel for reflexivity
on a closed field equation. The same prefix and lookup then used
1,396,752 KiB. The two complete open proofs used 1,407,440 and
1,411,584 KiB in the staged rerun.
