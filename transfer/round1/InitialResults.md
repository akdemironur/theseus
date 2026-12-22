# First transfer measurement with v1

The initial round missed the transfer target. No complete case received
automatic credit. These are self-authored applications. We finished both
campaigns before inspecting diagnostics. The exact
[selection](selection.json), [plan](initial.json) and
[original results](initial-results.json) remain separate. The ordinary
files contain the measurements and digests. The run directory additionally
retains the per-stage transcripts, profiles, commands, artifacts and audits.

| Family | Cases | Source shapes | Open caller passed | Intended rejection | Links | Stage seconds |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| RecordPair | 10 | 7 | 10 | 10 | 0 | 232.04 |
| Lag | 10 | 9 | 0 | 0 | 0 | 195.35 |
| Ticket | 10 | 10 | 1 | 1 | 0 | 199.24 |
| Both dynamic interfaces | 9 | 9 | 6 | 9 | 0 | 262.47 |
| Total | 39 | 35 | 17 | 20 | 0 | 889.10 |

All 39 imported programs, 39 execution witnesses, 39 fixed results, 39
complete coalesced searches, 39 ordered allocation inventories with an
empty boundary and 156 native observations matched. The native results use
Ubuntu GCC 15.2.0 and Clang 22.1.2 at O0 and O2. No ordinary exhaustive
depth-first search or concurrent scheduling credit is claimed here.
These results agree with the specifications. The failures below concern
proof automation and its input, with no language discrepancy.

The denominator is 369 groups. The evaluator recorded 182 passes, 20
matched controls, 19 unexpected control outcomes, 19 unresolved obligations,
51 unclassified failures and 78 blocked groups. It counted all 48 provider
attempts including the two components of each combined case. These reuse
three distinct provider claims. Each provider failed during elaboration.
Every link and downstream safety check was blocked.

* The smallest provider example is the single invocation in
  [the plan](attempt.py). All three failed with `Unexpected syntax` at
  `cpp_enter using link`. The reference entry rule cannot synthesize an
  existential class realization. A representation, resource laws and
  proofs of implementation are substantive inputs. They must be charged.
* Twelve calls to `cpp_client` left an `Expression` goal for a final
  integer literal, including LagA and TicketA. An early nested return
  already had a separate rule for literals. Seven Lag cases, including
  LagB, instead needed a `Local` proof to read an outer integer across a
  newly entered block. All 19 wrong-target checks failed at the control's
  `change` before establishing the intended false equality.
* PairedStream24, 28 and 30 (draws 0, 4 and the lower corner) stopped at
  Lean's unused-variable error for `testV` and/or `actW` or `testW`.
  A short circuit or early return can make a public premise unused. The
  repaired plan marks **all** method binders as potentially unused. It
  keeps every premise, the theorem type, the warning policy and the audit.

The proof ledger used Lean 4.37.1, one worker, 25 million heartbeats per
command and 240 seconds per stage on an Intel i9-10850K. Other development
jobs ran concurrently. The maximum caller stage RSS was 1,822,328 KiB.
First-pass direct client invocations took 156 proof tokens in total,
separate from 2,820 statement tokens. Body invocations took 288 tokens,
separate from 2,832 statement tokens. There were 944 tokens of byte-distinct
public model files. Expanded counts, helper generators, per-role time,
profiles and artifact sizes appear in the result file. The failed
invocations are costs, with no credit for completing the underlying task.

## Reproduction

Use the engine at `6f6d6f3` with the measurement scripts in this directory,
or the revision containing this report and preceding the first repair.
Start with [the initial commands](FirstPass.md). Keep the same shell,
working directory and paths for the following commands.

```sh
python3 -B "$v/evidence.py" "$work" "$work/combined.json"
python3 -B "$v/evidence.py" "$work" "$work/combined.json" --check
python3 -B "$v/generators.py"
python3 -B "$v/generators.py" --replay paired 1
python3 -B "$v/regression.py" run "$work/minima"
python3 -B "$v/regression.py" check "$work/minima"
python3 -B "$v/shrink.py" run "$work/synthetic"
python3 -B "$v/shrink.py" check "$work/synthetic"
```

The comparison checks each stable outcome against the published record.
Machine-specific digests, times and memory describe that run only. The
second command also checks all measurements against the new local ledger.
The [reductions](regression.py) retain a mutation, guard and result in
each program. The paired case keeps both receivers and the short circuit.
The negative checks still have to stop at the original stage.

The [synthetic control](shrink.py) replays RecordStream00, point 83712503:0,
then reduces the typed draw from `[1,1,0,21,27]` to `[1,1,0,0,0]` and
confirms the minimum independently. All four trials import the program
again. Each requires the original source shape, both receivers, a tie,
the open caller, the separate witness and exactly one unresolved equality
`0 = 1` at the result. This control illustrates shrinking a *wrong target*.
The natural failures above are separate regressions.
