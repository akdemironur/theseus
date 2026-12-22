# Post-score history and caller audits

This opt-in check runs after all three selections have complete proof
evidence on one build. It gives no automation credit, edits no proof plan
and contributes no samples to the measured trials.

From the checkout containing that build, set `ONE` to the directory
containing the current recheck of the round-one assisted plan, `TWO` to
the current round-two assisted directory, `THREE` to the round-three
initial directory and `OUT` to a new directory. The last selection must
have all 39 complete cases on the original plan.
Each input must contain `inputs.json`, `summary.json` and `archive/`.

```bash
paths=("$ONE" "$TWO" "$THREE" "$OUT")
python3 -B scripts/framework_history_audit.py run "${paths[@]}"
python3 -B scripts/framework_history_audit.py check "${paths[@]}"
python3 -B tests/framework_history_audit.py "${paths[@]}"
```

The [driver](../scripts/framework_history_audit.py) pins the source,
proof and group manifests and revalidates all selected ledgers and
their engine. It requires the two earlier assisted plans on the current
engine and checks the third initial ledger against its frozen source,
proof and group hashes. The latter must have no predecessor.
It gives each audit a separate directory containing only
the required compiled inputs and local evidence. Each job records the
generated Lean, checked artifact, commands, logs, peak RSS and independent
`leanchecker -v` replay of the imported root and the new check. The
[controls](../tests/framework_history_audit.py) edit copies. Check mode
rereads the artifacts, commands and logs as data and recomputes the report.
It neither imports code from those directories nor starts Lean. Use run
mode with locally built, trusted archives to produce new proof evidence.

## What the two audits establish

* **History.** The 144 provider occurrences partition by hashes of all
  local Lean inputs and compiled modules in the full import closure,
  separately for each round. Distinct umbrella and standalone libraries
  stay separate. Each representative gets an exact type and origin check
  for its exported history theorem. The audit follows the kernel term to
  the matching provider and `Class.Cursor.resume`. It checks for these
  direct references as well as applying the existing import, dependency
  and axiom policies. A generated theorem `Transfer.completeHistory`
  uses that history directly, initializes one receiver, and closes its
  suffix with `Cursor.finish` or `Cursor.choose`. It retains
  `Header.Linked`, the actual `Entry`, constructor type, successful
  `Cursor.fold`, final observer, result and space premises. The final
  budget includes cleanup on either exit. Prefix length is arbitrary
  subject to those premises. The grammar is exactly the
  [public fold](../Theseus/Framework/Automatic/Series.lean) over a single
  receiver. Existence of a qualifying entry or an accepted fold for an
  arbitrary C++ program is outside that claim.
* **Caller.** All 117 measured caller modules get separate audits. Each
  rechecks the frozen caller judgment with the same evaluator boundary.
  The new check opens the proof lambda, identifies each bound law by
  its type and public shape or operation, and finds the actual projection
  applied to that binder inside the proof body. A binder used without a
  direct projection is rejected. The expected 432 binder observations
  include 425 direct uses and seven absences across the three fixed
  selections. Round one skips `Lag.ready` and `Ticket.exchange`
  in `PairedStream24`, `Ticket.exchange` in `PairedStream28` and
  `Ticket.vacant` in `PairedStream30`. Round two skips `Lifetime.submit`
  in `PairedStream30`. In round three the zero-channel cases
  `PairedStream28` and `PairedStream30` are expected to skip
  `Array.total`. Each public law must occur across the callers
  for its family. A recorded use establishes a syntactic projection in
  the kernel term. It counts neither dynamic calls nor how often a
  particular receiver is invoked.

In `summary.json`, inspect `rounds.v1`, `rounds.v2` and `rounds.v3`.
The third entry records the initial receipt and completeness alongside
the selected receipt. Names shared between rounds stay separate.
Each `histories` entry lists the representative case, covered case IDs,
dependency hashes, direct edges and suffix. The `callers` entries name
the law and projection for each binder and record a boolean `used`.
`use_by_family` totals uses by source family and law. The original
measurement remains the reference for first attempts, assistance,
authoring cost and run time.

## Development result

On the [frozen engine](FrameworkSnapshots.md#third-snapshot) the three completed plans
gave five history contexts per round. The three standalone contexts
covered ten cases each and the two combined contexts covered nine each.
All 117 caller audits and 15 history completions passed. The 264 module
replays include both imports and inspection modules. We observed 425
direct uses and exactly the seven absences above. All 13 evidence controls
passed. The one-thread run took 502.45 seconds with a peak of 2,089,908
KiB. The [serial procedure](FrameworkAcceptance.md#third-transfer-and-history-proofs)
regenerates these checks after both historical and current trials.

## Extending the audit

For another completed round, pin its independent proof, source and group
manifests, the expected mode and the original denominator. Record the
component families for each caller, the exact public names and return
kind, and a separate prediction for unused laws. Add the round to
`verify`, the counts to `coverage` and a corruption control. Keep the
per-case caller checks and exact dependency equivalence for history
grouping. A new contract shape or grammar needs its own typed completion
proof and projection check. Do not apply the current selectors by name
to a different signature or count a syntactic use as a semantic trace.
