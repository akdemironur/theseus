# Ordered delivery accounting

[The two delivery owners](b1_complete.py) consume an exact reviewed
command inventory, the earlier [decision](b1_decision.md) and live
evidence. Their receipt shows what was observed and charged. It cannot
turn a missed requirement into a successful run.

## Reader contract

Use a private independent supervisor for all inputs to `Context`. Supply the exact live returns of `b1_coverage.check`, reviewed `b1_resolver.resolve`, `b1_barrier.account` or `check`, `b1_edit_review.supported` and `b1_decision.check`. Supply the source roster, matrix, slot inventory and historical preservation validation used for the checkpoints. The barrier has to include all 20 separately authorized edit joins and all stopped attempts to date.

The independent `custody` record binds the live review, run, clock, revision, tree, snapshot, historical validation digest, first `release` digest, final `assisted` stamp digest, `isolation`, `cleanExport`, `authority`, `afterNs` and `utcAfterNs`. The supervisor must authenticate this record, its physical source and workspace guarantees, and its chronology after the decision. The reader cross-checks its identities against the checkpoint and rejects historical receipts as B1 results. It has no ability to certify a filesystem's origin on its own.

1. Project all prior barrier events up to the opening reservation, excluding the opening itself. Use `dispatch(ctx,job)` to produce the packet. The opening context has no live effort result yet. The supervisor uses the exact descriptor and `wire(packet)` as stdin, and keeps both process clocks, user and system time, peak KiB, command digest, exit status and stream hashes. The owner receipt is `{"request": packet, "anchor": anchor}` using canonical `wire` bytes. The authenticated receipt stamp uses the inner interval. Reconstruct from a barrier projection that now includes this stamp via `opening = check(ctx,job,None,anchor)`.
2. Authenticate `delivery(ctx,opening)` separately and pass that exact record to `b1_assist.Session.delivery`. This binds the choice to the unchanged release and final assistance head. Use `impact_evidence(folder,review,src,authority)` after the actual `legacy/effort` reader returns its checked dictionary. The closing context requires this return and the same price digest as the earlier decision. It never calls the meter again. The opening also checks paired owner stamps against the decision and the preceding execution record. An ineligible choice remains ineligible.
3. Bring an ordered `Reading` per prior command owner other than the two anchors. Include named commands, controls, conditional groups and all confirmed assignments. Each wraps the actual `b1_checkpoint_join.Checked` instance, observed worker count, invalidation evidence paths and an optional independently reviewed continuation identity. The latter must carry the exact same-run stamp, clocks, reader and result digest. Always keep the original full charges. Recovered evidence does not supply new execution or semantic reuse credit.
4. For matrix slots, use the existing per-child checkpoint schema. Set `policy` to the slot digest, including for its corresponding confirmation. Non-matrix children use the approved job policy and empty control and replay lists. Paths identify real fields of the checked result. Use the original registry reader's digest wrapped as `{"registry": digest}`. For first-seal and confirmations retain the exact respective return dictionaries. A partial child carries actual control and replay subsets in original order with a non-checked disposition. Missing children are rejected. Evidence at prior checkpoints must match exactly. A skipped conditional or A5 stop must already be authorized in the checked checkpoint.
5. Use `dispatch(ctx,job,opening)` on the complete prefix excluding only the independent-check owner. The independent process receives the compact digest packet and produces the canonical acknowledgement. The supervisor writes the owner receipt and closes the full barrier. Recompute via `check(ctx,job,opening,anchor)`. The prefix digest excludes the last stamp and the closing report includes it, avoiding a circular digest. Preserve all input records and source files. The closing report distinguishes reservation keys, owners, extra joins, retained work, historical references and stops. The combined cost includes executed joins and stopped attempts only once. Checkpoint supplements stay under their original archives.

For readers with [named projection maps](b1_checkpoint.md#trusted-inputs), use the same `projection_child(slot)` at both anchors. These readers return complete results or fail. A partial child cannot replace one of those results. Other readers keep their own rules for reporting misses and partial results.

Independent reader outputs, visibility, command evidence, physical custody, first-pass noninspection, any continuation approval, and barrier costs have to come from the underlying validated sources. The adapter cannot derive these from stdout, statuses or untrusted serialized summaries. It never issues a pass verdict, launch grant or acceptance credit. Semantic misses remain visible. A failed or missing mandatory gate that prevents a valid full barrier leaves the run incomplete.

## Outcome decisions

The [closing reader](b1_outcomes.py) returns `account.outcomes` with one
entry per fixed outcome, one per mandatory theorem and one for the
shared dependency experiment. The closing packet commits to this
object. Each entry gives the base rows, projected evidence hashes,
`missing`, `failed`, `notStarted` and the specific observations. Look up
each key in `account.keys` for the reader, roles and receipt. A malformed
handoff fails the check. A measured miss gives `failed`. Missing evidence
gives `incomplete` in the absence of a recorded failure. A local `met`
covers only that entry. Economic impact, experimental promotion,
external transfer and the full release have separate conditions.

| Entry | Evidence needed beyond the checked role lists |
|---|---|
| 1 | The [pilot](b1_overlap.md) must give two distinct successful kernel processes on different workers in the same batch. Recompute the intersection of their observed lifetimes. A smaller pair may establish overlap even if larger pilot arms stopped. |
| 2 | Both six-arm [provider comparisons](b1_substitution.md) must refer to the original method, link and result ledgers, including both include orders and the broken provider. Also require the map and transport rows. |
| 3 | Recompute eight medians from five pairs each for two edited modules, two passes and two controls. For every median both search steps and elaboration must improve strictly. Check omitted search on four additional subproof comparisons, without imposing a speed threshold there. Include both independent editor observations. |
| 4 | Bind all ten [invocation rows](b1_invoke.md) to the five expected results, actual input levels, claims, worker exports and zero residuals. Inspect assistance separately. |
| 5 | Use the full `b1_specification.check` result for each of the eight owners. The evidence path for owner `i` is `["arms", i]`. Match that arm's individual receipt. Check the four debit findings, witnesses, mutations, ownership reports and equivalence or unresolved control. Notices contribute no proof. |
| 6 | Match the original public score to the unassisted stack decision and to the original evidence identified in the confirmation. Require public coverage and no unresolved work. A retry cannot fill this slot. |
| 7 | Compare the four pairs of [installations](b1_installations.md) with their actual receipts. Bind the aggregate and root replays to the scope inspection. Installation results by themselves supply no individual replay credit. |
| integrated | Match the [workflow](b1_workflow.md) prerequisites to the same installation observations. Require the five B objects from that trial, edited sources, claims, incompatible observation, original replay before reconstruction, and both cost components. No net speedup is inferred. |
| theorem/joint, theorem/transport, theorem/reuse, shared | Require every base application, control and replay for the corresponding [fixed rows](matrix/README.md). The three theorem entries cover 18, 8 and 40 slots. Shared covers 16, including the change control. Repeated citations of the same key add no executions. |

Before dispatching the closing command the independent supervisor may
compute `summarize(ctx, projected, records, joins)` with no inspections
from the same authenticated data used by `cover`. Obtain the inspection
scope for 4 and 7 from this projection. Each binds the revision, review,
tag, exact child records and ordered requests. For each tag supply
`Context.inspections[tag] = Inspection(scope, findings)` from independent
review. Each requested name maps to `{"report": digest, "met": bool}`.
The supervisor authenticates the underlying reports, their correspondence
to that scope and their conclusions. A hash cannot do this. Omit an
unavailable inspection. Its requests remain missing. Supplying it for
an incomplete group or for different receipts fails.

* For each of `award`, `erase`, `queue`, `unique` and `combined`, check
  the actual input class, generated support, provider isolation and
  absence of task-specific handwritten proof steps, hidden registrations,
  hints or special generator branches. The worker's qualification field
  stays empty.
* For `isolated`, `aggregate` and `individual`, reconcile every body and
  skipped or shadowed occurrence in that scope, including package roots.
  Require separate evidence for the individual bodies. The campaign
  aggregates alone cannot supply it.

Use the same independent handoffs when reconstructing the closing receipt.
The reader accepts no worker-proposed outcome table. The development tests
use artificial observations, including a zero median and an installation
change. They confer no acceptance credit.

## Development check

    python3 -IB -W error verification/deterministic/test_b1_complete.py -v
    python3 -IB -W error verification/deterministic/test_b1_outcomes.py -v
    python3 -IB -W error verification/deterministic/test_b1_resolver_public.py -v

Thirty-nine synthetic checks cover both boundaries, grouped costs, partial
results, assistance, reused records, matched prices and paired stamps.
The [public table test](b1_resolver.md) verifies the actual command
descriptors against an invented authority. It first checks that an
extra fictional gate stays unresolved, then omits exactly that extra
gate from the example and requires the full reviewed table to pass
`catalog`. The three public proofs remain included.
