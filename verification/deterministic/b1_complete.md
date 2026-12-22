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

## Development check

    python3 -IB -W error verification/deterministic/test_b1_complete.py -v
    python3 -IB -W error verification/deterministic/test_b1_resolver_public.py -v

Twenty synthetic checks cover both boundaries, grouped costs, partial
results, assistance, reused records, matched prices and paired stamps.
The [public table test](b1_resolver.md) verifies the actual command
descriptors against an invented authority. It first checks that an
extra fictional gate stays unresolved, then omits exactly that extra
gate from the example and requires the full reviewed table to pass
`catalog`. The three public proofs remain included.
