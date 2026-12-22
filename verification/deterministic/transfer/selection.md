# Phase 12 selection evidence proposal

[selection.py](selection.py) checks the internal consistency of a proposed
metadata journal against the [matrix](../matrix/plan.json) and
[panel](../panel/direct-v1.json). **Transfer credit is always zero.** This
preflight cannot freeze an engine, choose a source, observe an author,
execute a proof or score a first pass. The only exercised inputs are
[synthetic metadata](test_selection.py). No transfer round is represented.

Run the synthetic controls from the repository root.

```sh
python3 -I -B -W error verification/deterministic/transfer/test_selection.py
```

The reader takes one UTF-8 JSON file and two externally retained SHA-256
pins. Its interface is `selection.py MANIFEST --policy-sha256 POLICY
--journal-sha256 TAIL`. Add `--lock-sha256 LOCK` to check agreement with
the [public Git lock](lock.md). The metadata-only command without this
option reports the lock digest without independently checking its basis.
Keep the policy and the latest journal pin outside the
manifest. The program only reads the manifest and pinned public
metadata, plus the exact bytes of three public client modules named in
[client.md](client.md). It never follows a manifest-supplied reference. No raw
source, seed, command, path, proof, residual or free-form justification is
an input field.

## Proposed envelope

The exact fields appear in `validate` and the synthetic example in
`proposal`. The outer object has `policy` and `events`. Hash JSON with
sorted keys, no spaces, ASCII escapes and no trailing newline. Every
`{kind,previous,evidence,data}` entry names the preceding entry digest,
starting at POLICY, and a distinct digest of its supporting receipt.
TAIL binds the last entry. A changed suffix or missing recorded failure
breaks that pin. A failure never disclosed to the journal leaves no detectable
gap. An empty failure list means only that none were reported. The journal
must have been independently witnessed as events occurred. Supplying fresh
pins together with rewritten records can defeat this check. The hashes provide no origin or timing guarantee.

The policy uses schema `theseus.transfer.selection/1`. It pins the two
public files by byte digest. `lock` names the selection and exclusion
procedures, eligibility fragment, class and scoring rules, oracle and failure
policy, engine and fallback, adoption test, rules, extensions, dependencies,
default tactics, visible examples and inputs, measurement, bounds, grammar,
law policy, fuel, priority, math and normalization. Each value is a digest
of separately reviewable evidence. Identifiers are nonempty ASCII tokens.
The eligibility reviewer must check the actual oracle and category. The
reader checks the recorded outcome, author separation and oracle digest. The ordered `pool` entries name opaque
provenance positions only, plus a disclosed fallback route for exhaustion.
They must be committed before opening any position. No future implementation
identifier belongs in that policy. Reader bounds are 8 MiB, 128 independent
positions per role and 4096 events. An oversized proposal stays unreviewed.

## Required order

1. Seal the public contract digests for `new-layout` and `new-owner`.
   The client author seals a generic script, both contracts and its allowed
   public inputs. The script digest must match the ordered relative checksum
   lines for the committed public client, even after all journal pins are
   recomputed. Publish the policy, then record the clean unassisted
   public stack score against the frozen engine. A public miss stays visible.
   This version uses the early-script route. No inspection or self-authorship
   event can precede these four receipts. The [public score reader](public_score.md)
   checks the first three before binding the fourth to the original
   stack attempt. The [driver order](../b1_coverage.md#before-selection)
   checks the corresponding wave boundaries.
2. Review `new-layout`, `new-owner`, `new-failure`, then `new-loop-1`
   through `new-loop-4` in order. For each position require an `inspect`
   receipt and the decision on exactly that candidate. Recompute rejection
   reasons in fixed order from the eligibility attestations, overlaps,
   authorship, independence, contract and family checks. The first eligible
   item must be retained. The sole `author` route requires exhausting the
   independent prefix, including any exclusions. An empty pool has no
   independent positions. No eligible result means an incomplete proposal.
3. Instantiate the sealed script once on the first two providers in order.
   Require a fresh client identity and fingerprints. Bind all eight inputs in
   roster order to exact candidate digests and the matrix first classes.
   Include the source and oracle through the candidate, plus the includes,
   input bundle, model, assumptions, expected observations, room, dependencies,
   options, scripts and roles. Header, separate consumer, two caller receipts
   including a boundary caller, and independent loop-law review have separate
   fields. The law review must exclude a hidden invariant and its specialized
   transition. The combined client repeats its public input seal unchanged.
4. Retain all seven selected identities plus `new-client`. Any appended
   failure must identify a retained item and original receipt, even at import.
   No substitution, repair, successful proof report, rejection control or
   residual inspection belongs in this journal. Separate first-pass records
   must still cover every method, client, link, witness and failure in both
   sets before diagnosis, assistance, maintenance or promotion.

## Scope of exclusions

The registry uses opaque subject keys, family labels and four fingerprints
per subject. Use additional records for multiple subjects under one case.
The panel fixes 21 comparison keys, 130 preservation and 29 development
keys and a generated population of 309 keys and 308 distinct sources.
Only comparison task names are fixed individually by the panel. The other
panel populations are checked by count. The
public registry covers all matrix public, maintenance and tutorial cases
outside the replay selectors, including all six development loops. Keep
predecessor transfer sets even after release, known provider proofs and all
other seen material, including prior attempts and variants. Only `otherSeen`
may be empty. Selection policy must separately exclude reserved material
without opening it. Control and failure evidence never enlarge a true
positive denominator.

Fingerprint domains are source bytes, normalized structure, control flow
and obligations. The normalization policy must erase superficial renaming,
scaling and equivalent spelling while exposing the material layout, boundary,
topology, staged failure and ownership changes appropriate to the category.
Equality in **any** corresponding domain blocks a candidate. All reviewed
positions, including rejections, join the exclusion set for subsequent
positions. The client faces the same overlap check. Loop families must be
fresh and distinct, assigned in pairs to positions 1–2 and 3–4. Providers
must belong to three distinct families and cannot reuse either loop family.
Self-authorship follows the declared team roster. The presealed script is team work and the reader never awards
blind status. An `unseen` attestation concerns prior exposure before a
position was opened or authored.

This filter cannot establish that the registry, identities, fingerprints,
oracle independence, supplied-law audit, eligibility decisions or receipts
are truthful or complete. A separate reviewer must compare the original
materials, check structural variants missed by exact equality and verify the
full provenance, publication, clean public score and both sealed passes.
Even a well-formed journal can describe an ineligible experiment.
