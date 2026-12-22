# B1 reservation and order checks

[The plan reader](b1_coverage.py) connects the [matrix](matrix/README.md),
[direct panel](panel/README.md), released stage names and [source
roster](b1_snapshot.md) to a proposed command schedule. It emits only
`planning-only` records. The [resolver](b1_resolver.md) reconstructs commands and lists unresolved keys. The [outer ledger](b1_barrier.md) checks actual event order and charges against that proposal. These checks are read-only.

## Public inputs

From the project root with Python 3.11 or newer, inspect the reservations.

~~~sh
v=verification/deterministic
python3 -IB "$v/b1_coverage.py" inventory
python3 -IB "$v/b1_coverage.py" inventory --decision joint
python3 -IB -W error "$v/test_b1_coverage.py" -v
~~~

Inventory reads the pinned launch, matrix and panel. It independently
expands trial, arm, history, edit, control, condition and replay fields.
The eleven test methods use the real public policy. All 890 base slots
match the matrix expansion in order, as do two expanded decision sets.
The tests invent the 66-stage release, source roster, review and driver
for the full join. One additional reviewed gate gives **1,068 keys in
1,014 job records** in that fixture. Its 13 confirmation keys keep
reproduction separate from transfer scoring. Mutations include same-wave
dependencies, premature assistance, early seed opening, a registry check
before the build, repeated commands, changed pins and an omitted confirmation.

The additional binding test puts [three public proof jobs](b1_public.md)
and their header readback in the same synthetic schedule as the
[stack attempt and score](b1_score.md). It uses the real command
descriptors and graph. Changing a command and renewing the plan and
review hashes still fails independently reconstructed route checks.

## Prepare and reconcile

Use absolute direct paths. `release` is the original release plan stdout
including its newline. `snapshot` is the separately authenticated
`git-objects` document. The input SHA-256 values below name raw files.
Obtain the pins from an independent trusted manifest before reading the
candidate. A digest computed from a submission alone cannot authenticate it.

~~~sh
python3 -IB "$v/b1_coverage.py" reservations "$release" "$snapshot" "$scope" \
    --pin "$scope_pin" > "$required"
python3 -IB "$v/b1_coverage.py" check "$release" "$snapshot" "$plan" "$review" \
    --pin "$review_pin" > "$routes"
~~~

1. The scope object has `schema` equal to `theseus.b1-scope/1`, `launch`
   and `snapshot` digests, sorted unique `decisions` for additional paired
   trials and `gates`. Each extra gate has an `id` and a `policy` digest.
   Preserve decisions and additional policies in the external approval.
   The reader checks release policies, commit and tree identities, source
   digest, and reader and policy file bindings. The full source and disk
   checks belong to the source gate.
2. The resulting job records give exact `keys`, `revision`, `policy`,
   `lane` and `condition`. The driver supplies `argv`, `env` and a unique
   simple `output` identifier on each. The `policy` digest covers the
   ordered child obligations. The returned `series` fixes merge order
   within each family. Job enumeration itself has no timing meaning.
3. The proposed plan has `schema` equal to `theseus.b1-plan/1`, `commit`,
   `tree`, `driver` naming a tracked Python source, an empty `pending`
   list and ordered `stages`. A stage has a unique `name` and nonempty
   `jobs`. All jobs in a stage share one wave. Only independently approved
   leaves can share a wave. Each writer and each revision, argument vector
   and environment triple must be unique.
4. The review uses the same scope fields, changes `schema` to
   `theseus.coverage-review/1` and adds `plan` (digest), `eligible`
   (sorted leaf keys), `ceiling` (1, 2, 4 or 6), `requires` and `additional`.
   A requirement is a two-key array between distinct waves. Additional
   entries have `after` naming a stage and `job` for a single uncovered
   slot. Each runs in a separate wave. They cannot replace controller
   groups, sealed trials, acceptance checks or mandatory driver gates.
   The independent reviewer pins this complete choice including the exact
   command strings and any supplemental jobs.

[Ordering checks](b1_order.py) give each of the following one command
owner. Results stay in manifest order.

* Each of the 20 [panel observations](b1_panel.md) owns two pass keys.
  The meter interleaves the two passes for each target within one job.
* Each of the four [inspected proofs](b1_diagnose.md) has one job for
  the report, replay and continuation in the same Lean session.
* The [overlap pilot](b1_overlap.md) and the conditional import comparison
  each have a separate job.
* The [five invocation pairs](b1_invoke.md) share one invocation job.
* The six substitution keys and six composition keys use [two jobs](b1_substitution.md).
  The comparison arms share inputs within a row. Any promoted trials
  remain separate.
* The two integrated edit arms share a single ordered job.

The invocation
reader also records physical order. Eligibility and stopped children require
separate results. The checker orders cumulative deadlines, selection and
seals, first passes and assistance, crossover and decision, package
installation and relink. It requires the current build before registry
inspection and the checked registry before the first package installation. All fixed mode checks precede fresh seed opening. The last
wave contains only the independent reader. The historical map and final
routes remain distinct.

## Before selection

The schedule follows the [public selection protocol](transfer/selection.md).
After freezing the engine, seal the contracts and the generic client
script, then publish the policy. Only then can the unassisted stack
attempt start. Record its [first outcome](transfer/public_score.md)
before opening selection. The [score adapter](b1_score.md) checks the
handoff. Each step uses a different wave. A retry
cannot move the first result. This fixes a conflict in the earlier
planning check, which placed the stack before the client seal.

The [workflow adapter](b1_workflow.md) additionally binds the two workflow
keys to one local command and checks its observation against those routes.

The coverage check authenticates only the pinned planning inputs. It cannot show
that a command performs its advertised task, that the owner actually
waits for dependencies, or that a trial ran. The delivery driver and
receipt reader still need the real source and tool bindings, approvals,
clocks, worker isolation, branch decisions, child logs, replay evidence,
outputs, success conditions and failure explanations.
