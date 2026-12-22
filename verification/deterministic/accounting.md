# What the public proofs establish

See the [soundness delivery](soundness.md) for current proof checks and scope.
The table below records the earlier development evidence through `438b272`
and preserves the original experimental criteria. Start
with the [offline tutorial](tutorial/README.md). The caller relies on a
slice contract, retains the two outer cells and returns 42 after either
implementation. The [phase index](status.md) links to individual proofs
and comparisons. The [capability map](matrix/capabilities.md) covers 75
rows with 890 planned slots. Of those rows, 49 have a checked example,
19 are partial and seven are reserved. These are coverage categories.

## Reading the evidence

Run the following from the repository root. Set `n` and `job` to the two
entries in a row's first column. This selects a representative command.
The evidence links give the corresponding comparison procedures and
their prerequisites. [Phase commands](development/phases.md) distinguish
a source job with a `driverRoot` from a command with ordered `argv` inputs.

```sh
v=verification/deterministic
n=3
job=joint
python3 -IB "$v/development/phases.py" plan "$n" |
  python3 -IB -c 'import json,sys
print(json.dumps(json.load(sys.stdin)["phases"][0]["jobs"][sys.argv[1]],indent=2))' "$job"
python3 -IB "$v/matrix/capabilities.py" --phase "$n"
```

All 14 plan queries returned 0. Their 227 jobs address 67 rows. The
queries read metadata. In the table, **0** describes the named successful
development checks on prepared dependencies. A named module is an
acknowledgement by the Lean kernel checker. Counts can include repeated
modules and overlapping work. The table keeps separate runs separate.
A rejected example is an expected negative test. The counts give no
independent release or timing verdict.

| Phase and job | Commits, independent use and preserved statement | Comparison, exit and replay evidence | First limitation |
|---|---|---|---|
| 0 · `matrix` | `fc31dcc`, `dd9b732`. [Six controls](b1_controls.md) retain reference access, search clients, conversions and two guarded clients. | 0 on 24 generated modules with 65 assumption reports. [Two workers](pilot/README.md) overlap for at least 7.103 s. The [16-task panel](panel/impact.md) saves 940 tokens by declaration and 983 by whole module in each source category. | The 23-job mix allowed one worker. Full-family median savings are zero. Paired observations are missing. |
| 1 · `spatial` | `7a20435`, `8f3e071`. [Award, Erase, Move and Pop](b1_diagnose.md) continue from the same goal after failure. [Separate copies](pair/identity.md) break destructor sharing. | 0 across [12 projections](b1_projection.md#spatial-matching), 60 named module occurrences and 240 reports. Both matchers used 17/9/10/5 attempts. The inspector rejects 32 altered transcripts. | No search advantage here. A loop still needs site effects. |
| 2 · `views` | `470e7ce`, `ad67756`. [Queue, Unique and IntList](b1_views.md) retain their specifications through `VerifiedMain`. | 0 across 51 named modules. The [15 adapter pairs](b1_adapter.md) passed 72 separately. Bundles win on four pairs. Generated views [add 1,408 and 1,267 authored tokens](view-cost/README.md) on Queue and Unique. | OwnerCell needs a layout and operation proofs. |
| 3 · `joint` | `c15eed2`, `5caa0c2`, `e8912d9`. [Joint inference](joint.md) derives the frame and final test payment. After two deletions of three the false guard costs one slot and the caller keeps the suffix. | 0 on [nine traversal and eight phase 6 projections](b1_loopcuts.md) together, 134 named modules. Manual, constructor and inferred proofs recover the same invocation. Scan input drops from 1,447 to 100 tokens with the constructor. | Manual wins at full cost. The [joint proof union](traversals/routes.md) costs 11,703 mechanical tokens against 11,647 separately. |
| 4 · `growth` | `46fc90a`, `b607b80`. [Child and parent failures](b1_composition_law.md) release one and two members respectively. Their catches return 42 and 24. Growth recovers at both failure sites. | 0 on [58 named modules](b1_lifetime.md), 280 reports. Growth cleanup shrinks from 265 to 41 tokens while its traversal grows from 32 to 1,477. Lost action and wrong fee fail. | The active destructor must preserve the older member. The copied prefix needs a rollback proof. |
| 5 · `invariant` | `0b59c5e`, `fe52a39`, `ea1f82d`. [Six numeric sites](b1_infer.md) include `series` and `reverse_checksum`. [Two return witnesses](../../tests/framework/discovery/witness/README.md) retain an exact equation and range together. | 0 on 66 proof pairs with both modules replayed. Removing rank leaves one goal per site, removing invariant or fields leaves two. All 30 residuals match. The witness check passed 31 named modules and rejected three contracts. | The list equation and nonlinear sum in the checksum remain manual. |
| 6 · `join` | `feb36c5`, `491c30a`. [Reconstruction](reconstruction.md) leaves one explicit store among 26 positions. Reordering and stale targets fail. | The two original 16-member proofs timed out at 240 s. [Grouping and memory cuts](stress/prefix/grouped.md#sixteen-members) give 0 on the same result 24, 32 events and nine named modules. | Grouping alone exhausts recursion depth. The [guarded planner](guarded-price.md) increases the selected cost from 2,667 to 6,231 tokens. |
| 7 · `pure` | `01ec44b`, `a196f30`. [Queue and next_code](b1_certificate.md) retain linked arithmetic, the reference write and conversion at the signed limit. | 0 on 14 named modules and 94 reports. Literal traces cost more at both sites. Negative weights, cycles and hidden dependencies fail. | Cast safety stays explicit. Unsupported goals remain open. |
| 8 · `transport` | `f01f006`, `0542e46`. [Proof transport](b1_transport.md) moves A.advance 1→6 and B.destroy 1→15. Both [client orders](pair/combined.md) return 7, spend 19 slots and destroy receiver 11 before source 6. [Hit count](count.md) gives 3, 2, 3, 2. | 0 on 32 modules across eight comparisons. Transport uses 57 application tokens each. Prefix rebuilding minimizes paired additions. Wrong lookup, missing choices and lost external ownership fail. | Direct nullary methods on one field. The four-call count proof starts at invocation. |
| 9 · `lowering` | `4d233cc`. [Two for loops](b1_for.md) preserve continue, increment and early return. [Every initialized argument](../../tests/framework/lowering/symbolic.md) in fixed caller stores has an exact outcome and length. | 0 on 28 named modules in eight projections. Four parser mutations fail. Equal sums of 14 take 310 or 318 steps. | The Clang JSON projection is trusted. No pending class destructor. |
| 10 · `protocol` | `420a7c9`, `449a1e3`. [Execution witnesses](protocol-realize.md) cover 20 scalar and 924 FIFO histories. `Queue.result_iff` ties each exact log and integer to execution. | 0 on eight named modules. Five mutations fail. [Prefix inference](b1_traces.md) cuts FIFO application tokens from 2,709 to 923. | Resumption needs a free mutex and empty instruction continuation. Fairness is outside the theorem. |
| 11 · `reuse` | `fd1c421`, `8e250f6`, `15ce837`. [Revalidation](choice/retained.md) keeps Count's miss and Reset's null proof while rebuilding the changed siblings. `106b89f` checks [two isolated consumers](../../tests/framework/invoke/isolated/README.md). | 0 on [19 named modules](warm/bound.md). With scope checks, savings over declaration reuse were 324,426 and 689,454 elaboration heartbeats once. The [specification audit](spec-audit/README.md) separates 12 checked claims and five notices from 36 replay acknowledgements. | The resolver tracks a bounded set of reads. The two observed savings cannot establish the required paired medians. |
| 12 · `finite-open` | `a5785ed`, `e874690`. [Six stack operations](../../tests/framework/finite-hidden/README.md), 36 rows, legal finite words and two nine-call proofs of 20,120,111. | 0 on 36 distinct named modules. Hiding the inventory and encoding [raises authored cost](finite-cost/hidden.md) from 6,466 to 8,310 tokens. A wrong successful push fails. | The first client exhausted its budget. The repaired example has no unassisted first-pass score. |
| 13 · `package-Both` | `22db0a6`, `c292669`, `40967fc`. [Commuting A's increment](edit-package/workflow.md) retains five B objects and relinks the unchanged AB caller with transported destruction. | 0 on 24 claims and 84 named modules. [53 mutations](edit-package/comparison.md) are rejected. The retrospective original fails the ordering test. `438b272` adds separate [outcome decisions](b1_complete.md#outcome-decisions) with 39 synthetic tests. | The two installation paths need independently observed body coverage. The ordered live edit comparison remains open. |

## Minimums and experimental decisions

| Required observation | What the development record supports | What is still unconfirmed |
|---|---|---|
| Joint loop law, provider transport, semantic invalidation | All [three kernel results](status.md#three-kernel-theorems-and-their-applications) have applications and controls. The [shared dependency comparison](pair/shared.md) includes a fact read by both clients. | Independent coverage of all three rows and the shared trial at the cumulative checkpoints. |
| 1 and 2 · parallel execution and independent composition | Actual overlap in the small replay pair. A and B have standalone clients and both combined links. The [replacement provider](pair/equal.md) retains the startup charge. | Observed final worker intervals, independent builds, all comparison and rejection receipts. |
| 3 · reduced proof work | Both changed parents use an original subproof. A declaration-only control repeats a search. | Strictly positive medians for both counters against each control, including validation and both passes. |
| 4 and 5 · five invocations and offline specification checks | [Award, Erase, Queue, Unique, Combined](b1_invoke.md) give 42, 17, 0, 20, 7. Award uses a specification, the middle three use domain laws, Combined uses public contracts. A [weak debit contract](spec-audit/README.md) permits two at five where execution gives one. | Independent input classification and all eight specification arms in the same delivery. |
| 6 · unassisted public library | A finite stack has a universal sequence theorem and independent caller. | A successful frozen first attempt, linked caller and confirmation. |
| 7 and integrated · source installation, edit and relink | [Source packages](packages/README.md) establish the selected claims. The incompatible edit gives 8. | Separate body coverage and an ordered end-to-end comparison with omission and revalidation costs from one run. |
| Cost and transfer thresholds | [Known source costs](panel/impact.md), [application inputs](applications/README.md), [measurement protocol](b1_panel.md) and [selection procedure](transfer/selection.md) are available. | Matched observations and qualification of three external library targets, a combined client and four loop targets. All eight remain unscored here. |

**No default changes.** The comparative hypotheses concern less work
at equal statements. Retain the simpler methods where those hypotheses
are unsupported. In particular, lowering application tokens alone does
not establish an engineering saving. The [decision rule](b1_decision.md)
also tests the matched source union, comparable timing, eligibility of
external work and stale hits. The 21 known tasks with 27 target pairs
include the 16-task economic panel. The [16 generator groups](b1_modes.md)
have 43 development inputs and 246 modules. These inputs supply no
independent fixed or fresh campaign verdict. The [per-group plan](matrix/plan.json)
and [campaign gates](b1_modeclose.md) preserve their separate denominators.

## Array inputs and work charged

[Ordinary signatures](../../tests/framework/scalar/search.cpp) pass a
pointer, length and key. [General scalar discovery](../../tests/framework/discovery/strong/README.md)
at `1db1f28` uses three lines per command. Lower requires sorted input
and returns the first qualifying index or the length. Count has no
ordering requirement. The proofs preserve the caller, check signed
arithmetic and accesses and cover null at length zero. The two commands
cost 52 and 32 tokens and emit 1,099 and 671 tokens. The earlier
[read-only rule](../../tests/framework/scalar-auto/README.md) chooses
between schemas and has separate results.

| Interface and public inputs | User lines / tokens | Emitted lines / tokens | User invariants and measures |
|---|---:|---:|---|
| [Explicit mutable](../../tests/framework/mutable/README.md) · 6 | 54 / 844 | 306 / 3,757 | Supplied, including four lines of invariant in the nine-line Dutch flag command |
| [General discovery](../../tests/framework/discovery/README.md) · 34 | 145 / 1,981 | 1,974 / 25,299 | None |
| [Scalar preservation](../../tests/framework/discovery/strong/README.md) · 9 | 27 / 350 | 551 / 6,755 | None |
| [Mutable propagation](../../tests/framework/discovery/regions/README.md) · 7 | 33 / 483 | 449 / 6,178 | None |

No application in the table supplies a proof body, hint, slot plan or
helper lemma. The rows overlap. At the respective measurements the
[common discovery and support code](scalar-cost/total.md) cost 59,596
tokens, the scalar extension 4,464 and the cell extension 5,783. The
explicit mutable modules cost 10,777 and are also in the discovery
closure. See the individual meters for later revisions and omitted
inputs. Dutch flag needs four lines with discovery, reverse four,
partition five and remove_if six. A backward partition uses the same
pinned engine. The [empty-view proofs](../../tests/framework/discovery/empty.md)
cover all 34 public commands in their original cohort.

The three successive discovery versions first proved 3/7, 2/8 and 3/6
valid transfer examples. They rejected 3/3, 2/3 and 3/3 invalid cases
for the intended reason. No invalid case obtained a proof. Later public
development closed 34/34 and rejected 9/9. The [traces and limits](../../tests/framework/discovery/README.md)
separate the versions. The first search has one pre-test loop, at most
256 paths and 128 arithmetic alternatives overall, up to four proposals
and a six-million-heartbeat script budget. Lexicographic pairs allow
one counter to reload. Failing to find a measure is inconclusive.

## Four small examples that expose the limits

* **Invariant.** In [TemplateChecksum](../../tests/framework/synthesis/TemplateChecksum.lean)
  inspect `Valid` and `propagated`. With `d = a.done.length` the proof needs
  `a.todo.reverse ++ a.done = all.reverse` and `2 * a.value.y = d * (d+1)`.
  The physical invariant adds `At` and an existential paid block count.
  The caller limits the length to 65,535. [Source and caller](b1_links.md#reproduce-the-source-selection)
  distinguish these obligations from the inferred linear facts.
* **Lifetime.** [ActiveFrame](../../tests/framework/lifetime/ActiveFrame.md)
  keeps the exception ticket for block 8 across two writes to cell 1
  from 5 to 8 to 31. Scalar disjointness cannot justify retirement of
  the two members. The destructor still needs the lifetime proof.
* **Correspondence.** In [the operand-order example](../../tests/framework/lowering/orders.md)
  either order reaches the same modeled indeterminate-read fault at
  step 38 or 41. This is a semantic countermodel. The parser and
  simulation cover the [admitted projection](b1_for.md) only.
* **Checking time.** [Prefix 16](stress/prefix/grouped.md#commands) is
  the first failing size in the measured doubling series. The split
  proof takes 191.505 s, followed by 68.528 s for named replay. Neither
  the recursion-depth failure nor the timeouts prove a program outcome.

## Launch assumptions and next evidence

The [launch record](baseline-policy.json) distinguishes checkout `2340ec3`,
verification `acb6d8c` and continuation `e3d229e`. Historical source
comparisons against `509b0b6` have a different boundary. The published
machine identity differed from the launch observation. The historical
check returned 1 and supplied no inherited stage credit. The
[checksum caller](b1_links.md#three-more-executable-callers) verifies
an access variant with a public head in a local header copy. It does
not establish access through the original private interface.

The earliest unresolved comparisons are the authenticated
[noise and impact pairs](b1_panel.md). The first open
[cumulative checkpoint](b1_checkpoint.md) is phase 2 with 13 rows,
89 public slots, one preservation reference and 36 companion roots.
Further checkpoints are due at 4, 7 and 11. The [delivery reader](b1_complete.md#outcome-decisions)
keeps missing evidence visible and cannot issue independent approval.
