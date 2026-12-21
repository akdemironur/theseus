# Deterministic verification by capability

Use the row ID to inspect the required judgment, admissible inputs,
manual obligations and relevant proofs. The links below open the guide
for each row. This development snapshot includes the [projected caller comparison](../edit-package/comparison.md).
The [phase summary](../status.md) covers the three main theorems and
seven required outcomes. The [offline tutorial](../tutorial/README.md)
uses the native importer and Lean.

## Inspect one claim

From the repository root, use Python 3.11 or later for these read-only queries.

```sh
m=verification/deterministic/matrix
python3 -IB "$m/capabilities.py"
python3 -IB "$m/capabilities.py" --row joint
python3 -IB "$m/capabilities.py" --phase 12
python3 -IB "$m/capabilities.py" --all
python3 -IB -W error "$m/test_capabilities.py"
```

For example, `joint` lists object search, full drain and partial drain.
Read `specification.judgment` for the exact charge relation,
`applications` for the three selections, and `use` and `limits` for what
the caller supplies. Follow `anchors` to the advance and stop laws,
applications, controls and simpler proofs. The source intervals are
zero-based half-open UTF-8 byte ranges. Lines start at one.
`specification.controls` and `specification.replay` describe required
coverage. The [guide](../joint.md) explains the actual public examples.

Each `jobs` entry selects an existing [phase command](../development/phases.md).
For instance, inspect the independent joint comparison with

```sh
python3 -IB verification/deterministic/development/phases.py details 3 agreement
```

The 170 jobs touch 67 rows. An empty list indicates that no job has
been assigned. A reference to the same job in two rows adds no trial.
All queries check the entire index before filtering. Totals describe
the full [matrix](README.md) of 75 rows and 890 planned arm slots.
The fingerprint binds 852 locations across 589 distinct files including
the guides. Every snippet must occur exactly once in its file. This
checks the location of a proof or control. Kernel checking, linking,
witnesses and external measurements require their own evidence.
The reader always returns `credit = false`.

## Public results and boundaries

* `checked-slice` means a bounded public instance has checked evidence.
* `partial` means some of the required implementation or comparison remains open.
* `reserved` means the named trial or decision has no result. The row
  may describe a calibration, reader or selection rule.

For the six development loops, compare the [template arms](../templates.md)
and [source costs](../synthesis-cost/README.md). For edit costs, use the
[declaration control](../choice/observer.md). The [transfer rules](../transfer/selection.md)
distinguish the [public client](../transfer/client.md) and [allowed arithmetic laws](../transfer/laws.md)
from results on independent selections. The [profile checks](../stress/profiles.md)
recover costs from the original six receipts. [Matched inputs](../stress/paired.md)
use the same programs across both strategies. The [placement example](../renew.md)
and [ownership transfer](../replacement.md) use different public clients.

| Phase | ID and guide | Scope | Public observation |
|---|---|---|---|
| 0 | [`preserve`](../README.md) | partial | The launch map distinguishes the published tree, the continuation checker and the development checkout. The shared rule audit reaches all 109 added framework modules. Its focused check rejected five forbidden dependencies. |
| 0 | [`noise`](../panel/README.md) | reserved | The policy reserves independent matched observations in alternating order. |
| 0 | [`impact`](../panel/README.md) | partial | The panel fixes 21 tasks, 27 task and target pairs and both Search links. At eight public links the changed sections save 940 tokens and the seven complete files save 983. These local counts cover three body and two client families. |
| 0 | [`controls`](../panel/README.md) | partial | The inventory identifies the public cases and their original role boundaries. The separate public invocation audit distinguishes registered support from used declarations. |
| 0 | [`overlap`](../pilot/README.md) | checked-slice | The smaller pair demonstrated at least 7.103 seconds of concurrent checking. The full 23-job mix was limited to one worker. |
| 1 | [`diagnose`](../inspect-move.md) | partial | Award keeps the same label at 5:10 and 7:10. The moved expression replays alone with the original telescope. The paired proof rejects exchanged bindings and separates missing registration from missing ownership. Erase isolates one of seven obligations. |
| 1 | [`extract`](../spatial.md) | checked-slice | The indexed rule carries the unused frame through every exit with the original continuation, slot charge and history. Slice and pointee stores preserve the ownership obligations, and a released list payload cannot be reused. |
| 1 | [`match`](../guarded.md) | checked-slice | The three-request borrow and ownership cases need a retry to recover the exact remainder. Manual, scan, ordered and bounded proofs all link the guarded clients with cleanup and exact results 27 for move and 39 for pop. |
| 1 | [`wand`](../guarded.md) | checked-slice | Two restoring implications return the output allocation and then the caller inventory with the new value on a hit or the old value on a miss. Controls reject either missing token, double use and restoration of a freed payload. |
| 1 | [`record-loop`](../pair/shared.md) | checked-slice | A search hit pays three slots with a nonempty suffix. Clear derives deletion and slot balance together, and partial drain preserves both removals and the surviving last node at the paid stop. |
| 1 | [`record-map`](../pair/shared.md) | checked-slice | The mapped proofs move Accumulator.advance from function 1 to 6 in BA and the OwnerCell destructor from 1 to 15 in AB. The destructor proof shares its ordered lookup with the reset edit. |
| 1 | [`record-reuse`](../pair/shared.md) | checked-slice | The count miss rechecks three paths and two searches. The null reset uses six inputs including the shared B destructor lookup to reconstruct the seven-slot transfer with its event word. |
| 1 | [`record-change`](../pair/identity.md) | checked-slice | Both readers reject the changed destructor, as do the specialized controls. Tracing the actual binding arguments rejects mixing separately proved copies in either direction even when their statements agree. The eight direct uses cost 1,783 authored tokens and shared uses 3,090 before prior producers and the common engine. At five identical statements, the versioned destructor record costs 1,649,775 more elaboration and 327,674 more checking heartbeats over the four successful commands. Both arms reject the changed body independently at both consumers. |
| 2 | [`views`](../views.md) | checked-slice | The interpreter derives support, separation and framing for a wrapped borrow, a transferable handle and a decreasing chain. Linked queue clients return 0 and 20, owner clients return 42 and 20, and the reverse client returns 42. |
| 2 | [`adapter`](../view-cost/direct.md) | partial | Accumulator step and refusal give 4 and 10. OwnerCell transfer and recovery yield 12 and 18. With both client orders, generated Queue and Unique views cost 1,408 and 1,267 more authored tokens than the concrete bundles. Passing individual rules into both clients adds 194 and 283 respectively over the bundles. |
| 2 | [`refine`](../views.md) | checked-slice | Queue pop recovers a unique output while cleanup admits no such synthesis. Unique transfer invalidates the old destination asset and a payload loan must close with the updated value. |
| 2 | [`mixed`](../mixed.md) | checked-slice | The interleaved list and owner caller has exact answer 42, a six-slot cleanup and a witness destroying roots 7, 4 and 1 in order. The AB and BA links have identical terminating event words and result 7. |
| 2 | [`matcher-adapter`](../matching/README.md) | checked-slice | Four routes preserve each original method type and yield sixteen checked links. Queue clients establish VerifiedMain at 0 and 20 and Unique clients establish Automatic.Complete at 20 and 47. |
| 2 | [`operators`](../count.md) | checked-slice | Eight search specializations preserve the first index or end position, frame and storage charge. Four count expressions cover six argument orders each, returning 3 for signed and 2 for unsigned inputs at two slots for pointers or fifteen for objects. One stale initializer position invalidates the signed object expansion with every key unchanged. All four instances recover 20 source labels from expressions and read local IDs from the caller declarations. |
| 3 | [`physical`](../physical.md) | checked-slice | Search, clear and partial drain preserve the frame and exact charge. The int4 search uses generated descent with physical edits and spends four per miss plus two on exhaustion or three on a hit, before adding four activation slots. Deletion restores the key and frame after spending twice the deleted length plus two. |
| 3 | [`joint`](../joint.md) | checked-slice | Search, clear and partial drain derive slot balance and indexed ownership from the same steps, including a paid false guard at positive rank. Partial, full and empty calls spend six, eight and two slots, and equal-cost deletions cannot exchange endpoints. The interleaved caller uses the loop at both the ordinary and destructor sites and returns exactly 17. |
| 3 | [`potential`](../potential.md) | checked-slice | The selected pair (3, 2) is least for this family over natural coefficients. Eight projected calls including exceptions 72 and 71 spend 215 slots against 224 allowed, and charging the failed copy only 33 is impossible. |
| 4 | [`composition-law`](../lifetime.md) | checked-slice | Child and parent-body failures have exact terminating walks and VerifiedMain answers 42 and 24. The body failure retires Inner before Outer and preserves exception payload 7, while prefixRun lifts retirement over a live growth prefix. |
| 4 | [`cleanup`](../lifetime.md) | checked-slice | Strict and gate barriers preserve the exact termination reason, and the permitted and declined handlers return 38 and 34. The linked recovery program admits exactly 38 and 193 after retiring the younger scalar before Restore. |
| 4 | [`active`](../growth.md) | checked-slice | On parent failure Inner remains allocated at entry and Outer stays live and pending. Growth separates the decreasing retirement prefix from table release and independently proves rollback at the exceptional cursor. An interior destructor cut fixes the remaining word. Two writes preserve the caller frame and exception ticket up to propagation with values 31 and 7. The handler returns 24. |
| 4 | [`recovery`](../renew.md) | checked-slice | Growth refusal returns 42. Restore admits 38 or 193. UniqueInt returns 20 after retiring c, b and a with all 42 slots empty. Two providers preserve the placement alias and give 48. A separate throwing initializer recovers to 42 with all ten permissions retired. |
| 4 | [`loop-cleanup`](../interaction.md) | checked-slice | All four growth routes establish VerifiedMain at 42 and all four partial-drain routes preserve the open call and its six-, eight- and two-slot cases. Controls reject a lost caller action and an unpaid slot. |
| 5 | [`infer`](../inference-removal.md) | partial | Six loops have four proofs each. Omitting rank, upper bound or numeric progress and spend leaves one, two or two propositions per loop. Explicit repairs close all 30. Search also combines inferred progress and physical edits in one induction. Partial drain combines the same numeric search with prefix release and an unchanged suffix. Six read-only loops derive prefix or interval invariants, layouts, slots, ranks and branch updates from the selected definition and result. Seven invalid inputs fail their proof obligations. The two original applications save 1,279 tokens and the shared additions cost 6,659. Eight generated C++ callers cover all six parameter orders with a separate open client, provider and source link. Six mutable calls derive layout, slots and branch states with explicit invariants and measures. The 54 lines of commands include no proof bodies. Eleven mutations fail. The additional opt-in command discovers invariants and measures for 34 public array applications, including mutable loops. It requires no application proof input. Nine invalid declarations fail. It requires a live range even for empty input. |
| 5 | [`candidate`](../propagation.md) | checked-slice | All 30 site and method pairs have checked proposals. The retained predicates agree with numeric deletion at every point, and the universal proofs cover initialization, preservation and decrease. The separate contract-only route refines affine rows and conditional facts over branch images, adds gcd residues and tries natural and paired affine ranks. The three frozen engines proved 3/7, 2/8 and 3/6 previously unseen valid development cases. These groups are now public. |
| 5 | [`recurrence`](../recurrence.md) | checked-slice | The full series invocation returns the quadratic sum using three slots for inputs through 50000. The checksum invocation reverses the original nodes and returns the triangular sum with length plus three slots for lengths through 65535. |
| 5 | [`lemma`](../chain-compare.md) | checked-slice | Library conversion, manual induction and proposal 3 each supply the same endpoint law to the reversal operation, linked caller at 42 and checksum split. The erase helper rediscovers available algebra and links at 17. |
| 6 | [`stress-calls`](../stress/paired.md) | partial | The eager and planned two-push callers prove normal 23 under the Queue contract. Both links exclude 24. Planning saves seven distinct expressions and adds 12 invocation tokens. |
| 6 | [`stress-live`](../stress/paired.md) | partial | Both two-local callers prove that the failed pop preserves the oldest value 23 through cleanup. Both links exclude 24. Planning saves seven distinct expressions and adds 14 invocation tokens. |
| 6 | [`stress-branches`](../stress/paired.md) | partial | At depths one and two both methods prove the signed update for every valid input. The linked mains return one. Both proof routes have 505 and 702 distinct expressions respectively. At depths 4, 8 and 16 both strategies have 1,078, 1,878 and 3,670 distinct expressions. The eager proof invocation stays at six tokens. |
| 6 | [`stress-prefix`](../stress/paired.md) | partial | Both methods give catch result 24 with exact rollback for one and two members. The second retires block 4 before 3. Planned proofs add 26 and 51 distinct expressions respectively. |
| 6 | [`plan`](../reconstruction.md) | checked-slice | Seven reconstructed judgments match the eager proofs for two stores, range lending and restoration, scan, live or destroying drain and clear. Rejected scripts leave the original goal available for manual proof. |
| 6 | [`structural`](../separation.md) | checked-slice | Checked deletions yield an exact Take split with distinct occurrences even for equal assertions. The checked and direct routes cover two indexed stores and adjacent range splitting and restoration. |
| 6 | [`normalize`](../normalize.md) | checked-slice | Direct, shared and staged proofs cover the same adjacent borrow and object search judgments. Staging reduced expression visits in the search step from 13133 to 7681. The structural traversal accepts exactly 2,048 levels and 250,000 visits and rejects the first excess. |
| 6 | [`join`](../join.md) | checked-slice | Join.bind threads each packet through the shared tail with its resource, exact cost and history. The owner gate proves normal 27 under both operand orders, and reserve followed by size preserves or invalidates a saved borrow according to publication. |
| 6 | [`combine`](../mix-iterator.md) | partial | Nine routes per caller preserve the same judgment. The linked iterator proofs retain both pointer outcomes across reserve and size, and the open owner proofs retain all three reads, both short-circuit paths and complete cleanup at result 27. |
| 6 | [`specialize`](../../../tests/framework/residual/README.md) | checked-slice | The two erase and eight Queue rows preserve complete successor lists for arbitrary dynamic inputs and indexed continuation rules at valid sites. Both guard outcomes are covered given the guard evaluation. |
| 6 | [`shadow`](../occurrences/README.md) | checked-slice | The isolated, immutable-base and shared-graph arms each replayed eleven local occurrences under matching imports. Independent graph checks preserve role-specific origins and distinguish repeated theorem payloads. |
| 7 | [`pure`](../dispatch.md) | checked-slice | The dispatcher closed 31 leaves in ten enclosing declarations, including complete next-code and offset calls. Queue, reversal and checksum evidence covers local source operations. The same six mutable calls check quantified regions, aliases, exchanges, untouched cells and stable filtering. A caller recovers a sorted prefix with an arbitrary suffix. Contract-only proofs use scalar, pointwise and shifted projections for slice counts, observed folds, captured inputs and comparisons between current cells. |
| 7 | [`saturate`](../pure.md) | checked-slice | Directed and replayed proofs cover the same queue pop and list reversal step. The two finite graphs extract eight and seven proof nodes respectively. |
| 7 | [`certificate`](../pure.md) | checked-slice | The queue proof derives signed sum and single-wrap bounds, and the next-code proof covers the 32-bit increment from the signed maximum to the signed minimum. Seven searches return exact traces and three return unknown. Two replayed linear certificates pay for the next list reversal step through the linked caller. Both signed bounds of the first update reached six imported reference programs and their public links, including two fixed edges. |
| 8 | [`algorithm`](../algorithm.md) | checked-slice | SeekSchema.contract gives first-match search for the signed and unsigned ranges and links three callers. The hit-count induction returns the number of matches, advances the cursor to the sentinel and covers all six argument orders at four selected expressions. The resolver agrees with signature lookup, including at generated call sites in shifted headers. The same read-only call rules verify ordinary lower_bound and count_equal with direct integer results, including null empty views. Both preserve the entire caller prefix. An independent four-argument example puts the pointer second. |
| 8 | [`substitution`](../pair/countdown-comparison.md) | checked-slice | Direct, manual and generated countdown proofs all meet the original Spec with four constructor slots and one slot per method. Two unchanged clients return 4 and 10. Matching chooses 10 minus n from 22 candidates. A two-field alternative needs a fifth constructor slot. |
| 8 | [`composition`](../pair/combined.md) | checked-slice | The same consumer returns 7 under both header orders with destructor entries 11 then 6 and 19 positions after cleanup. Separate witnesses establish existence and the universal proofs constrain all terminating walks. The entry-derived caller also works in reverse order. Both installations admit exactly the same terminating words and outcomes. |
| 8 | [`map`](../pair/assembly.md) | checked-slice | Both include orders cover 37 local IDs, 19 functions and four records. The assembly proof checks injectivity and scope, both deleted declarations remain absent and both links retain all 15 compared judgments. |
| 8 | [`transport`](../pair/routes.md) | checked-slice | Advance moves from function 1 to 6 and destruction from 1 to 15 with all choices, progress, costs, frame and history preserved. The live accumulator observer resumes after destruction and all four routes agree on the outcome and entry order. |
| 9 | [`binding`](../../../tests/framework/lowering/README.md) | checked-slice | The native selection reader and typed projection agree on the loop binder and loads in both functions. Swapped owners, a missing conversion and a stale included field are rejected. Changing the owner of the increment operand while keeping its emission fixed fails both binding checks. |
| 9 | [`lowering`](../../../tests/framework/lowering/README.md) | checked-slice | Both proof routes match each source step to one imported step under either operand order, preserving the pending control, memory, observations and faults. Safety and partial postconditions transfer from the imported machine to the typed one. Reached stores show one increment before retest after continue and unchanged index and result across return. |
| 10 | [`counters`](../protocol.md) | checked-slice | Four of 252 signed rows survive. Trace induction proves the balances for waiting calls, owed replies, remaining work and completed sequence counts. |
| 10 | [`prefix`](../protocol-comparison.md) | checked-slice | The scalar and FIFO proofs recover each reply by worker and sequence through pending work. The FIFO failed pop keeps output 123 and costs one slot at commitment. |
| 10 | [`protected`](../protocol-comparison.md) | checked-slice | Both routes retain external assertions and race freedom for the selected scalar and FIFO clients. Completed paths have two commitments costing zero and four costing six respectively. At reached releases a missing scalar, output or whole FIFO ticket cannot be reconstructed. |
| 11 | [`invalidation`](../warm/ranked.md) | partial | The observer still links across five versions. Count and Reset reject a stale local application when a resource sibling fixes a different binder. Both parents check the final assignment and rebuild the changed branch. |
| 11 | [`edit`](../warm/README.md) | partial | The declaration comparison reopens each independent getter at a newly checked binding. The consumer rejects a stale target or a wrong key. On prepared Lake imports two commands save 697,830 and 2,057,845 elaboration heartbeats in Count and Reset respectively. One post-import observation covers 16 Count commands and 17 Reset commands per arm. The direct-to-subproof reductions are 409,351 and 2,020,211 elaboration heartbeats. The Linux recorder retained both streams on timeout and process failure. Readers reject an overrun of one nanosecond. |
| 11 | [`reuse`](../warm/ranked.md) | checked-slice | The changed parents consume the retained miss or null proof and its old ranking equality. With getter reuse fixed, Count and Reset saved 362,705 and 1,965,051 parent elaboration heartbeats including validation. Explicit choice visits fell from six and two to zero. With site and setup charges, the reductions against declaration reuse were 362,704 and 1,970,774 once. All 26 local declarations matched across the four meter comparisons. |
| 11 | [`editor`](../editor/README.md) | checked-slice | One Lean server observed both versions of four documents with diagnostic barriers, hover and goal checks. The reader rejects stale versions, worker reconnections and claims of fresh verification. |
| 11 | [`prune`](../../../tests/framework/pruning/README.md) | checked-slice | Four entries could be removed together, cutting 38 lexical tokens across the selected packages. Four others were required by the original proof scripts. |
| 11 | [`public`](../applications/README.md) | partial | The panel covers eleven distinct application categories. For example, the tree caller returns three while a shared child violates the shape predicate and the altered caller reaches four. |
| 11 | [`diagnostic-test`](../applications/paired.md) | checked-slice | Across all eleven tasks, each omission produced one unresolved goal at the expected site with no extraneous goals. All repairs closed and a supplemental moved expression preserved its new location. |
| 11 | [`invoke`](../../../tests/framework/invoke/README.md) | partial | The first four jobs export selected bodies and linked callers. The fifth checks an open client under two libraries and installs it with result seven, 19 slots and receiver destruction before source destruction. A separate opt-in installation derives the history and checks provider conversion without the handwritten constructor alias. |
| 11 | [`specification`](../../../tests/framework/specification/README.md) | checked-slice | The checks distinguish contradictory input conditions, excluded legal inputs, unreachable branches and weak permissions. Debit on five returns one, although its weak contract permits two, and a UniqueInt execution refutes the retained ownership claim. The linked UniqueInt program A also returns 42 and releases its owned storage for every covered history. |
| 11 | [`tutorial-preparation`](../edit-package/workflow.md) | partial | The operand edit reselects A, rechecks five B modules and relinks the original caller at seven. An incompatible increment reaches eight and refutes the unchanged result. |
| 12 | [`automatic`](../../../tests/framework/finite/README.md) | checked-slice | The public stack covers 36 transitions, seven model states, release, arbitrary legal words and a separate caller returning 20120111. Charging the engine raises 394 authored tokens to 5,795. Adding the outcome classification rule and replacing its application gives 5,933. Projecting main and isolating all six bodies from the caller raises the total to 6,466. The shared PublicEntry rule also binds both the finite caller and scalar Award to their own projected blocks. Both installations and outcome proofs passed. This separate control is outside the earlier price. The live proof arguments of all 36 rows and nine public calls agree with the list model and native call sites. |
| 12 | [`providers`](../transfer/selection.md) | reserved | The proposal reader rejects overlaps and substitutions on synthetic data. A public lock binds all 23 roles to Git file descriptors and the B1 plan. A renamed copy cannot distinguish two configurations. |
| 12 | [`combined-transfer`](../transfer/client.md) | partial | The public nested series example links a single provider twice. It proves the empty event trace and result 40 with six new retired slots. |
| 12 | [`loop-transfer`](../transfer/selection.md) | reserved | The proposal reader checks family assignment and requires separate attestations for the supplied laws. On two public updates the Lean law review rejects hidden formulas and instantiated steps. |
| 12 | [`assist`](../transfer/selection.md) | reserved | The metadata format retains recorded failures at the original identity. |
| 12 | [`maintenance`](../maintenance/history.md) | reserved | The public controls exercise renamed parameters, moved sites, lookup changes and removed deletion. |
| 12 | [`decision`](../panel/README.md) | reserved | The matrix separates prescribed comparisons from optional performance decisions. |
| 13 | [`packages`](../packages/README.md) | partial | A, B and Both checked 6, 6 and 24 claims. The separate occurrence reader checked 35 repeated theorem payloads. |
| 13 | [`workflow`](../edit-package/comparison.md) | partial | The same caller proves 7 and 19 slots under both installations. The field read moves from left to right. Both links use the transported B proof. Adding two gives 8. The independent reader rejects 53 mutations and identifies the retrospective order. The independent incompatible installation gives 8 in both orders. Its reader rejects 39 mutations. The ordered driver binds 34 commands and 440 nested jobs in synthetic protocol tests. The live comparison remains open. |
| 13 | [`acceptance`](README.md) | reserved | The plan reserves 75 rows and 890 ordered arm slots. A slot can represent an entire group of proofs. The post-build gate reconstructed five source groups and 279 procedural sites from the public tree. Its command and evidence controls used synthetic files. |
