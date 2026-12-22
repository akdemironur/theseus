# Eleven public development applications

The [reviewed rows](applications.json) follow the exact `public` and
`diagnostic-test` order in the [Phase 11 plan](../matrix/plan.json).
Every category has a C++ source and proof material in this checkout.
**No row receives acceptance or transfer credit.** The original locator
table keeps nulls for costs and paired diagnoses. Two separate reports
now cover all eleven tasks.

* The [source accounting](costs/spans.md) assigns all 182 anchors and
  reconciles 50,946 tokens across the 86 evidence files. Its wider
  assignment includes 1,303 intervals in 147 files.
  The [whole-file inventory](costs/README.md) also follows imports.
  The [resolved graph](costs/closure.md) separates two erase bindings
  and accounts for 45 generated Lean files and 49 C++ inputs.
  [Matching reviewed intervals](costs/categories.md) adds 30,252 tokens
  with primary labels and keeps 301 disputed lines separate. The
  [source masks](costs/categories.md#which-lines-did-the-earlier-studies-select)
  identify 5,831 of those additional tokens outside the original arms.
  [The support ledger](costs/support.md) classifies another 87 whole files,
  keeping both overlapping task scopes and the deduplicated total.
  Growth and failed-body now reach the generic prefix and completion
  lemmas through [SegmentCut](../../../Theseus/Logic/SegmentCut.lean)
  without pulling in the Guard example. Their direct costs are unchanged.
* The [diagnostic comparison](paired.md) hides the mutation from the
  classifier. A missing premise and a missing rule each leave one
  obligation per task. Restoring the omitted input closes it.
  A moved award expression supplies an additional location check.

## Reproduce the source inventory

The counts include proof files, tests and guides. The readers check the
contents of each file before counting it. Use the measured revision in a
separate checkout so later edits to those files do not change the inputs.
Start at the root of a full clone with the dependencies in `.lake/packages`.

```sh
kit=$PWD
run=$(mktemp -d)
git clone --quiet --no-local --single-branch --branch master "$kit" "$run/source"
cd "$run/source"
git checkout --quiet --detach e87469067dfeae25efaf129703c763bebbfc9bfc
mkdir .lake
cp -a "$kit/.lake/packages" .lake/
lake build theseus
reader=verification/deterministic/applications/costs/support.py
cp "$kit/$reader" "$reader"
```

The importer generates the C++ translations. The copy of
[`support.py`](costs/support.py) locates the original Lean sources in the
current Git history for [the optional history check](costs/support.md#check-the-review).
Run the commands below and the [inventory](costs/README.md#reproduce-offline)
and [dependency](costs/closure.md#reproduce-the-source-counts) checks from
`$run/source`.

## Inspect a task

From the repository root, run the following offline commands.

```sh
d=verification/deterministic/applications
python3 -I -B -W error "$d/check.py"
python3 -I -B -W error "$d/check.py" --case fifo
python3 -I -B -W error "$d/test.py" -v
```

The selected row includes the source site, clients, header set, model,
ownership, invariant, arithmetic or structural facts, invocation and
prerequisite guide. It distinguishes derived work from supplied proofs,
states the endpoint, identifies a control and its repair, and lists
judgments, audits, dependency boundaries and witnesses by source path.
The checker prints their source lines. The commands in the data are
instructions for a separate proof run. The checker never executes them.

## What the sources support

| Task and actual program | Selected result and boundary | Paired example available today |
| --- | --- | --- |
| [Scalar award](../../../examples/library/award.hpp) | [Reference update](../../../tests/framework/invoke/AuditAward.lean) preserves the new score 14 and returns 28 from input 11. Main returns 42. | Refute 39 and reject the wrong selected operation. |
| [Array clear](../../../tests/framework/erase.cpp) | [Open slice contract](../../../tests/framework/invoke/AuditErase.lean) covers a zero length. The interior three cells become zero and the client returns 17. | Suffix 1 fails. Suffix 0 restores the invariant. |
| [List reversal](../../../examples/library/int_list.hpp) | [Structural link](../../../tests/framework/views/ChainLink.lean) preserves node identity. The client pops 42 and releases the remaining nodes. | Reject a back edge and a shared child. |
| [Circular queue](../../../examples/library/queue.hpp) | [Generated push](../../../tests/framework/invoke/AuditQueue.lean) and installed siblings close client A with 0. The separate explicit client B returns 20. | Refute size 1 after the refusal and wrap sequence. |
| [Dynamic growth](../../../examples/library/mini_vector.hpp) | [Rollback cases](../../../tests/framework/lifetime/GrowthCases.lean) preserve original designations. The linked vector catches 72 and 71, retries and returns 42. | Refute an unchanged destruction counter for a nonempty failed prefix. |
| [Move-only owner](../../../examples/library/unique_int.hpp) | [Generated release](../../../tests/framework/invoke/AuditUnique.lean) transfers the target and leaves an empty handle. B catches 20. A separately returns 42. | Distinguish a missing room bound from a missing take rule at one site. |
| [Binary tree](../../../tests/framework/tree/tree.hpp) | [Explicit and inferred rank](../../../tests/framework/tree/README.md) govern the same iterative body. The initialized three-node caller returns 3 and retires its array. | A shared child violates the encoding and a witness counts 4. |
| [Failed constructor body](../../../examples/library/body_failure.cpp) | [Whole-program proof](../../../tests/framework/lifetime/CompositionAudit.lean) drains Inner then Outer and catches 7. The result is 24. | Omitting or swapping entries violates the certified word. |
| [Generic search](../../../examples/library/search.hpp) | [Three schema links](../seek-client.md) give 1 for the signed pointer, 2 for the unsigned cursor and 0 for the two-mode guarded client. | Reject crossed pointer and cursor endpoints, a later duplicate or changed dispatch. |
| [Concurrent FIFO](../../../examples/library/parallel.cpp) | [Two successful pushes](../equal-returns.md) on one linked execution both return true and save 123. A failed pop also preserves 123. | Reusing the earlier return key rules out the altered path even with equal replies. |
| [Two-library client](../../../examples/deterministic/combined.cpp) | [Both explicit links](../../../tests/framework/clients/CombinedResults.lean) give 7 with receiver 11 destroyed before source 6. The generated client uses AB. | Reverse the destructor word or add a spent slot. |

## Remaining work

* **Scope of the new links.** The [equal-response witness](../../../tests/framework/protocol/ProtocolEqualLink.lean)
  identifies two calls by their worker and sequence number. The replies
  and saved cells agree, even though the inserted integers differ. The
  [abstract twin example](../../../tests/framework/protocol/ProtocolExamples.lean)
  has equal inputs and different replies. The [search comparison](../../../tests/framework/algorithms/SeekClientCompare.lean)
  checks ten endpoint types after linking. The public mains cover three
  selections. Signed length two appears only in the schema selection set.
* **Comparability.** The growth client has intermittent failures on
  reserve calls between pushes. The
  failed-body proof starts at a whole translation unit, without a separate
  public header link. The list witness is separate from the views job.
* **Input class.** The five [opt-in jobs](../../../tests/framework/invoke/README.md)
  document specification-only award, domain-assisted erase, queue and
  unique, and a contract-only open combined client. The `assistance` field
  records the selected role at that documented level after tuning.
  The remaining routes are interactive and reuse prior proofs. No
  whole-bundle classification, first-pass success rate or absence of repairs
  follows from this inventory. The [worker audit](../invoke-audit/README.md)
  distinguishes operation, caller, installation, registration and witness
  inputs. It requires actual job outputs.
* **Cost and diagnosis.** The `runtime` field records known semantic charges
  or witness fuel. The `costScope` field lists support that a cost study
  must include. The [resolved inventory](costs/closure.md) counts
  transitive source files and generated translations. Full accounting
  still needs the emitted proof terms and matched explicit and opt-in results. The scripted repairs are minimal among
  the prescribed actions. The authors selected each site and wrote
  the local rules.

## What the reader validates

The reader compares 202 exact file digests and the reviewed map digest,
checks ordered plan selectors and launch roots, checks the five invocation
jobs against their expected profiles, and locates literal Lean names in
their namespaces. Generated names point to the source command. The
matching audit checks the declared roles through `#cpp_result` and
`#cpp_expect`. An `@audit` reference denotes an anonymous audit command.
A source line is a locator. Only elaboration and replay can establish
the actual constants and dependencies. The explicit header lists help
identify quoted includes, without simulating compiler search order.

The reader checks the selected files only. It does not attest a clean
build, transitive closure, installed objects, axiom reports, negative
outcomes or timings. After a source change, review the affected row,
declarations, source digests and reviewed map digest together. There is
no automatic acceptance or re-pinning path.
