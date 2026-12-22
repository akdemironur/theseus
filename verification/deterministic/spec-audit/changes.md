# Same result, different ownership

A caller constructs one `UniqueInt` from an allocation containing 42,
moves it to `b` and checks the moved-from handle. Three variants all
return 42. The last live inventory distinguishes one of them.

| Last operation | Inventory at the boundary | Verdict against `transfer` |
|---|---|---|
| [Read the owned pointer](../../../examples/library/unique_a.cpp) | Empty | Original satisfies the contract |
| [Read through the released pointer](../../../tests/framework/specification/drop.cpp) | One live token | Counterexample at line 7, column 10 |
| [Give the released pointer to a third owner](../../../tests/framework/specification/take.cpp) | Empty | Equivalent observations at line 7, column 15 |

The [unchanged contract](../../../tests/framework/specification/UniqueContract.lean)
requires one slot and initial credit 42. The input is bound to the actual
initializer and the remainder of each selected `main` by a definitional
entry equality. The selected statement index is 3 in both variants.
`release()` relinquishes the pointer without deleting it. The first
variant that calls it has no owner left to dispose of the allocation.
The third owner in the second variant runs its destructor before exit.
No invalid C++ executable has to run to exhibit the counterexample.

## What the proofs establish

[UniqueBehavior](../../../tests/framework/specification/UniqueBehavior.lean)
derives existence of a path to a terminal state by induction on a
[complete execution tree](../../../tests/framework/specification/owned/OwnedCover.lean).
Its reply theorem needs the tree, the actual input and observation bindings,
and a projection law for **every** final path. It proves both directions of
the characterization of actual replies. Per-path token numbers are existential.
No address equality between separate processes is required.

* [The dropped pointer](../../../tests/framework/specification/UniqueBodyEdit.lean)
  has a legal start and an actual unreclaimed reply. `failsDisposal`
  checks the counterexample and `refutation` negates the original contract's
  correctness on this body. The weaker contract already permits this reply.
* [Readoption](../../../tests/framework/specification/UniqueEquivalent.lean)
  proves equality of actual reply sets with the original and transfers
  correctness across that equality. `sameDisposal` compares the intended
  observation directly with the new program's actual reply relation.
* Both proofs rule out infinite executions. Heights 400 and 500 are used
  only to construct complete trees. The [joint audit](../../../tests/framework/specification/UniqueChangesAudit.lean)
  proves the two swapped tree predicates impossible at **any** height.
  It excludes the independent witness modules and checks positive and
  forbidden dependencies. The two body proofs remain separate.

The proof covers the declared singleton input and the result and allocation
history observations. It makes no assertion about matching step counts,
intermediate handle identities, general argument values or performance.

## Focused user command

Use the prerequisites from [the ownership proof](ownership.md#focused-reproduction).
Here `root` holds the approved ownership and common modules and `out` holds
the ownership derivations through `OwnedCorrect` and `OwnedTotal`. Use an
absolute, unused location for `changes`. From the project root run

```sh
export LEAN_PATH="$out:$root/ownership:$root/common:$(lake env printenv LEAN_PATH)"
bash tests/framework/specification/changes.sh "$changes"
```

[The shell command](../../../tests/framework/specification/changes.sh) imports
and reads back the two C++ files with the same header, compares the exact
[JSON lines](../../../tests/framework/specification/changes.expected) and
checks six named replay acknowledgements. The focused implementation checks
ran these operations directly. The wrapper was syntax checked. The audit
was extended after the first module checks and its final version was
checked separately. All 20 assumption reports used only `propext`,
`Classical.choice` and `Quot.sound`. Two attempted swapped reductions
stalled. The explicit negations supply the rejection evidence.

## Eight ordered specification jobs

[B1 reader and producer](../b1_specification.py) bind the
[earlier 32 sources](README.md) and nine supplemental inputs. The
supplement includes both C++ files, three Lean modules and four shared
ownership derivations. The joint audit stays outside both independent jobs.

| Arm | Assigned rows | Physical query lines | Expected replay names | Child commands |
|---|---:|---:|---:|---:|
| Debit original | 1–10 | 10 | 13 | 16 |
| Changed contract | 11 | 1 | 6 | 12 |
| Changed body | 12 | 1 | 5 | 11 |
| Equivalent debit | 13–14 | 2 | 8 | 14 |
| Unique original | 15–16 | 3 | 4 | 9 |
| Changed ownership contract | 17 | 3 | 4 | 9 |
| Dropped pointer | 18 | 2 | 9 | 16 |
| Readopted pointer | 19 | 2 | 9 | 16 |

Each of the first two ownership jobs independently emits both contracts'
reports. Both replacement bodies import `UniqueContract` and re-emit its
permission question. Each assigned answer counts once. The expected
24 physical lines yield 14 distinct checked answers and five notices.
The 16 helper assumption reports per replacement body have their own
stream checks. A surviving input, unknown equivalence and permission
cannot be promoted to a defect, a proof or a reachable state respectively.

The supervising driver proposes `jobs(root, src, True)` in matrix order.
After review it obtains `src, commands` with
`approved(release, snapshot, plan, review, pin, root)`. It calls
`produce(root, src, commands, pin, index, preceding, invoke)` for each
index from zero through seven. The first predecessor is `None`.
Subsequent calls require the preceding authenticated stamp. The monitor
executes the locally derived `step` passed to `invoke(step, stdout, stderr)`
with the stated working directory, environment and arguments. It returns
the numeric status. Keep the stamps, resource logs and failed trials in
supervisor storage. `check(root, src, commands, pin, stamps)` independently
reopens the complete chain.

```sh
python3 -IB -W error verification/deterministic/test_b1_specification.py -v
```

The 27 tests include public input registration, ordered synthetic jobs,
changed approvals, interrupted children and evidence substitutions.
The two additional per-arm audit programs compiled against the development
proof objects and produced empty diagnostic logs. The eight supervised
invocations, full replay accounting, tool provenance and host isolation
remain outside this development result.
