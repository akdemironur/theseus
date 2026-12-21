# Spatial matching and operation adapters

The [Phase 2 interaction](../matrix/plan.json) changes two choices on each
of two real methods. The proof must still have the original method type.
Each choice is linked into both public clients of that experiment.

| Route | Extraction | Return to the public method type |
| --- | --- | --- |
| direct | Iris proof | Explicit indexed projection |
| matcher | Checked `Take` recipe | Explicit indexed projection |
| adapter | Iris proof | Functional synthesis after the projection |
| both | Checked `Take` recipe | Functional synthesis after the projection |

[MatchQueue](../../../tests/framework/views/MatchQueue.lean) proves the
empty and successful `try_pop` paths. The fresh provider consumes a proof
that the fields and writable output can be selected. `cpp_reserve` picks
paths `[0,0]` and `[1]` and preserves the backing slice and storage. The
success path updates the output and advances the head. Failure keeps its
previous value. `RefineQueue.popRule` derives a unique output from the
raw operation. Clients A and B prove `VerifiedMain` with normal answers
0 and 20 and an impossible exception post.

[MatchUnique](../../../tests/framework/views/MatchUnique.lean) derives
distinct receiver identities and disjoint assets from ownership. The
primitive consumes the two handles and the old destination asset. The
incoming asset stays in the frame. `cpp_ordered` picks paths `[0,0]`,
`[1,0]` and `[0]` as the supply shrinks. After the assignment the caller
attaches the asset to the destination. `RefineUnique.transferRule` checks
the transfer and reconstitutes `Unique.Assign` with charge five. The
open clients use `cpp_client`. The linked results are `Automatic.Complete`
at 20 for B and 47 for the interleaved caller.

The [audit](../../../tests/framework/views/MatchAudit.lean) checks both
provider types, four open clients, eight operation types and sixteen
linked results. It requires the expected primitive transitions, extraction,
actual method projection and provider in each relevant closure. Sibling
routes, prior complete implementations, old selected method proofs and
disabled mechanisms are forbidden. Both raw module payloads are checked,
including generated declarations. The tests reject a missing writable
output or incoming asset, a cleanup method substituted for pop, incorrect
pop outputs, self move substituted for transfer and two changed endpoints.
The modules import implementation support. Closure restrictions on open
claims here provide no separate-environment package evidence.

## Reproduction

Use the [phase driver](../development/phases.md) from the project root
with installed project support. Choose an unused external absolute `out`.
The driver registers 26 local modules in this case. The reader checks
the two full spatial traces, 48 named axiom reports and 30 type matches.
Run only the last three commands for the static and receipt controls.

```sh
dev=verification/deterministic/development
python3 -IB "$dev/phases.py" details 2 matching
python3 -IB "$dev/phases.py" run 2 matching "$out"
python3 -IB "$dev/phases.py" check 2 matching "$out"
python3 -IB -W error "$dev/test_driver.py"
python3 -IB -W error "$dev/test_phases.py"
python3 -IB -W error verification/deterministic/matching/count.py
```

Development used installed support, `RefineQueue`, `RefineUnique`,
`tests.framework.{KernelDeps,AuditModules,AuditParts}` and
`tests.framework.invoke.Check`. With these objects on `LEAN_PATH`,
compile `MatchQueue`, `MatchUnique` and `MatchAudit` in that order with
`lake env lean -j1 -R tests/framework/views -o "$d/$m.olean" "tests/framework/views/$m.lean"`
and place `$d` first on that path. The focused
`lake env leanchecker -v MatchQueue MatchUnique MatchAudit` acknowledged
the three new modules in 2.79 s with peak 1,180,268 KiB. The phase
driver's registered plan and reader were tested separately. These are
single development observations.

## Cost of the two choices

[The reader](count.py) checks the input hashes, strips comments with the
pinned meter and counts a physical line once per selection. Each local
subtotal includes the common provider, the selected extraction, assembly,
method, other operations, installation, both callers and their links.
The next column for each method also includes the selected functional
adapter definitions, proofs and context. Common imports stay in the bill
even when a route does not consume a theorem from the imported module.

| Route | Queue local | Queue with support | Unique local | Unique with support |
| --- | ---: | ---: | ---: | ---: |
| direct | 1,604 | 1,604 | 1,412 | 1,412 |
| matcher | 1,596 | 1,596 | 1,397 | 1,397 |
| adapter | 1,609 | 2,460 | 1,417 | 2,511 |
| both | 1,601 | 2,452 | 1,402 | 2,496 |

The extraction spans change from 30 to 22 and 50 to 35 tokens, including
the trace options. In either order matching saves 8 and 15 tokens.
The adapter adds 5 tokens locally on each method and costs 851 and 1,094
more for the respective public support. Both interactions are zero in
this line selection. The adapter retains the base proof and adds a
checked output relation. It earns no reduction in writing that proof.

Unions across all four routes cost 2,655 and 2,734 tokens including
selected support. Charging the full fixture and refinement files,
including controls and unrelated operations, raises these to 3,923
and 4,789 for every route. The shared audit costs 1,791 tokens.
[SpatialPlan](../../../Theseus/Framework/SpatialPlan.lean) costs 6,226
and [Refinement](../../../Theseus/Framework/Refinement.lean) costs 1,400.
These are lexical counts in selected files. Further imports, full task
role accounting, paired timings, transfer and generated cases remain
outside this comparison. Both mechanisms stay optional.
