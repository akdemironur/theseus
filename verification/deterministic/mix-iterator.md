# Nine ways to keep the saved pointer across reserve

An open MiniVector caller owns a budget, a saved pointer slot and the
vector, in that order. Reserve needs the vector and budget together.
The caller then evaluates size. On the no-growth path the old element
can still be designated. On publication the saved pointer bytes survive,
the previous block is dead and dereference cannot be justified.
All nine proofs retain this alternative, the same effect word, exact
block count and an arbitrary surrounding caller.

[The common proof](../../tests/framework/plan/MixIteratorCore.lean)
applies `Take.rule` at the actual indexed call. `finish` requires a
proof of resource selection and a proof of both operations. `canonical`
puts the public arguments back in their original grouping.
[The link](../../tests/framework/plan/MixIteratorLinks.lean) supplies
the public header implementation separately for each open proof.
The resulting judgments match `IteratorJoin.linkedSaved`. As in the
[original example](join.md), these are open compositions of public methods.

* [Eager](../../tests/framework/plan/MixIteratorEager.lean) expands the
  observer twice. [Replay](../../tests/framework/plan/MixIteratorReplay.lean)
  reconstructs the root and its two children by occurrence.
* [Structural](../../tests/framework/plan/MixIteratorStructural.lean)
  selects the vector at index 2, then the budget at 0. The remaining
  leaf must be the pointer. [The checker](../../tests/framework/plan/MixIteratorCut.lean)
  rejects changing the second deletion to 1.
* [Normalized](../../tests/framework/plan/MixIteratorNormalized.lean)
  and [CheckedShare](../../tests/framework/plan/MixIteratorCheckedShare.lean)
  share eligible pure terms in the direct and structural proofs.
* [Named](../../tests/framework/plan/MixIteratorNamed.lean) invokes the
  same observation lemma twice. [Join](../../tests/framework/plan/MixIteratorJoin.lean)
  injects both predecessors and proves the continuation once under
  every packet. [SharedJoin](../../tests/framework/plan/MixIteratorSharedJoin.lean)
  adds local sharing. [All](../../tests/framework/plan/MixIteratorAll.lean)
  combines the packet, checked cut, three reconstruction nodes and sharing.

The [audit](../../tests/framework/plan/MixIteratorAudit.lean) compares
open types and linked judgments, then checks actual observer counts,
both predecessor proofs, the expected route and the forbidden alternatives.
The open arms import the existing interface and predecessor lemmas from
`JoinSaved`. Earlier complete conclusions are excluded from the proof
dependencies. The audit checks the import closure for competing arms,
providers and strategy modules. Five additional occurrences of
`Join.Site.arm.eq_1` in the comparison were audited with their own payloads.
The separate module checks include those five.

## One public development observation

The first four numbers measure the named open theorem's value with
[Terms.lean](stress/Terms.lean). Selections count rewrites by the local
sharing pass, with a dash when disabled. Imports count transitive module
names. Object bytes, elapsed seconds and peak resident KiB cover one
whole module each, including Lake startup for compilation and replay.

| Arm | Expanded | Distinct | Depth | Binder depth | Selections | Imports | Bytes | Compile s | Replay s | Compile KiB | Replay KiB |
|---|---|---|---|---|---|---|---|---|---|---|---|
| Eager | 71523 | 4892 | 119 | 38 | – | 2499 | 176632 | 0.65 | 1.17 | 1439092 | 1003476 |
| Replay | 71523 | 4892 | 119 | 38 | – | 2551 | 176776 | 0.67 | 1.18 | 1461404 | 1021904 |
| Structural | 71523 | 4892 | 119 | 38 | – | 2506 | 176744 | 0.63 | 1.16 | 1445056 | 1005148 |
| Normalized | 71523 | 4892 | 119 | 38 | 30 | 2820 | 176776 | 0.84 | 1.19 | 1704204 | 1149668 |
| Named | 36927 | 3154 | 92 | 34 | – | 2498 | 87040 | 0.59 | 1.13 | 1428536 | 991716 |
| Join | 351 | 280 | 36 | 18 | – | 2498 | 19736 | 0.50 | 1.11 | 1410036 | 996592 |
| CheckedShare | 71523 | 4892 | 119 | 38 | 30 | 2827 | 176888 | 0.86 | 1.23 | 1704256 | 1152288 |
| SharedJoin | 351 | 280 | 36 | 18 | 0 | 2819 | 19896 | 0.57 | 1.19 | 1670288 | 1137376 |
| All | 351 | 280 | 36 | 18 | 0 | 2874 | 20136 | 0.57 | 1.17 | 1695960 | 1154340 |

Direct and replay produce the same counts. The normalized direct proof
makes 30 selections, with no change in the compiled counts. The joined
proof has no eligible repetitions in its root. The type checker still
needs the shared tail, packet rules, branch proofs and caller frame.

For scale, `finish` contributes 27,089 expanded occurrences to every
arm, and `canonical` contributes 1,829 at link time. Charge each selected
helper body once. With direct selection (`gather`, 131), the eager root
and its selection total 71,654. The named route adds `readSize` (19,761)
once and totals 56,819. The packet route also adds `Join.split` (175),
`Join.bind` (14,614) and `Join.Edge.inject` (2,397), giving 37,429.
These subtotals exclude the common wrappers above, predecessor proofs,
generated equations and the rest of the import closure. They are not
complete dependency totals.

The core, [inline syntax](../../tests/framework/plan/MixIteratorInline.lean)
and structural modules occupy 85,408, 960,472 and 59,608 bytes.
The last uses `extract` (389 occurrences), plus the existing separation
and plan modules (673,584 and 235,776 bytes). The large inline module
stores a tactic quotation. Linking the nine results took 0.59 seconds.
The audit took 12.95 seconds to elaborate and 1.19 seconds to replay.
The [guarded owner comparison](mix-owner.md) shows a smaller change in
the root size. Keep the current default. These observations cannot
settle paired costs or separate search and reconstruction times.

## Focused reproduction

Use the existing project libraries and framework modules for
[reconstruction](reconstruction.md), [sharing](normalize.md) and
[structural certificates](separation.md). Put `JoinIterator`,
`JoinIteratorControls`, `JoinSaved`, `JoinIteratorLink` and the
`tests.framework.AuditParts` helpers in `base` as in [join](join.md).
In Bash, use an absolute output path for the new modules.

```bash
set -eu
mkdir "$out"
export LEAN_NUM_THREADS=1 LEAN_PATH="$out:$base${LEAN_PATH:+:$LEAN_PATH}"
src=tests/framework/plan
mods=(MixIterator{Core,Inline,Cut,Eager,Replay,Structural,Normalized,Named,Join,CheckedShare,SharedJoin,All,Links,Audit})
objects=()
for m in "${mods[@]}"; do
  lake env lean -j1 -DElab.async=false -R "$src" -o "$out/$m.olean" "$src/$m.lean"
  objects+=("$out/$m.olean")
done
for m in "${mods[@]}"; do
  lake env leanchecker -v "$m"
done
observer=verification/deterministic/stress/Terms.lean
lake env lean -j1 --run "$observer" "${objects[@]}" "$base/JoinIterator.olean"
lake env lean -j1 --run "$observer" .lake/build/lib/lean/Theseus/Framework/{Join,Separation,SeparationPlan}.olean
```

Expect 22 named assumption reports, nine import counts, five duplicate
payload diagnostics, 14 replay acknowledgements and 15 plus three object
records. The structural and memory measurements are distinct from
the logical checks.
