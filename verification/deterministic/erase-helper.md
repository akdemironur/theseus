# Compare three proofs of the erase suffix

[clear_all](../../tests/framework/erase.cpp) writes from high indices
to low ones. If `j` cells remain, `(xs.drop j).reverse` lists the
original values at visited positions in write order. Each write puts
a zero at the front of the finished suffix. This is a mathematical
model of positions. The C++ loop never needs to read an old value.

The [common countdown](../../tests/framework/synthesis/EraseHelperRun.lean)
uses this image of the data.

```lean
xs.take j ++ (xs.drop j).reverse.foldl (fun ys _ => (0 : Int) :: ys) []
```

The selected program decrements before writing. At a nonempty step,
`write` splits the original list at the selected index and applies
`List.set_append_right`. The remaining equality `newest` follows
by `cpp_aux_lookup` using `List.reverse_cons` and `List.foldl_append`.
Length preservation and the final output use the [same helper
statement](../../tests/framework/synthesis/EraseHelperLaw.lean) in all
three arms. It holds for every integer value and every list of visits.

| Proof | Calculation | Helper tokens |
|---|---|---:|
| `library` | Specialize `List.foldl_flip_cons_eq_append`, then simplify a constant map and the reversed replication | 39 |
| `manual` | Induct on the visits, generalize the accumulator and specialize at the empty list | 101 |
| `generated` | Ask `cpp_aux` after testing the fixed lookup vocabulary | 13 |

The library proof already suffices. This is **rediscovery** under the
existing bounded grammar. No library rule was removed. The procedure's
fixed lookup table has no fold-to-map theorem. The first proposal places
the accumulator before the replicated values. It stalls at the base
case and has a concrete counterexample. Proposal 1 proves

```text
visits.foldl (fun ys _ => v :: ys) acc = List.replicate visits.length v ++ acc
```

The trace uses the fold constructor equation, the tail hypothesis,
`List.length_cons`, `List.replicate_succ'` and `List.append_assoc`.
There are no unused successes. The [controls](../../tests/framework/synthesis/EraseHelperControls.lean)
replay this proposal under append and prove `sameData` for every index.
This recovers the [original erased image](../../tests/framework/ConditionsLoop.lean).
The original point update alone has no exposed recursive fold and leaves
a residual under `cpp_aux`. The proof `oldStep` resolves it through the
image equality and checked write. This comparison supplies no second
independent application of the discovered equation.

## Checked boundary

Each of `byLibrary`, `byHand` and `bySearch` proves exactly the type of
`Erase.clearAll`. For a legal slice with length at most 2,147,483,647
and room for two slots, the call preserves the outer frame and generation,
returns unit silently and produces exactly that many zeros, including
the empty case. The open caller uses only the range contract. The
three closed proofs cover the same program on five cells, preserving
8 and 9 outside the three written cells. Every terminating outcome
returns 17. An independent witness supplies the converse.

[EraseHelperAudit](../../tests/framework/synthesis/EraseHelperAudit.lean)
checks the three applications and follows their actual dependencies.
The generated helper uses `List.rec` and cannot import the manual proof
or the library shortcut as its proof. The earlier completed operation
and update are excluded. Controls cover the wrong orientation, another
list's length, an unsupported nonvariable induction argument, replay
of the discarded proposal, insufficient budgets and a rewrite cycle.

The project lexer counts 119 tokens in the law file, 706 in the model
and applications, 807 in the controls and 589 in the audit. The helper
rows above are included in those numbers. The two [existing search
modules](auxiliary.md) add 2,130 and 1,091 support tokens if charged
in full. These figures exclude other imported libraries, the native
translation and C++ input. The model, decomposition, index facts and
countdown are supplied. A shorter helper invocation alone establishes
no overall saving.

## Reproduction

Use the existing [propagation input](propagation.md) with the erase
translation `Program` first among flat modules of that name. Keep
`ConditionsLoop`, `Theseus.Framework.Invoke`, `Theseus.Framework.AuxiliaryMode`
and `tests.framework.AuditModules` on the project Lean path. Run from
the repository root in Bash with `out` a new absolute directory.

```bash
set -eu
mkdir "$out"
export LEAN_NUM_THREADS=1 LEAN_PATH="$out:$LEAN_PATH"
src=tests/framework/synthesis
mods=(EraseHelper{Law,Run,Controls,Audit})
for m in "${mods[@]}"; do
  lean -j1 -R "$src" -o "$out/$m.olean" "$src/$m.lean"
done
leanchecker -v "${mods[@]}"
```

Expect public reuse on the write, discovery of proposal 1, replay under
one congruence, one detected cycle, 18 named assumption reports and
four module acknowledgements.
