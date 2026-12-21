# Comparing numeric loop invariants

[Propagation](../../Theseus/Framework/Propagation.lean) projects each
loop onto its initial length, distance travelled, completed iterations
and slots spent on back edges. The caller supplies the projection,
positive step size, per-edge charge and availability of early exit.
[PropagationProof](../../Theseus/Framework/PropagationProof.lean)
checks introduction, preservation, strict rank decrease, bounds and
exclusion on arbitrary points. Exit branches remain distinct.

| Selected site | Step | Back edge slots | Checked use |
|---|---:|---:|---|
| stride_until | 3 | 0 | Indexed rule, overshoot by at most two |
| series | 2 | 0 | Traversal with signed intermediate bounds |
| erase | 1 | 0 | Buffer contract on the actual array |
| scan | 1 | 4 | Traversal, exhausted test costs two and found costs three |
| reverse | 1 | 1 | Operation with the derived relinking lemma |
| reverse_checksum | 1 | 1 | Traversal with linked node and arithmetic obligations |

All 30 site and method combinations have a checked proposal. The
[comparison](../../tests/framework/synthesis/PropagationCases.lean)
proves equivalence of the retained predicates to the deletion arm.
The 17 atoms include positivity, exact endpoint, caps and two types of
affine equality. A start eliminates strict positivity, one step fixes
both slopes and the smallest sufficient cap, and terminal overshoot
rules out the exact endpoint at steps two and three.

* Deletion filters in three stages. Conjunction tests the start and
  its successor together. Branch propagation checks first differences.
* Widening uses thresholds at rounds two and four, dropping the absolute
  bound in round eight. Seven rounds on stride leave a finite upper
  bound of 33 and an unresolved result.
* The constrained arm tries up to 125 triples in a fixed order.
  Excluding the successor of an empty range rules out excess slack.
  Each selected triple goes through the same independent induction check.

Signed arithmetic, ownership, shape, terminal effects and the nonlinear
accumulator relation still need concrete proofs. The
[controls](../../tests/framework/synthesis/PropagationControls.lean)
include a stale generation, overlapping cells, bad ghost progress,
overflow, changed stride and incorrect terminal costs. These checks
establish development coverage of the listed judgments. They supply
no timing comparison or generalization result.

## Focused commands

Make the [auxiliary](auxiliary.md), [recurrence](recurrence.md) and
[invariant](invariant.md) dependencies available on `LEAN_PATH` with
`tests.framework.AuditModules`. Use an absolute new `out` for the
generated modules.

```bash
set -eu
mkdir "$out"
export LEAN_NUM_THREADS=1 LEAN_PATH="$out:$LEAN_PATH"
src=tests/framework/synthesis
tool=.lake/build/bin/theseus
for flag in --write ""; do
  "$tool" import "$src/PropagationStride.hpp" "$out/StrideSource.lean" \
    --name Theseus.Tests.StrideSource.program --library --declarations $flag
  "$tool" import tests/framework/erase.cpp "$out/Program.lean" --name Erase.program $flag
done
for m in StrideSource Program; do
  lake env lean -j1 -R "$out" -o "$out/$m.olean" "$out/$m.lean"
done
for m in ConditionsLoop WhileSearch; do
  lake env lean -j1 -R tests/framework -o "$out/$m.olean" "tests/framework/$m.lean"
done
for m in Propagation PropagationProof; do
  mod=Theseus/Framework/$m
  lake env lean -j1 -R . -o ".lake/build/lib/lean/$mod.olean" "$mod.lean"
done
mods=(Propagation{Cases,Stride,Erase,Scan,Series,Checksum,Reverse,Controls,Audit})
for m in "${mods[@]}"; do
  lake env lean -j1 -R "$src" -o "$out/$m.olean" "$src/$m.lean"
done
lake env leanchecker -v Theseus.Framework.Propagation Theseus.Framework.PropagationProof "${mods[@]}"
```

Expect six reports listing the candidates and witnesses, 19 named axiom
reports and eleven module acknowledgements.
