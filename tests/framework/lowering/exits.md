# Reached exits of the two scalar loops

[ExitSites.lean](ExitSites.lean) connects the [selected entry simulations](Check.lean)
to [continue_once and return_skips](../../../Theseus/Framework/LowerControl.lean).
Each `Passage` gives the actual parameter entry, reached stores, exact typed and
imported exit segments and the final imported step count with empty ledger.

| Root | Chosen order | Continue | Retest | Early return | Stack holds 2 after cleanup | Normal 2 |
| --- | --- | ---: | ---: | ---: | ---: | ---: |
| `sumPassage` | left first | 84 | 97 | 139 | 158 | 159 |
| `findPassage` | right first | 74 | 87 | 123 | 142 | 143 |

The 13-step continue leaves two scopes, retires temporary 5 and increments
the live index once from 1 to 2. The returning iteration uses fresh temporary
6. Return preserves the value across five scope exits without incrementing.
The sum leaves no live local blocks. The search restores the caller's key
and field. The two exit laws hold for either order at the reached stores.
The full runs are witnesses for input 2 under the listed orders. The
[trusted projection and one-way scope](README.md) remain unchanged.

## Focused reproduction

From the repository root set `lower` to the absolute output of the original
[checked projection](project.py) and `out` to a new absolute directory.
Use the same toolchain and unchanged prerequisite objects. Lean uses one
directory per top-level module name, so mirror the retained `tests` objects
under the new root. This leaves the original 16-module check unchanged.

```sh
set -eu
mkdir "$out"
d=tests/framework/lowering
mkdir -p "$out/$d"
for f in "$lower"/objects/tests/framework/*.olean "$lower"/objects/"$d"/*.olean
do
  ln -s "$f" "$out/${f#"$lower"/objects/}"
done
path=$(python3 -IB -c 'import json,sys; print(json.load(open(sys.argv[1]))["lean_path"])' "$lower/check.json")
unset LEAN_SRC_PATH
export LEAN_PATH="$out:$path" LEAN_NUM_THREADS=1
for m in ExitSites ExitSitesAudit
do
  lean -j1 -R . -o "$out/$d/$m.olean" "$d/$m.lean"
done
leanchecker -v tests.framework.lowering.ExitSites tests.framework.lowering.ExitSitesAudit
```

[ExitSitesAudit](ExitSitesAudit.lean) checks both laws, separate entry
simulations and the full new proof module. It excludes the marked snapshots,
old terminal results and direct proof arm. Expect two assumption reports
with only `propext`, `Classical.choice` and `Quot.sound`, the audit message
and both named replay acknowledgements. One focused development check
took 1.10 s and 1.25 s to compile and 2.55 s for named replay against imports.
