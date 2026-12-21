# Matched manual and constructor controls

This extends the [first lexical study](README.md) with two checked open
operations per case. The three targets stay fixed. Each proof uses the
same `Separate.{Scan,Drain,Partial}.realize` adapter and both handwritten
fields from the independent ablations. No inferred cost or ownership
field enters either proof.

* [Manual](../../../tests/framework/partial/Manual.lean) writes a
  `VC.Plan` whose invariant includes the entire path to the current
  cursor. The proof supplies each premise of `Plan.run`. Its exit
  combines the structural history with the handwritten update and
  terminal frame. `enterTest` takes the suffix of the all-steps
  segment after the silent loop entry. The continuation, observation
  word and public endpoint stay fixed.
* [Explicit](../../../tests/framework/partial/Explicit.lean) supplies
  both fields to `SeparateLoop.combine`. The constructor closes the
  traversal through `Costs.execute` and `Resources.history`.
  Each arm independently gives open object search, IntList clear,
  drain-until and the same three concrete drains at 6, 8 and 2 slots.
* [RouteControls](../../../tests/framework/partial/RouteControls.lean)
  checks all eight endpoint comparisons against the independent route
  and walks both imported payloads. A constant rank loses strict
  progress. Strengthening just the invariant with a zero paid count
  loses preservation on the first real deletion. Both mutated plans
  still admit that edge. Restoring the original plan proves both
  conditions on arbitrary advanced witnesses. The [existing controls](../../../tests/framework/partial/Controls.lean)
  cover the missing key loan, extra terminal charge, lost suffix,
  mismatched steps and stale generation.

## Focused use

After [the separate pass checks](../separate.md), keep the same
`objects` directory with the partial controls. Use the project root.

```sh
set -eu
export LEAN_NUM_THREADS=1 LEAN_PATH="$objects"
for m in AuditModules AuditParts partial/Manual partial/Explicit partial/RouteControls
do
  f=tests/framework/$m
  lake env lean -j1 -R . -o "$objects/$f.olean" "$f.lean"
done
for module in Manual Explicit RouteControls
do
  lake env leanchecker -v "tests.framework.partial.$module"
done
d=verification/deterministic/traversals
python3 -I -B "$d/open_routes.py" > "$objects/open.json"
python3 -I -B "$d/test_routes.py"
python3 -I -B "$d/open_routes.py" --against "$objects/open.json" > /dev/null
```

The new proofs produced 17 named reports and three module
acknowledgements. The raw observations used separate output roots
with byte-identical imports. Reconstruction and replay costs below
are single process measurements with prepared imports.

| Module | Lean seconds | Replay seconds |
| --- | ---: | ---: |
| Manual | 2.83 | 0.86 |
| Explicit | 4.38 | 0.83 |
| RouteControls | 2.29 | 0.85 |

These intervals include different audit and witness code. They do not
support a performance ranking. No automatic solving or end-to-end
savings score follows from these controls.

## Source accounting

[open_routes.py](open_routes.py) unions the two manual-field selections,
drops the individual selectors, and adds the actual new selectors and
support. It charges all of the Plan driver to this comparison, including
the strengthened invariant and entry projection. The same source can
serve all three operations and counts once in the union. The original
[lexical policy](README.md) and its exclusions apply.

| Route | Scan M / U | Clear M / U | Partial M / U | Union M / U | Whole files U | Reviewed imports U |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Manual Plan | 4761 / 5204 | 6155 / 6550 | 8832 / 10087 | 15291 / 17110 | 22179 | 24778 |
| Explicit constructor | 3414 / 3857 | 4808 / 5203 | 7485 / 8740 | 13944 / 15763 | 21137 | 23736 |
| Joint | 2432 / 2875 | 3865 / 4260 | 6511 / 7766 | 11703 / 13522 | 20120 | 22719 |
| Separate | 2372 / 2815 | 3924 / 4319 | 6456 / 7711 | 11647 / 13466 | 20120 | 22719 |

Mechanical M includes proof, adapter and hint tokens. Authored U also
counts specifications and representation inputs. Both manual routes
share 13,739 M and 15,558 U before their new support. Their difference
is 1,347 tokens for the selected declarations and 1,042 at whole-file
scope. The recurring source selects the same model and local effects.
Witness and control additions count separately at 507 U for Manual and
812 U for Explicit. Raw engine files, imported roles outside the reviewed
slices and the original Search side charges remain separate in this
bounded comparison. The last column includes reviewed test imports
only. The [joint audit](../agreement.md) and RouteControls are additional
audit modules outside both applications.
