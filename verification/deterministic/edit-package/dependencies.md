# Inspect the installed AB caller before and after commutation

[ProjectedDependency](../../../tests/framework/edited/ProjectedDependency.lean)
starts at `DerivedPair.Consumer.safe`, then checks `Consumer.installed` and
`Consumer.caller` independently. This matters because a theorem conjoining
installation with a moved-site proof could reach an implementation through
either conjunct. The audit imports only `BridgeLink` and the kernel dependency
reader. Neither the site lemmas nor the old `InvokeCases.CombinedAB` route
can supply a missing edge.

## Reproduce

Use the repository root and the pinned Lean toolchain. Set `before` and
`after` to the original and edited [projection](projection.md) output
directories. Each must retain its installation objects and its
`logs/BridgeLink/command.json`. That command records the precise projection,
proof, native and verifier paths for its own installation. Use trusted
records and objects from the corresponding package runs. Set `out` to a new
absolute directory with an existing parent.

```bash
set -eu
mkdir "$out"
src=tests/framework/edited
export LEAN_NUM_THREADS=1
audit_projection() (
  mkdir "$out/$2"
  search=$(python3 -IB -c 'import json,sys
with open(sys.argv[1]) as f:
    print(json.load(f)["LEAN_PATH"])' "$1/logs/BridgeLink/command.json")
  export LEAN_PATH="$out/$2:$search"
  for unit in ProjectedDependency "ProjectedDependency$2"
  do
    lean -j1 -DElab.async=false -R "$src" -o "$out/$2/$unit.olean" "$src/$unit.lean"
  done
  leanchecker -v ProjectedDependency "ProjectedDependency$2"
)
audit_projection "$before" Original
audit_projection "$after" Edit
```

Both environments must report `projected AB verified 39 reachable declarations and 40 direct edges`.
Check the assumption reports for `ProjectedDependency.linked`,
`DerivedPair.Consumer.{caller,installed,safe}` and the variant's
`ProjectedDependency.{Original,Edit}.source`. Each used only `propext`,
`Classical.choice` and `Quot.sound` here. Both named modules replayed once in
each environment.

## What the checks cover

* Each of the 39 named declarations occurs once in the imported modules and
  belongs to its designated module. A body must reference exactly the listed
  children among those 39. The traversal skips binder annotations, substitutes
  local lets and reduces immediate lambda applications. The installer also
  has to apply the open caller with all nine provider arguments in order.
* The A route reaches the linked `stepRun`, the spatial update and the getter.
  The B route reaches `ShiftTest.mapB`, the current AB binding, the local
  destructor body, teardown and retirement. The transport branch checks
  `method`, destructor dispatch, `rule` and `segment`. A separate full closure
  through types and values checks assumptions and excludes witnesses, other
  clients and stale inputs. The caller's closure excludes concrete providers.
* The native definitions occupy positions 1 and 15. The
  [original](../../../tests/framework/edited/ProjectedDependencyOriginal.lean)
  member occurs at child path `[0,1,0,1,0,0]` on line 12, column 13. The
  [edit](../../../tests/framework/edited/ProjectedDependencyEdit.lean)
  moves it to `[0,1,0,1,1,0]` at column 17. Each variant proves the other
  read absent. The single `Eval.add` in the linked step proof uses load then
  literal originally and literal then load after the edit. Only the edit
  uses `Int.add_comm` there.
* Exact diagnostic controls reject a reverse shift hidden in an unused let,
  an omitted actual edge, a false owner, a ban on the required destructor
  body, a caller hidden in an unused let and the opposite operand derivation.

The direct graph is a source-specific projection of serialized syntax.
It does not establish semantic indispensability of every occurrence.
Argument expressions can contain types. The graph and controls run at
elaboration. Named replay checks the new declarations. Source freshness,
object provenance, the public stage's actual search path, incompatible
program behavior and work avoided require the separate package and
[workflow checks](workflow.md).
