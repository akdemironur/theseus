# Active destructor cut

The five `ActiveCut` modules check
[body_failure.cpp](../../../examples/library/body_failure.cpp) through
[its imported program](../../../Theseus/Library/Recovery/Body.lean).
Names below are in `Composition.ActiveCut`.

`queued` checks 64 instructions from `initial body`. The prefix requires
a singleton `CoreLife.outgoing` set at every instruction. The hand-selected
cut, addresses and adopted word are checked against that machine.
`entered` consumes Inner's request. The independent `writeInner` proof
takes the borrowed integer from 5 to 8. `writeFrame` keeps all other
blocks, the receiver scope and any logical frame across this write.
`active` reaches the instruction before the return, with Outer waiting
and the same exception below both calls.

`returned`, `scanned` and `finished` separate the receiver return, the
empty child scan and the end of Inner's old generation. `between`
retains its address but rules out member access. `sibling` runs Outer,
which writes 31. `withheld` and `reclaimed` distinguish two ended members
and the unpublished parent from the three released blocks. `entire`
proves the all-choice segment through the catch of 7 and return of 24.
`caught` includes the empty store before main returns. `exactRest` and
`nonempty` establish the sole remaining entry and reachability.

`atEntry` and `afterWrite` check duplicate scheduling and premature
scalar deletion against the active memory. `wrongHistory` and
`earlyRelease` reject the extra entry and premature tombstones.
`escaping` inserts a second throw on the real continuation as a
counterfactual control. It terminates immediately. The imported body
does not throw again, and the control makes no reclamation claim.

## Reproduce

Use Bash from the repository root with the project's installed Lean
packages and prepared Theseus objects. Set `mode` to the directory with
`CompositionMode.olean`, `helpers` to the one containing
`tests/framework/KernelDeps.olean`, and `out` to an unused absolute path.
The imported helper modules are prerequisites. Only these new modules
are compiled and replayed.

```bash
set -eu
mkdir "$out"
export LEAN_NUM_THREADS=1
src=tests/framework/lifetime
export LEAN_PATH="$out:$PWD/.lake/packages/Qq/.lake/build/lib/lean:$PWD/.lake/packages/batteries/.lake/build/lib/lean:$PWD/.lake/packages/iris/Iris/.lake/build/lib/lean:$PWD/.lake/build/lib/lean:$(lean --print-prefix)/lib/lean:$mode"
mods=(ActiveCut ActiveCutResume ActiveCutEnd ActiveCutControls ActiveCutAudit)
for m in "${mods[@]}"; do
  if [ "$m" = ActiveCutAudit ]; then export LEAN_PATH="$LEAN_PATH:$helpers"; fi
  lean -j1 -DElab.async=false -R "$src" -o "$out/$m.olean" "$src/$m.lean"
done
leanchecker -v "${mods[@]}"
```

The audit checks four dependency sets and prints 31 assumption reports.
The scope is this imported failure and its explicit cuts. Only the write
has the additional arbitrary logical frame theorem.
