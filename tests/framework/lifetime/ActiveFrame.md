# Carrying the exception ticket across both writes

[ActiveCut](ActiveCut.md) follows the imported body failure into an
active destructor. [ActiveFrame](ActiveFrame.lean) composes the proof
of its first write with the entire outstanding cleanup through propagation.
The protected scope suffix contains all three caller scopes. The protected
block is the exception object at 8. The borrowed cell at 1 changes from
5 to 8 to 31, with its original generation intact.

The two `Fragment` proofs take an arbitrary assertion `F`. The second
uses `Keeps.step` on all ten input slots. Either a slot is the target of
the write, it is unchanged, or no live integer ticket can refer to it.
This last case matters for the parent and the two members. Their changes
still require the separate lifetime proofs in [ActiveCutControls](ActiveCutControls.lean).
The scalar argument permits no change to a live integer behind another
ticket.

[handoff](ActiveFrameMain.lean) starts from the empty world, follows
the adopted and entered events, issues two distinct tickets and frames
the exception ticket through both writes. An arbitrary continuation sees
both permissions and the raised exception on the original stack. At this
point only the outer destructor has entered since the active cut.
`verified` consumes this result in the actual handler and proves
`VerifiedMain` for 24. `histories` and `results` separately characterize
all terminating paths and establish existence.

[checked](ActiveFrameRead.lean) reads both permissions against the same
world at propagation and records 31 and 7 with the completed history.
Its starting observation word is arbitrary. Keeping the earlier 8 in
that world is impossible. Removing the exception block contradicts
`Retained` even if all the destructor entries are correct. No live
exception ticket is asserted after the catch.

## Focused reproduction

Use the existing active cut objects plus `CompositionMode`, the installed
project and `tests.framework.AuditModules` with `KernelDeps`. From the
repository root in Bash set `cuts`, `mode` and `helpers` to their module
roots. Select an unused external directory `out`.

~~~bash
set -eu
unset LEAN_PATH LEAN_SRC_PATH THESEUS_PROJECT
mkdir "$out"
export LEAN_NUM_THREADS=1
export LEAN_PATH="$out:$cuts:$(lake env printenv LEAN_PATH):$mode:$helpers"
src=tests/framework/lifetime
mods=(ActiveFrame ActiveFrameMain ActiveFrameRead ActiveFrameAudit)
for name in "${mods[@]}"; do
  lean -j1 -DElab.async=false -R "$src" -o "$out/$name.olean" "$src/$name.lean"
done
leanchecker -v "${mods[@]}"
~~~

The modules took 11.45, 0.72, 0.52 and 2.96 seconds in development.
The [audit](ActiveFrameAudit.lean) checked the two permission updates,
frame and composition, ruled out the earlier complete certificates and
inspected 15 assumption lists. Named replay took 9.15 seconds.
The physical cuts are specific to this failure path.
