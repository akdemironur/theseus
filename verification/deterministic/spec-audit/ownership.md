# Checking transfer and eventual disposal

The public [UniqueInt caller](../../../examples/library/unique_a.cpp)
allocates a single integer, moves ownership, checks the old handle and reads
the new one. Two different observations matter. At the return of
[`other.release()`](../../../examples/library/unique_int.hpp) the allocation
must still be live. At program exit the last live inventory must be empty.

## The method call

[OwnedRelease](../../../tests/framework/specification/owned/OwnedRelease.lean)
proves `TransferCheck.Custody.checked` from the public `Release p V` contract
alone. It accepts every valid site and holding, including null, under
the original ordinary continuation and room for two private slots.
`report` retains the complete `released` postcondition. In particular it
returns the pointer, the empty handle and the original asset, with no
rollback events. The indexed invocation preserves the caller frame.

The added predicate `Preserved` proves that the invocation has the same
dynamic allocation tokens on entry and return. The permitted field write
changes only cells, every new slot is retired and the pointee's entire
block stays unchanged. This is a comparison of endpoints. The separate
whole-program proof below checks each transition. `original` recovers
the prior invocation rule. `noDisposal` excludes an already deleted
non-null target and `noSecondOwner` rejects a second owner carrying
the transferred asset, even with a different claimed value.

[OwnedCall](../../../tests/framework/specification/owned/OwnedCall.lean)
applies the rule to a bound expression using a live reference and the
public address law. [OwnedLink](../../../tests/framework/specification/owned/OwnedLink.lean)
installs `Owner.giveUp` with the checked header link. `inMove` uses the
actual call at function index 2, path `[0,0]` in the move constructor,
line 10 column 47. It requires the current lookup of parameter `d2`
and preserves the caller's stack. This rule covers the call in isolation.
The allocation trace alone cannot identify which handle owned the pointer.

## The complete executable

[OwnedCover](../../../tests/framework/specification/owned/OwnedCover.lean)
checks a finite derivation. A live node needs progress and one subtree
for **every** `Step p .all` successor. `successors_complete` proves coverage
at the actual choice arity of that state. Each edge contributes
`AllocationTrace.observe`. Only final states can close a branch.
[OwnedProgram](../../../tests/framework/specification/owned/OwnedProgram.lean)
uses kernel reduction to construct this derivation at height 320.
Any remaining live leaf would fail. Neither the resulting tree type nor
the theorem on arbitrary projections has a depth limit.
[OwnedTotal](../../../tests/framework/specification/owned/OwnedTotal.lean)
proves by tree induction that no infinite execution of this caller exists.

`TransferCheck.allHistories` quantifies over all final outcomes and all
allocation words from the actual initial state. Each result is normal 42.
For some nonzero block the word consists of acquisition of one scalar,
release of that exact token and a boundary with empty inventory.
The boundary observation records the last live store before finalization.

[OwnedCorrect](../../../tests/framework/specification/owned/OwnedCorrect.lean)
connects that result to the original [contract](../../../tests/framework/specification/UniqueContract.lean).

* `projected` starts with an arbitrary final projection, derives the
  history match, observation, permission and actual execution of `done`.
* `correct` proves `Correct source transfer`. `observed` also derives
  permission and the intended observation for any actual legal reply.
  The declared legal set contains exactly the start with credit 42 and
  one slot. The executable proof concerns this fixed program.
* `wrongOwner` rejects a mismatched release token. `stillLive` rejects
  retaining the acquired token at the boundary. `noLeak` rules out the
  weak contract's modeled leak as an actual execution.

[OwnedAudit](../../../tests/framework/specification/owned/OwnedAudit.lean)
checks imports, required proof dependencies and excluded dependencies.
Only this last module imports [UniqueWitness](../../../tests/framework/specification/UniqueWitness.lean).
Its concrete `distinction` combines the weak permission, the new
impossibility result, the independent execution of `done` and violation
of the retention claim. The universal proofs use neither that witness
nor `run`. The method proof and whole-program derivation are independent.
These additional Lean theorems leave the [17 status records](README.md)
and their reader unchanged.

## Focused reproduction

Use a built project with `Theseus.Explore`, `Theseus.Applications.OwnerBasic`
and the framework and UniqueInt imports above. Let `root` be the absolute
[specification output directory](../../../tests/framework/specification/README.md)
with `ownership/{UniqueContract,UniqueWitness}.olean` and
`common/tests/framework/KernelDeps.olean`. Set `out` to an empty absolute
directory. From the repository root use

```sh
set -eu
export LEAN_NUM_THREADS=1
export LEAN_PATH="$out:$root/ownership:$root/common:$(lake env printenv LEAN_PATH)"
src=tests/framework/specification/owned
set -- OwnedCover OwnedProgram OwnedRelease OwnedCorrect OwnedCall OwnedTotal OwnedLink OwnedAudit
for mod in "$@"
do
  lean -j1 -DElab.async=false -R "$src" -o "$out/$mod.olean" \
    "$src/$mod.lean" > "$out/$mod.log"
done
leanchecker -v "$@"
```

The focused check received eight named replay acknowledgements and 28
assumption reports. `legalStart` had none. The other reports used only
`propext`, `Classical.choice` and `Quot.sound`. The prerequisite objects,
including the independent witness, were already installed.
