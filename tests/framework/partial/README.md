# A consuming traversal with a paid early stop

The public header extends the IntList example with `more() const` and
`drain_until(const int&)`. It is a separate translation unit. The
original example and its imported definitions stay unchanged.

## Focused development replay

Run from the worktree root with the native importer, the project
dependencies and `Theseus.Framework.JointLoop` already built there.
The native check below reads the tracked import. For deliberate
regeneration add `--write` to the same command once and then run the
read-only command.

```sh
set -eu
src=tests/framework/partial
.lake/build/bin/theseus import "$src/list.hpp" "$src/Library.lean" \
  --name Theseus.Tests.JointPartial.program --library --declarations

objects=$(mktemp -d)
mkdir -p "$objects/$src"
export LEAN_NUM_THREADS=1
export LEAN_PATH="$objects"
for module in tests/framework/JointLoop tests/framework/JointDrain \
    "$src/Library" "$src/Local" \
    "$src/Model" "$src/Check" "$src/Witness" "$src/Controls"
do
  lake env lean -j1 -o "$objects/$module.olean" "$module.lean"
done
lake env leanchecker -v Theseus.Framework.JointLoop \
  tests.framework.JointLoop tests.framework.JointDrain \
  tests.framework.partial.Library tests.framework.partial.Local \
  tests.framework.partial.Model tests.framework.partial.Check \
  tests.framework.partial.Witness tests.framework.partial.Controls
```

The dependency on `JointDrain` provides a fixed-size public store and the
single-node deletion and exchange laws. All method and expression proofs
for the new traversal use the new import. `Local` checks the receiver
and node fields, the declaration signatures, the loop site, the
short-circuit guard with its nested call, both comparison operand orders
and the body with its pointer local and delete.

## Proof boundary

* `laws` in `Model.lean` under `Theseus.Tests.JointPartial` supplies primitive
  effects and support. The user chooses the mathematical stopping
  relation, suffix answer, disjointness of the borrowed key, list
  representation, footprint and activation. Each `more` call spends
  one slot. The pointer local spends one on a continuing iteration.
  `JointLoop.Model.cost` recurses on the remaining list. The local
  theorem `cost` proves the closed form for comparing it to the public
  allowance.
* `Check.lean` proves `drainUntil` as an indexed `Invocation` in the
  imported program for ordinary continuations. Entry, return, the
  integer loan and the projection of the inferred cleanup to the
  public `Result` are explicit. `Result.kept` compares whole blocks.
  `Result.released` covers every root and both members of each consumed
  node. `Result.locals` covers the spent activation and temporary slots.
* `Witness.Initial.issue` constructs an initial inventory with both
  integer tickets. `Witness.Initial.invoke` returns the unrelated
  generation-2 ticket under the arbitrary caller frame. The three
  `Whole` theorems exhibit a machine segment and an indexed update
  using the same output memory. They start at method invocation with
  a supplied caller state. They do not establish construction from
  the start of an executable.

| Theorem | Payloads | Key | Remaining | Total new slots |
|---|---|---|---|---|
| `partialRun` | 1, 3, 7 | 7 | Original node at root 11 | 6 |
| `completeRun` | 1, 3, 7 | 9 | Empty | 8 |
| `emptyRun` | Empty | 7 | Empty | 2 |

The totals include the receiver slot and the final guard. The reference
binding itself takes no slot. `Controls` establishes an actual rank-one
stop, both legitimate consecutive advances with equal increments,
rejection of crossed ownership proofs at the joint constructor, and
impossibility of the mixed endpoint. It also rejects a lost suffix, an
extra terminal slot, an invalid reference with the same numeric cost,
and an attempted generation-1 claim on the generation-0 survivor.
The last control uses the issued inventory and Iris soundness.

These checks cover the joint proof for the public development case.
Additional comparison arms, linking and independent replay measurements
are separate obligations.
