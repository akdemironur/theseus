# Calling a verified function with an empty array

With `size == 0` a caller of `count_equal` or `lower_bound` may pass
`nullptr`. The result is zero. The caller still pays for the parameter
and local slots. Put the following in a module after the original
[contracts](Observe.lean) and [search proof](Cut.lean).

```lean
import Theseus.Framework.EmptyMode
import Observe
import Cut

cpp_allow_empty IndependentCount as countEqual
cpp_allow_empty IndependentCut as lowerBound
```

Use `countEqual.call` or `lowerBound.call` in a client. The
[query statements](EmptyChecks.lean) show the original parameter order,
signed return bounds, preserved slice and exact charge of five or six
slots. Search requires sorted data and gives the first index satisfying
the comparison, including duplicates, or the length if none does.
Counting has no ordering premise.

## Two checked paths

[Nullable.call](../../../Theseus/Framework/EmptyCall.lean) requires a
runtime store, an address whose block index is in the table, an owned
slice, the same domain as the underlying contract and enough room
through the last slot. The null block is reserved and unallocated.
Argument expressions must evaluate to the specified values without
changing memory. The rule covers each argument order and the caller's
continuation, history and frame.

* When there are elements, `Range` is required. The original proof
  supplies the postcondition including `Footprint`. Other blocks are
  preserved. Cells in the base block may change under that judgment.
* At zero length no allocation at the address is required.
  `emptyOfBody` starts at the actual invocation for every stack and
  order satisfying `gather`. It derives the parameter scope and uses
  the selected body, proves the guard false via `Run.stopped`,
  and checks either a signed return or void fallthrough. Every
  pre-existing block is identical on return. All temporary slots
  are retired. No read of an absent cell can be assumed.

Both components must agree on program, function, parameter layout,
domain, slot count and postcondition. The [command](../../../Theseus/Framework/EmptyMode.lean)
does not change discovery or rerun its search. A domain excluding
empty arrays would make the new branch vacuous. All 34 public inputs
here admit the empty list. The rule only handles an initial false
guard and the supported straight-line setup and exit.

## Checks and limits

[Concrete paths](EmptyChecks.lean) start with an unallocated null
address. They allow any key and stack suffix. The two query witnesses
use different argument orders. The reordered `uniform` query returns
one. [Uniqueness](EmptyRefute.lean) rules out a count of one, any
different search charge and a default zero for `uniform` by following
two paths to a common live endpoint.

[Controls](EmptyControls.lean) reject an initial subscript, a loop
whose guard admits a first iteration at zero, a wrong result and an
extra slot. The inclusive loop is a valid execution outside this
rule. The correct charge succeeds with the same domain.
[Review](EmptyReview.lean) checks both proof terms, including a dependency
walk that forbids the allocated provider in the empty branch.
[Audit](EmptyAudit.lean) also rejects a swapped provider and the old
proof hidden behind a theorem. The printed axiom lists contain only
`propext`, `Classical.choice` and `Quot.sound`.

## Incremental cost on public inputs

| Addition | Lines | Lexical tokens |
|---|---:|---:|
| Commands only, 15 + 7 + 6 + 6 cases | 34 | 242 |
| Four full application files, including those commands | 125 | 482 |
| Two shared modules | 194 | 2,325 |
| Eight control, projection and review files | 304 | 3,387 |
| [C++ controls](empty_controls.cpp) | 15 | 73 |
| [Generated translation](EmptyInput.lean) | 136 | 1,431 |

The [original inventory](README.md) plus the optional commands totals
179 command lines and 2,223 tokens. There are no new application hints,
lemmas or proof bodies. The four application objects occupy 1,613,768
bytes including metadata on this build. No separate Lean proof text
is emitted by this command. These are public regressions. No transfer
score changes.

## Focused reproduction

Use Bash from the repository root. Set `base` to the absolute path
of the discovery objects from [verify.sh](verify.sh) with this checkout.
The three cohorts share declaration names, so keep their import
environments separate. The final named checks cover 15 modules.

```bash
set -euo pipefail
src=tests/framework/discovery
cli=$PWD/.lake/build/bin/theseus
test -s "${base:?set the discovery output path}/Cut.olean"
sha256sum -c --quiet "$base/shared.sha256"
out=$(mktemp -d)
mkdir -p "$out/Theseus/Framework"
for item in "$base"/Theseus/*; do
  [[ ${item##*/} == Framework ]] || ln -s "$item" "$out/Theseus/"
done
for item in "$base"/Theseus/Framework/*; do
  [[ ${item##*/} == Empty* ]] || ln -s "$item" "$out/Theseus/Framework/"
done
unset THESEUS_PROJECT LEAN_SRC_PATH
pk=$PWD/.lake/packages
export LEAN_NUM_THREADS=1 LEAN_ABORT_ON_PANIC=1 CLANGXX=clang++-22
export LEAN_PATH="$out:$base:$pk/Qq/.lake/build/lib/lean:$pk/batteries/.lake/build/lib/lean:$pk/iris/Iris/.lake/build/lib/lean:$PWD/.lake/build/lib/lean:$(lean --print-prefix)/lib/lean"
(cd "$src" && "$cli" import empty_controls.cpp EmptyInput.lean --name EmptyControls.program)
build_empty() {
  lean -j1 -DElab.async=false -R "$1" -o "$out/$2.olean" "$1/$2.lean"
}
for m in Theseus/Framework/{EmptyCall,EmptyMode}; do build_empty . "$m"; done
main=(EmptyExtensions EmptyChecks EmptyRefute EmptyInput EmptyControls EmptyReview EmptyAudit)
for m in "${main[@]}"; do build_empty "$src" "$m"; done
leanchecker -v Theseus.Framework.{EmptyCall,EmptyMode} "${main[@]}"
for m in EmptyFirst EmptySecond EmptyThird; do
  build_empty "$src" "$m"
  build_empty "$src" "${m}Audit"
  leanchecker -v "$m" "${m}Audit"
done
```
