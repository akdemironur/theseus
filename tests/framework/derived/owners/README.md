# Construct the two owners from the selected entry

Both orders of [combined.cpp](../../../../examples/deterministic/combined.cpp)
satisfy the original open client claim. Each installation proves
`Owner.Client.Complete` for return value 7, exactly 19 slots and the
receiver's destructor entry before the source's. A separate execution
makes each result reachable. [The audit](PairedAudit.lean) proves the
two sets of final observations equal using the universal forward claims
and the independent executions.

## The changed premise

[The earlier projection](../DerivedCombined.lean) read the caller and
its history but still required `Combined.Started`. That predicate fixed
both owner names inside the lookup and support facts. The old declaration
proof also fixed the allocated integer. Now [Provision](PairedPublic.lean)
uses the decoded sites in lookup, support, scopes, retirement and ownership.
A single [constructor proof](PairedProvider.lean) is quantified over both
names, all source locations and every signed payload satisfying `Fits`.
The owners must have distinct names.

* [Selection](PairedBinding.lean) reads the pointer field from the current
  client's declaration table. It gets the explicit formal and both read
  annotations from the selected constructor. `Destination.Constructor.select`
  checks the complete definition, resolved record, field shape, ABI and
  admissibility of the call. The rule makes no inference from parsing alone.
* [Execution](PairedStart.lean) reserves the source root before the new
  allocation, completes its field and retires the activation slots.
  It then reserves and initializes the empty destination. The proof covers
  every order allowed for the one argument, with arbitrary stacks and tails.
* [Storage](PairedFacts.lean) proves the two local lookups, scheduled
  cleanup, earlier-block preservation and account of nine new slots.
  [Issuance](PairedIssue.lean) proves freshness, validity and preservation
  of caller permissions before granting both owners. The existing
  [region rule](../../invoke/PairScope.lean) transfers the value and
  destroys the receivers. The external accumulator stays in the frame.
* [The outer lifetime](OuterLife.lean) constructs the accumulator at
  the decoded name and initial value. [The support map](OuterMap.lean)
  needs both directions between the old and relabeled views. The rule
  takes arbitrary member contents and slot expenditure at cleanup.
  [The implicit destructor](OuterRetire.lean) follows the member address
  under any transposition of the two field identifiers. In AB the map
  is the identity. In BA it is the selected field transposition.
  [Both installations](OuterBinding.lean) use this same theorem.
* [Compatibility](PairedCompatibility.lean) identifies the predicates
  for the two original inputs and recovers each earlier open proposition
  without providers. [Comparison](PairedCompare.lean) alone imports the
  old client proofs to check against the real `Combined.Native.ClientAt`.
  Neither proof can be used by the comparison result. The link uses
  `provideAB` and `provideBA` directly and imports no comparison.

The initial dependency check caught a use of the entire `baChecked`
record in [the BA getter](../../clients/CombinedMethods.lean#L106).
Its header field brought in the old caller body. Proving that header
link directly preserves the getter lookup while removing this dependency.
The link also excludes the old outer lifetime module and fixed plan.
A first compatibility argument used equality of both entries and thereby
depended on the other order. The current proof takes each shape separately.
The audit excludes the other order in each proof closure. Both native
tables remain visible in the imported binding environment.

## Reproduce

Use the pinned Lean environment from the project root. Set `P` to a
current [Both installation](../../../../verification/deterministic/packages/README.md)
with its proof, native and witness directories and `O` to a new absolute
output directory. Compile the binding provider before the final link.
Only the independent audit receives the witness directory.

~~~bash
set -eu
unset LEAN_PATH LEAN_SRC_PATH
export LEAN_NUM_THREADS=1
mkdir "$O"
export LEAN_PATH="$O:$P/proofs:$P/native:$(lake env printenv LEAN_PATH)"
root=tests/framework/derived
compile_pair_module() {
  lean -j1 -DElab.async=false -R "$1" -o "$O/$2.olean" "$1/$2.lean"
}
compile_pair_module "$root" DerivedShape
set -- PairedPublic PairedOpenAB PairedOpenBA PairedCompatibility PairedCompare \
  PairedStart PairedFacts PairedIssue PairedProvider PairedBinding PairedControls \
  OuterMap OuterRetire OuterLife OuterBinding OuterControls PairedLink
for mod in "$@"; do compile_pair_module "$root/owners" "$mod"; done
export LEAN_PATH="$LEAN_PATH:$P/witness"
compile_pair_module "$root/owners" PairedAudit
leanchecker -v "$@" PairedAudit
~~~

In development the native importer wrote and checked both headers and
linked clients. All four translations matched the installed sources.
The changed `CombinedMethods` was compiled locally ahead of the
installed path. Existing `DerivedShape` and external dependencies were
available. The open workers emitted five roles each.
The installers selected nine arguments and emitted four roles each.
The audit matched 14 named endpoints. Focused module replay acknowledged
the five outer modules, revised link and revised audit together. The
11 unchanged local modules were checked in the earlier paired build. All printed assumption lists contain
only `propext`, `Classical.choice` and `Quot.sound`.

## Discriminating controls and costs

[Controls](PairedControls.lean) refute transplanting a stale constructor
formal or record field across orders and prove lookup forces distinct
names. Exchanging the local names invalidates the previous provider term.
The same procedure proves the new declaration fragment. Changing its value
to the maximum signed integer works too. The next integer fails `Fits`.
These mutations concern the constructor fragment only. The two complete
applications use the original imported programs.

[The outer controls](OuterControls.lean) prove that a stale field layout
violates support in the shifted view and that a different name cannot
refer to the installed local. A new name and an incremented initializer
pass the declaration procedure and invalidate the previous lifetime term.

The [project tokenizer](../../../../scripts/framework_measure.py) counts
all 18 new Lean files including setup and controls. Object sizes below
are local serialized module bytes, which can depend on build paths.
The two open scripts and link cost 216 tokens. The public specification
costs 484, the two binding modules cost 703, the seven physical proof
and provider modules cost 7,513 and comparison, compatibility, controls
and audit cost 3,726.

| Module | Lines | Tokens | Object bytes |
|---|---:|---:|---:|
| [OuterBinding](OuterBinding.lean) | 47 | 393 | 322,720 |
| [OuterControls](OuterControls.lean) | 44 | 404 | 115,880 |
| [OuterLife](OuterLife.lean) | 61 | 728 | 102,264 |
| [OuterMap](OuterMap.lean) | 83 | 1,040 | 162,424 |
| [OuterRetire](OuterRetire.lean) | 38 | 511 | 68,016 |
| [Audit](PairedAudit.lean) | 118 | 1,810 | 33,632 |
| [Binding](PairedBinding.lean) | 35 | 310 | 412,840 |
| [Compare](PairedCompare.lean) | 25 | 196 | 10,400 |
| [Compatibility](PairedCompatibility.lean) | 56 | 650 | 113,688 |
| [Controls](PairedControls.lean) | 75 | 666 | 110,144 |
| [Facts](PairedFacts.lean) | 123 | 1,888 | 360,000 |
| [Issue](PairedIssue.lean) | 79 | 1,036 | 239,000 |
| [Link](PairedLink.lean) | 22 | 128 | 23,904 |
| [OpenAB](PairedOpenAB.lean) | 11 | 44 | 128,304 |
| [OpenBA](PairedOpenBA.lean) | 11 | 44 | 128,304 |
| [Provider](PairedProvider.lean) | 37 | 431 | 229,672 |
| [Public](PairedPublic.lean) | 40 | 484 | 50,872 |
| [Start](PairedStart.lean) | 129 | 1,879 | 1,309,144 |
| **Total** | **1,034** | **12,642** | **3,921,208** |

The getter change adds seven tokens in the [existing operation inventory](../../../../verification/deterministic/pair/routes.md).
Existing syntax extraction, method proofs, method-specific rules and
the standalone accumulator's storage lemmas remain prerequisites. The one-field layout, two
constructor shapes, allocation sequence and activation costs are fixed
by those rules. This is a separately charged development route for the
pair. The original [five jobs](../../invoke/README.md) retain their
independent expectations and input classifications.
