# The projected client with OwnerCell included first

[ReverseOpen](ReverseOpen.lean) applies the existing [decoder](../DerivedShape.lean)
to the selected BA entry. The public constructor input stays in the form
`Combined.Declare`. The user supplies a contract, a choice of installed
operations and the witness fuel. The command reads the update count,
initial value, slot budget and destructor order from the projection.
The two declaration statements must match the public constructor
contract. Changing the identifiers or payload may break this match.

[ReverseLink](ReverseLink.lean) uses the ordinary installer. The two
orders preserve the entry function and change which operation needs
a transport proof.

| Observation | A then B | B then A |
|---|---|---|
| Advance, destructor positions | 1, 15 | 6, 1 |
| Transported operation | B destruction | A advance |
| First slot empty | reflexivity | `Combined.Install.zeroBA` |
| Constructor | `declareAB` via [conversion](../../../../verification/deterministic/pair/bridge.md) | `declareBA` directly |
| Result, slot count, entry order | 7, 19, 11 then 6 | 7, 19, 11 then 6 |

[Controls](ReverseControls.lean) inspect all nine explicit arguments.
Changing just the operation bundle, lifetime, stability, ownership
operations, active permission, destructor or constructor to its AB
counterpart must produce a kernel application type error at the changed
argument. Each replacement typechecks on its own. The two equality
premises are inspected at installation and excluded from these mutations.

[Results](ReverseResults.lean) checks eight endpoints at independently
stated types. The universal proof uses the installed operations, including
`Transported.advance` and `Transport.method`. The independent
`Reachable.walkBA` supplies the reverse implication and refutes reversal
of the destructor entries. No earlier AB consumer enters these modules.

[Orders](ReverseOrders.lean) compares the complete projections and
proves both open contract presentations definitionally equal at each
selected program. Its `installations` result retains the 19-slot
continuation with reclamation in each program. `observations` equates
sets of terminating words and outcomes from the respective initial states
under `.all`. For example, the AB to BA direction combines the universal
AB proof and BA witness. The audit excludes both the AB witness and the
BA universal proof in that direction. No equivalence of intermediate
states, step counts or arbitrary contexts follows.

## Focused reproduction

Start with the installed Both build `P`, the directory `D` containing
[DerivedShape and DerivedCombined](../README.md), and `B` containing
[the verified AB bridge](../../../../verification/deterministic/pair/bridge.md).
Use direct absolute paths with the project toolchain. In Bash from the
repository root, choose an unused external path `O`.

~~~bash
set -eu
unset LEAN_PATH LEAN_SRC_PATH THESEUS_PROJECT
export LEAN_NUM_THREADS=1
src=tests/framework/derived/reverse
mkdir "$O"
export LEAN_PATH="$O:$D:$P/proofs:$P/native:$(lake env printenv LEAN_PATH)"
for name in ReverseOpen ReverseLink ReverseControls ReverseResults ReverseOrders; do
  if [ "$name" = ReverseResults ]; then export LEAN_PATH="$LEAN_PATH:$P/witness"; fi
  if [ "$name" = ReverseOrders ]; then export LEAN_PATH="$O:$B:${LEAN_PATH#*:}"; fi
  lean -j1 -DElab.async=false -R "$src" -o "$O/$name.olean" "$src/$name.lean"
done
leanchecker -v ReverseOpen ReverseLink ReverseControls ReverseResults ReverseOrders
~~~

The five development checks took 4.16, 1.16, 1.58, 8.16 and 4.39 seconds.
Named replay took 7.25 seconds. All 17 assumption reports list only
`propext`, `Classical.choice` and `Quot.sound`. The first open attempt
omitted a scoped notation import. The seven controls were tightened to
require the exact argument of the type error.

The [source counter](../../../../scripts/framework_measure.py) charges
293 and 97 tokens for the open and link files, then 498, 1,026 and 689
for controls, results and comparison. These counts exclude imported
code, including the public constructor statement and sequence rules.
This is a development comparison on installed translations. It adds no
independent trial to the five invocation jobs.
