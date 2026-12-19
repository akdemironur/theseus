# Proving properties of imported source

Build with `lake build`. Import a header using the native command.
The first invocation writes the generated module. The second checks it
without changing the file.

```sh
work=$(mktemp -d)
export LEAN_PATH="$work"
bin=.lake/build/bin/theseus
"$bin" import examples/library/award.hpp "$work/Award.lean" --name Demo.library --library --declarations --write
"$bin" import examples/library/award.hpp "$work/Award.lean" --name Demo.library --library --declarations
lake env lean --root "$work" -o "$work/Award.olean" "$work/Award.lean"
```

Save the following as `$work/Proof.lean` and run
`lake env lean "$work/Proof.lean"`. No registration step or Python is needed.

```lean
import Award
import Theseus.Framework
open Theseus Theseus.Framework Theseus.Logic

def bonus := cpp_select% (select Demo.library_declarations (.free "award") "int (int &)")
#check bonus.found
example : bonus.signature = ⟨[(.int, true)], .int, false, false⟩ := rfl

example {p : Program} (link : Header.Linked Demo.library p) (n : Int)
    (input : Fits n) (bound : Fits ((n+3)*2)) :
    cpp_ref p "award" [n ↦ n+3] returns (n+3)*2 := by
  cpp_verify using link
```

The two integer assumptions bound the input and final computation. The
proof derives the intermediate bound. Try removing `bound`. The pending
write and return checks carry the C++ sites as Lean case names. Start with
`cpp_enter using link` to see the body in the original program. Use
`cpp_step` to apply one statement rule, prove an outstanding premise,
then `cpp_resume`. See [a checked pause](../tests/LogicInterface.lean),
[a two-way branch](../Theseus/Applications/Penalty.lean) and
[the linked rule](../Theseus/Applications/Award.lean).

## What gets checked

* `--declarations` is optional for `--library` and `--link HEADER`. It adds
  an indexed table of the same Clang declaration rows used for the existing
  digest. The imported program, full type spellings, identifiers, locations,
  source bytes, transitive dependencies, compiler options and selector file
  remain subject to the native [header checks](HeaderImport.md).
  The ordinary format is unchanged. Changing mode also requires a refresh.
* `select` handles free functions, methods, constructors and destructors.
  Supply the owner as the modeled qualified record name including any
  specialization. An omitted type must give a unique match. Ambiguities
  report types and ABI keys. A final optional key distinguishes identical
  type spellings. Use `definition` for direct key lookup on any program.
  `layout`, `field` and `Layout.member` establish record, position and
  actual field lookup facts. `Definition.check` verifies the modeled
  signature, including reference flags, synthetic receiver, result,
  nonthrowing and constant-function flags. Source cv qualifiers and
  modeled constant-function flags are distinct.
* Success carries an actual lookup equation. `Definition.link`,
  `Layout.link` and `Member.link` transport these facts under
  `Header.Linked`, with the original bodies and field order intact.
  The label-to-C++ correspondence still relies on Clang and the frontend.
  A handmade table can mislabel a key. It cannot prove an absent lookup
  or establish an implementation contract. Require a fresh native check
  at the source boundary.
* The current `cpp_ref` tactic handles direct signed integer reference
  updates in the existing canonical reference rule, including simple
  conditions, assignment, increment and return. It obtains the ABI key
  from the contract, then unifies the actual translated function with
  the entry rule. Each step applies an existing sound rule to the current
  term. Unresolved goals or an unsupported shape give no proof. The
  selection API covers more constructs than this tactic.

[Selector tests](../tests/framework/Declarations.lean) cover a queue
output reference, an overloaded class in a separate namespace, its
constructor and destructor, and selected template arguments. Run
`python3 tests/framework_import.py` to reproduce generation, shifted
source, shadowing, ambiguity, stale-file and changed-behavior checks.
The changed fixture has a reachable return of 1 which contradicts the
old contract of 26. Its witness proves reachability only.

See also [the source analysis](FrameworkSource.md),
[the frozen comparison](FrameworkProtocol.md),
[the launch inventory](FrameworkInventory.md) and
[the measurement guide](FrameworkMeasurement.md).

## Writing through a reference with arbitrary initial storage

`Write p name n z r` proves a normal update through the reference,
for every live scalar satisfying `HasInt`. It quantifies over continuation,
stack, address, block and caller memory. The return is `r` and the exact
updated store contains `z`. The old value may come from a fill value
or from the cells map. Even storing the same value can change the map.
`Write.spec` turns this result into the original Iris call judgment with
a consumed and restored point at the same address and generation.
The rule requires one write along each path. For a branch with no write,
an unchanged store is a different obligation.

[Increment](../Theseus/Applications/Increment.lean) and
[Prefix](../Theseus/Applications/Prefix.lean) both use a single
`cpp_verify`. The [adapter](../Theseus/Applications/IncrementAdapter.lean)
supplies the launch types `Bump reference` and `Bump p → BumpSpec p`.
The [link](../Theseus/Applications/IncrementLink.lean) holds the original
open caller fixed. It proves `VerifiedMain` with result 82 and excludes
termination through the unexpected-termination exit. None of these proofs
import the old implementations. Only the link imports the caller.
The adapter is application work and the old caller gets no new proof
credit. The exact outcome still needs a separate reachability witness.

Pause with `cpp_enter` to see `WriteBody` at entry. On an assignment,
`cpp_step` generates the expression premises and a `WriteReturn` goal
for the remaining statements, whose current input is the stored value.
This return rule checks the store claim and the value read by the return
expression without assuming the update occurred at entry. For a prefix
increment inside the return statement the expression performs both
operations. Arithmetic bounds are explicit in both cases. Run
`python3 tests/framework_import.py` for checked native equivalents of the
two programs and two failing claims. Run `python3 tests/framework_audit.py`
for controls that hide a previous implementation in an opaque declaration,
a private theorem type or an unused import.
