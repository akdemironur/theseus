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
