# External verification commands

For a native CLI using `compile_commands.json`, function contracts without
`main` and interactive repair, see [the terminal workflow](Terminal.md).

`scripts/theseus-verify` checks an external application with one linked header,
one translation unit and a single normal integer result. It uses the repository's
Lean toolchain, built packages, native importer and Bash. The application directory
needs no Lake setup or Python interpreter. Build the pinned checkout first with
`lake build theseus Theseus.Framework Theseus.Framework.VCMode Theseus.Library.Execution Theseus.Logic`.
See [the protocol](FrameworkProtocol.md) for pins, budgets and class definitions.

For a complete [external project](Tutorial.md) with a loop and a custom
predicate, run `bash examples/tutorial/check.sh "$PWD"` from the checkout.
It creates a fresh application directory and checks both callers.

## Inputs

Four files give the proof interface. The table links to the existing award
development case. The declarations use namespace `App` and open `Theseus` and
`Theseus.Logic`. Here `z` stands for the integer specified on the command line.

| File | Required declaration | Allowed project dependencies |
| --- | --- | --- |
| [Contract.lean](../tests/framework/driver/Contract.lean) | `Spec (p : Program) : Prop` | No other application files |
| [Body.lean](../tests/framework/driver/Body.lean) | `implementation {p : Program} (link : Header.Linked library p) : Spec p` | `Contract`, `AppLibrary` |
| [Client.lean](../tests/framework/driver/Client.lean) | `caller (spec : Spec program) : VerifiedMain program (· = z) (fun _ => False)` | `Contract`, `AppProgram` |
| [Witness.lean](../tests/framework/driver/Witness.lean) | `witness : OutcomeOf program (.normal z)` | `AppProgram` |

The files can import the public verification rules they use. Place the mathematical
model, common contracts and public laws in `Contract`. Keep the representation,
provider proofs and any internal lemmas in `Body`. Public predicates can be
parameters of a bundled contract. Keep execution, exploration and reachability
witnesses out of the implementation and open caller proofs. See [conditions and
loop annotations](Conditions.md). This command checks evidence, independently
of the amount of manual proof work. The separate measurement protocol classifies
automatic and assisted proofs.

## Commands

From the root of the checkout, the existing development example runs in a new
directory using the following commands.

```sh
repo="$PWD"
verify="$repo/scripts/theseus-verify"
project=$(mktemp -d)
cd "$project"
cp "$repo/examples/library/award.hpp" "$repo/examples/library/points.cpp" .
cp "$repo/tests/framework/driver/"*.lean .
"$verify" import award.hpp points.cpp
"$verify" award.hpp points.cpp 42
"$verify" report award.hpp points.cpp 42
```

Use paths supported by the native importer. Clang dependency paths with
whitespace or Makefile escapes are currently unsupported. Repeat any
`--include DIR`, `--instantiate SELECTOR` and `--external SYMBOL` options on
every invocation. Includes and selectors apply to both translations. External
symbols apply to the client link.

Only `import` refreshes `AppLibrary.lean` and `AppProgram.lean`. Review changes to
either file before checking again. The default verification command checks exact
freshness, elaborates each unit in a new directory, and constructs a typed link.
It checks the provider against an arbitrary linked translation, instantiates the
open caller, derives `NormalResult` using adequacy and proves the outcome
equivalence using the independent witness. The audit follows types and proof
bodies, including opaque declarations and generated constructors. It checks
declaration origins, module isolation, the three permitted axioms and selected
required and forbidden dependencies. Lean's `leanchecker` then replays all eight
new units against their imports. The command compares the input files and
rechecks native freshness before reporting success. Any failed stage, timeout,
unresolved proof or missing evidence fails the command.

## Inspecting outstanding goals

```sh
"$verify" interactive Client award.hpp points.cpp
"$verify" report --unit Client award.hpp points.cpp
```

Interactive mode shows ordinary Lean diagnostics for one unit and its
prerequisites. A focused report also works before the body and witness are
available. These two focused commands do not certify the whole application.
The available units are `Body`, `Client`, `Witness` and `Contract`.

A full report runs the verification pipeline quietly. Standard output contains
one JSON object per final Lean unsolved-goal diagnostic. Each object has the
module, Lean position, complete goal text and an optional source report. To
attach that report, finish an incomplete proof with `cpp_report` from
`Theseus.Framework.VCMode`. A marker followed by a successful repair produces
no residual row. Exit status 2 signals unresolved goals in report mode. Hard
errors go to standard error and return failure. A successful report prints
nothing. A unit with unresolved prerequisites can suspend all dependent checks.

Verification uses one Lean worker, a default 25 million heartbeats per command
and 240 seconds per import, elaboration or replay stage. Build products stay
private to a run. As with Lake, only run Lean code and build tools you trust.
This is an evidence checker with a fixed file interface. It does not isolate
arbitrary metaprograms or classify proof novelty. Concurrency, multiple headers
as separately proved units, exceptional top-level outcomes and arbitrary
postcondition families remain available through the direct Lean interfaces.
