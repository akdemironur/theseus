# The finite stack with a program-parametric caller

[OpenClient](OpenClient.lean) proves `VerifiedMain p (· = answer) (fun _ => False)`
for **any** program that starts with the public entry block and provides
`Interface api p`. The expected answer is 20,120,111. This client has
no implementation bodies. [OpenProvider](OpenProvider.lean) sees the
six header definitions and [model](OpenModel.lean), with no main,
caller or expected answer. Its method proof is unchanged.

[ProjectEntry](ProjectEntry.lean) reads the actual linked translation
of [client.cpp](../finite/client.cpp) in its own process and writes
one `Stmt` declaration. [ParametricClient](ParametricClient.lean)
uses a scoped rule for `cpp_main` to pass the entry equation to
`Source.Main.begin`. Selection of calls, execution of the model and
checking of the return expression use the original finite client tactic.

[EntryLink](EntryLink.lean) demands exactly the imported header functions
followed by a single ordinary, potentially throwing integer main with no
parameters. It compares the actual initial state, including the entry
statement, empty memory and stack and return continuation. These Lean
equalities bind even a separately supplied entry to the real program.
[OpenLink](OpenLink.lean) retains the full `Certified` judgment, including
the operation table, legal finite sequences with initialization and
release, caller frame, safety and main proof. [OpenOutcome](OpenOutcome.lean)
adds the reverse implication with [an independent witness](OpenWitness.lean).

[OpenAudit](OpenAudit.lean) checks available imports, registrations, proof
dependencies and raw declaration occurrences. It inspects the actual
entry, library and client arguments of `Certified.project`. Its 19
assumption reports use only the project's allowed axioms.
[OpenClientControls](OpenClientControls.lean) rejects a different entry
before linking. [OpenControls](OpenControls.lean) rejects a duplicate main
even when dispatch is unchanged, an omitted function, an empty body, an
incorrect response order, malformed encodings and missing operations.

## Focused use with prepared imports

Use the [original two native translations](../finite/README.md) and
their Lean objects, the eight installed finite framework modules including
`FiniteOutcome`, and the [package audit helpers](../PackageScope.lean).
Set `native` to the directory holding `StackHeader.olean` and
`StackProgram.olean`. Set `helpers` to a module root containing only
`tests/framework/{KernelDeps,AuditModules,AuditParts,PackageScope}.olean`.
Use Bash from the repository root and an unused external directory `out`.
The following commands need the installed toolchain and no Python.

~~~bash
set -euo pipefail
unset LEAN_PATH LEAN_SRC_PATH THESEUS_PROJECT
export LEAN_NUM_THREADS=1
base=$(lake env printenv LEAN_PATH)
s=tests/framework/finite-open
mkdir "$out"
mkdir "$out"/{header,program,model,public,client,provider,witness,link}
cp "$native/StackHeader.olean" "$out/header/"
cp "$native/StackProgram.olean" "$out/program/"
compile_module() {
  LEAN_PATH="$1" lean -j1 -DElab.async=false -R "$2" -o "$out/$3/$4.olean" "$2/$4.lean"
}
LEAN_PATH="$out/program:$base" lean -j1 --run "$s/ProjectEntry.lean" > "$out/public/OpenEntry.lean"
compile_module "$base" "$out/public" public OpenEntry
compile_module "$base" "$s" model OpenModel
client="$out/client:$out/public:$out/model"
for m in ParametricClient OpenClient OpenClientControls; do
  compile_module "$client:$base" "$s" client "$m"
done
compile_module "$out/model:$out/header:$base" "$s" provider OpenProvider
compile_module "$out/program:$base" "$s" witness OpenWitness
compile_module "$base" "$s" link EntryLink
link="$out/link:$out/program:$client:$out/header:$out/provider:$base"
compile_module "$link" "$s" link OpenLink
compile_module "$out/program:$base" "$s" link ProjectEntry
export LEAN_PATH="$out/witness:$helpers:$link"
for m in OpenOutcome OpenControls OpenAudit; do
  compile_module "$LEAN_PATH" "$s" link "$m"
done
leanchecker -v OpenEntry OpenModel ParametricClient OpenClient OpenClientControls \
  OpenProvider OpenWitness EntryLink OpenLink OpenOutcome OpenControls OpenAudit ProjectEntry
compile_module "$LEAN_PATH" "$s" link EntryAudit
leanchecker -v EntryAudit
~~~

In this development observation the caller took 20.13 s, the provider
7.94 s, the link 0.50 s and the audit 4.04 s. Named replay acknowledged
13 modules in 18.30 s. [EntryAudit](EntryAudit.lean) then imported the
entry emitter downstream, checking the emitted result and errors for a
missing or duplicate main and for an incorrect return type. Its four
assumption reports took 1.18 s and named replay took 1.51 s.
The [source comparison](../../../verification/deterministic/finite-cost/open.md)
charges the projection and scoped rule. The earlier caller needed a
retirement lemma during development. These results establish no
unassisted first-attempt score or transfer claim.
