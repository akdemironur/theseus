# Exact outcomes from a public link and a witness

[StackOutcome](StackOutcome.lean) proves `BitStack.classified` for **every**
outcome using `cpp_finite_outcome linked with witness`. The
[generic rule](../../../Theseus/Framework/FiniteOutcome.lean) takes
`VerifiedMain` and a reachable normal outcome of the same program.
The macro projects safety from [the certificate](../finite/StackLink.lean).
Safety excludes other outcomes. [The witness](../finite/StackWitness.lean)
establishes existence. Together they characterize `OutcomeOf program o`
as `o = .normal answer`, with `answer` supplied by the model.

[Controls](StackOutcomeControls.lean) reject an open caller in either
argument position, the header as the executable and an answer increased
by one. [The audit](StackOutcomeAudit.lean) checks both successful terms
for the actual projection, program, answer and witness. It blocks the
old control modules, both earlier `exactResult` proofs and application
providers. The generic machinery must have no `BitStack` dependencies.

## Reproduce only the four new modules

From the project root set `prior` to the absolute directory of existing
[finite example](../finite/README.md) objects. Use the project's pinned
Lean and installed dependencies. The temporary search root needs the
other `Theseus` objects beside the new module. An empty package directory
shadowed them on the initial import attempt. The following links leave
the project build and earlier objects unchanged.

```bash
set -eu
unset LEAN_PATH LEAN_SRC_PATH
out=$(mktemp -d)
src=tests/framework/finite-automatic
while read -r _ file; do
  case "$file" in
    Theseus/*.lean)
      obj=${file%.lean}.olean
      mkdir -p "$out/$(dirname "$obj")"
      ln -s "$PWD/.lake/build/lib/lean/$obj" "$out/$obj" ;;
  esac
done < verification/deterministic/finite-cost/inputs.sha256
mkdir -p "$out/tests/framework"
for name in StackModel StackHeader StackProgram StackProvider StackClient StackLink StackWitness \
            tests/framework/KernelDeps tests/framework/AuditModules; do
  ln -s "$prior/$name.olean" "$out/$name.olean"
done
export LEAN_NUM_THREADS=1
export LEAN_PATH="$out:$(lake env printenv LEAN_PATH)"
law=Theseus/Framework/FiniteOutcome
lean -j1 -DElab.async=false -R . -o "$out/$law.olean" "$law.lean"
set -- StackOutcome StackOutcomeControls StackOutcomeAudit
for name do
  lean -j1 -DElab.async=false -R "$src" -o "$out/$name.olean" "$src/$name.lean"
done
leanchecker -v Theseus.Framework.FiniteOutcome "$@"
```

The focused run produced three standard axiom reports and four replay
acknowledgements. The [static price convention](../../../verification/deterministic/finite-cost/README.md)
charges the new site 20 statement and 4 invocation tokens, plus 16 setup.
The old handwritten application also costs 24 authored tokens. The new
generic rule adds 58 statement, 19 proof and 37 macro tokens, plus 20
setup. Counting it fully raises the positive development total with
the finite engine from 5,795 to 5,933 authored tokens. The added control
and audit files cost 108 and 565 whole-file tokens separately.

This supplement is separate from the original inventory. The
[phase command](../../../verification/deterministic/development/phases.md)
`finite-outcome` includes the linked translation with header bodies.
[`finite-open`](../finite-open/README.md) restricts the caller to a
projection of the entry. Neither job grants first-attempt, freeze,
transfer or speed credit.
