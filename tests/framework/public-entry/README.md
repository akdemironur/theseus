# Check a caller before importing its providers

[PublicEntry](../../../Theseus/Framework/PublicEntry.lean) describes the
initial machine state for a standalone integer main. It includes the
actual block, the return continuation and the empty value stack and
memory. Two such entries for one program must have the same body.
The [Award caller](AwardOpen.lean) uses the ordinary scalar planner.
The [stack caller](StackOpen.lean) uses the finite operation table.

```lean
open scoped Theseus.Framework.PublicEntry in
theorem caller {p : Program} (entry : PublicEntry p body) (spec : Library.Tutorial.Spec p) :
    VerifiedMain p (· = 42) (fun _ => False) := by
  cpp_client
```

The scoped `cpp_main` rule consumes a local entry proof. It applies
`PublicEntry.begin`, which reduces the verification problem to
`Source.Main` on the same statement list. Outside the scope the existing
rules remain in effect. Both callers use a generated `body` declaration.
The shared emitter accepts one standalone integer main with no parameters
and a block body. Its output is a proposal. At [Award installation](AwardInstall.lean)
the actual initial state has to match by reflexivity. The [stack installation](StackInstall.lean)
also checks exact header coverage, a unique main, provider laws, legal
sequences and ownership. No provider code, private operation rules or
handwritten copy of a C++ block occurs in either open caller.

[BoundaryControls](BoundaryControls.lean) proves that one initial state
cannot supply both blocks, using their different lengths. It also checks
that entry evidence for a different program cannot close either caller.
[BoundaryAudit](BoundaryAudit.lean) checks transitive import visibility,
declaration coverage, registrations and the dependencies of both callers,
installations and [outcome proofs](EntryResults.lean). Independent witnesses
supply the reverse implications. The results are exactly 42 and 20120111.

## Focused check

Use the pinned Lean toolchain from the repository root. Build the new
entry module with `lake build Theseus.Framework.PublicEntry`. Keep the
ordinary scalar client framework, `Theseus.Applications.Award`, tutorial
program, contract, witness and finite client dependencies available in the
project build. Supply the [stack directories](../finite-open/README.md)
as `stack` and the root containing the four audit helpers as `helpers`.
The script uses `model`, `header`, `program`, `provider`, `witness` and
only `EntryLink.olean` from `link`. Choose a new external directory `out`.

```bash
bash tests/framework/public-entry/check.sh "$stack" "$helpers" "$out"
```

The build uses a single worker. It derives a restricted module path from
the public imports. In this development check it exposed 133 project
modules and the stack model. Both candidate blocks are available to the
open stage. Each client may import only its own block. The full program
and provider modules are available at installation. The audit prints
nine assumption reports. The final named replay checks ten modules,
including the common rule, both projections and both installations.

This is a public application of the shared rule. The earlier
[open stack prices](../../../verification/deterministic/finite-cost/open.md)
include a different scoped helper and do not price these files. A [matched comparison](../stack-entry/README.md)
now prices the public stack with an automatic outcome and inspects all
live calls through installation.
The current check uses already built dependencies and proves no claim
about an unseen library or first-attempt automation.
