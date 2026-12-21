# Relinking a local edit

Use the [package tutorial](../packages/README.md) through verification of
Both. Keep its `work` directory. Choose `edited` as another **new absolute
path**. Run the next step at the Theseus root with the same trusted local
verifier installation. The old output must be the one built locally in
this workflow. Do not supply a downloaded object directory or a cache
from another build.

```bash
set -eu
here=verification/deterministic/edit-package
bash "$here/workflow.sh" all "$work/pair" "$work/check-pair" "$edited"
```

The script also accepts individual `prepare`, `relink` and `controls`
steps in that order. Each step owns new outputs. It never patches the
original examples or overwrites an existing installation.

1. Copy the installed source sets and apply [the operand edit](commute.patch).
   The method still refuses at ten. Addition of one stays within range
   on the other branch. The field access moves to the second operand.
   Recreate A and Both and keep the original B bundle.
2. [Relink](Relink.lean) compares the original claims, input manifests,
   verifier pins, all source digests and the exact four changed paths.
   Public proofs and the generated open client precede providers.
   Import all thirteen units, check readback and require identical native
   text for B and both B clients.
3. Copy only `OwnerDestroy`, `Reset`, `Replace`, `OwnerTransfer` and
   `OwnerProvider` from the prior local proof output. Check their recorded
   object hashes and replay all five against the current dependencies
   before using them. Rebuild the A proofs, the transport from B and every
   current link. The previous A or mixed proofs have no search path here.
   Compile witnesses in their own directory. Check all claims and replay
   the entire application scope.
4. [EditDependency](../../../tests/framework/edited/EditDependency.lean)
   follows direct proof references on a 36-declaration projection from
   the generated safety theorem to A and B. It checks each declaring
   module and rejects missing and extra edges and an incorrect owner.
   [EditAudit](../../../tests/framework/edited/EditAudit.lean) checks
   the current local and shifted proofs separately from the two control
   imports. The incompatible change adds two and exhibits eight.
   It refutes the expected result of seven with the same caller.

The generated caller has an explicit theorem under public contracts.
The same generated file separately defines its execution witness.
The dependency checks exclude that witness from the universal proof.
A disk hash establishes input identity only. As in ordinary local Lean
development, the installation and the previous local build are trusted
inputs. The serial module acknowledgements do not imply independent
kernel submission of every duplicated equation.

## Independent research check

This optional evidence check uses Python and the public sources to
reconstruct the precise patch, declarations, native changes, roles,
timings, proofs of origin and replay coverage. Only this exact operand
edit qualifies. The Lean driver validates the changed file set and
requires proofs of the new result, so other modifications to those
files must also pass this separate comparison for an experiment.

```bash
python3 -I -B verification/deterministic/package-audit/relink.py \
  "$work/pair" "$work/check-pair" "$edited/installed" "$edited/work" \
  --portable "$edited/source" > "$edited/evidence.json"
```

The initial development sequence used the same preparation and relink
commands separately with a precompiled driver, followed by the script's
`controls` step. The source edit affected seven translations. All 24
claims passed and the final checker acknowledged 84 modules. The five
omitted elaborations took 13,385 ms in the earlier build. The extra
five-module replay took 6,268 ms in the edited build. These intervals
exclude other costs, including dependency checks, and do not establish
a net benefit. This is whole-module reuse. For the separate proof of
reuse *inside* a changed parent see [the receipt checks](../pair/receipts.md).
