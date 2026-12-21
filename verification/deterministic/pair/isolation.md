# Independent application imports

The owner binding split moves the header-only and single-client
declarations into `OwnerSingle`. Their names and statements stay fixed.
`OwnerInstall` consumes just that module. `OwnerBindings` imports it
and adds the two mixed bindings for `CombinedMethods` and `OwnerDeps`.
The full owner and combined dependency checks still cover both orders.

[PackageScope](../../../tests/framework/PackageScope.lean) admits only a
declared set of flat application imports, the explicit test auditors
and the named project and tool namespaces. Each claimed local module
must contribute checked declarations. The auditor examines all bodies,
including distinct occurrences of generated equations of equal type.
It checks the four current Theseus label registries for package-local
registrations even if no client used the added rule. The project and
tool namespaces still require separate pinning in the installation
environment.

[AccumulatorPackage](../../../tests/framework/clients/AccumulatorPackage.lean)
covers 19 modules, including the alternative provider. The
[owner audit](../../../tests/framework/clients/OwnerPackage.lean)
covers 18 modules including just B and its two executables.
Both report three shared equation occurrences. [Rejection tests](../../../tests/framework/clients/PackageRejected.lean)
require specific diagnostics for the same extra module first outside the
import list and then on it with an unexpected operation registration.

## Development commands

Build the [accumulator](accumulator.md) and [owner](owner.md) examples
and keep their outputs as `acc` and `owner`. Keep `ref`, `proofs` and
`reuse` as in those instructions. Give `d` an unused absolute path.
Use Bash at the project root with the existing framework dependencies.

```bash
set -eu
export LEAN_NUM_THREADS=1
mkdir -p "$d/tests/framework" "$d/b" "$d/a" "$d/negative"
export LEAN_PATH="$d"
for m in KernelDeps AuditModules AuditParts PackageScope; do
  f=tests/framework/$m
  lake env lean -j1 -R . -o "$d/$f.olean" "$f.lean"
done
src=tests/framework/clients
check_one() {
  lake env lean -j1 -R "$src" -o "$d/$1/$2.olean" "$src/$2.lean"
}
export LEAN_PATH="$d:$d/a:$acc/public:$acc/native:$acc/providers"
check_one a AccumulatorPackage
lake env leanchecker -v AccumulatorPackage
cp "$ref"/oleans/{B,ClientRecoverB,ClientTransferB}.olean "$d/b/"
cp "$proofs/objects/OwnerDestroy.olean" "$d/b/"
cp "$reuse"/objects/{Replace,Reset}.olean "$d/b/"
cp "$owner"/{OwnerProvider,OwnerTransfer}.olean "$d/b/"
export LEAN_PATH="$d:$d/b:$owner/public:$owner/reach"
set -- OwnerSingle OwnerInstall OwnerComplete OwnerSafety OwnerResults OwnerPackage
for m do check_one b "$m"; done
lake env leanchecker -v tests.framework.PackageScope "$@"
export LEAN_PATH="$d:$d/negative"
for m in PackageRogue PackageRejected; do check_one negative "$m"; done
lake env leanchecker -v PackageRogue PackageRejected
```

These commands use the existing compiled dependencies to test the new
import boundary. The isolated source distribution uses a separate gate.
