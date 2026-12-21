# Offline source packages

Use [SourcePackage.lean](../../../scripts/SourcePackage.lean) from the
root of a built Theseus checkout with the pinned Lake dependencies, the
native importer, Clang 22 and `sha256sum` available. The public commands
use Lean. No registry, downloaded code or Python step is involved.
Only install and elaborate source that you trust. Lean macros and commands
can run code. The manifest checks consistency, not authorship.

## Create, install and verify

Choose a new absolute path for `work` outside the checkout. Use a shell
with the current toolchain. The following commands do not modify the
examples. Creation can also take a final argument containing a different
source tree with the same relative layout.

```bash
set -eu
unset LEAN_PATH LEAN_SRC_PATH
export LEAN_NUM_THREADS=1 CXX=g++ CLANGXX=clang++-22
mkdir "$work"
recipes=verification/deterministic/packages
source_package() {
  lake env lean -j1 --run scripts/SourcePackage.lean "$@"
}
for name in A B Both; do
  source_package create "$recipes/$name.json" "$work/$name"
done
for name in A B; do
  source_package install "$work/$name" "$work/only-$name"
  source_package verify "$work/only-$name" "$name" "$work/check-$name"
done
for name in A B Both; do
  source_package install "$work/$name" "$work/pair"
done
source_package inspect "$work/pair" Both
source_package verify "$work/pair" Both "$work/check-pair"
```

[A](A.json) packages a checked update, observer, refusal and second
implementation. The two step clients return 4 and the two refusal
clients return 10. [B](B.json) packages transfer and recovery, with
exact histories and outcomes of 12 and 18. [Both](Both.json) imports
both at version 1. It fixes the two header search orders, the same
client source and the open [one-command proof](../../../tests/framework/invoke/Combined.lean).
The ordinary proof covers both orders. The generated caller uses A then
B. The linked result is 7, with two destructor entries in order and 19
slots. See [the original links](../pair/combined.md).

`select PROJECT NAME OUT` stops after public compilation, native imports
and selection. It issues no verification result. To inspect the proof
boundary, read `logs/tests.framework.invoke.AuditCombined/stdout` for the
eight independent endpoint comparisons, `logs/PackageAudit/stdout` for
assumptions and duplicated theorem occurrences, and `logs/replay/stdout`
for the exact module list. Verification writes `verified.json` last.

## What is checked

* The bundle contains `bundle.json` and the complete `src` list. Pins
  cover the toolchain file, Lake configuration and manifest, the driver,
  frontend entry points, declaration data and project audit helpers.
  Each package declares its own exports, module names, source roots,
  translation inputs in include order, root theorems and controls.
* Installation validates the existing set and its dependency closure.
  Identical installations are idempotent. Changed names, overlapping
  exports, mismatched dependencies, missing inputs, unexpected files,
  symbolic links inside the bundle and stale bytes are errors. Use a
  new destination for a changed source set. Interrupted directories are
  not accepted as completed bundles.
* Public modules compile before application translations. Each native
  unit passes a write and a read-only importer call. The driver compares
  the ordered transitive input hashes and compiles the resulting program
  and declaration table. Selectors and the generated open client compile
  before local providers and their links. The generated command derives
  a separate witness, excluded by the caller dependency audit. The
  ordinary witness modules see just the translations, earlier witnesses
  and the pinned Lake imports. Results can combine the two kinds of proof.
* The audit checks package membership, the four public label registries,
  claimed theorem origins and types of declarations, and the allowed
  assumptions reached through application declarations. Domain-specific
  modules separately check meanings, dependency exclusions, bindings,
  negative statements and observations. `leanchecker -v` must acknowledge
  every module exactly once. An acknowledgement alone cannot distinguish
  duplicate declarations. See the [occurrence experiment](../occurrences/README.md).
* Source bundles contain no application objects. The CLI, standard
  toolchain and Theseus installation remain local prerequisites. The
  native translation and modeling boundary is the same as in the
  [pair example](../pair/README.md). A pin does not establish validity
  of any binary. Use a trusted build of the verifier and the independent
  [evidence reader](../package-audit/README.md) for measurements.

## Installation controls

```bash
mkdir "$work/tool"
lake env lean -j1 -R scripts -o "$work/tool/SourcePackage.olean" scripts/SourcePackage.lean
PACKAGE_CONTROLS="$work/controls" LEAN_PATH="$work/tool" \
  lake env lean -j1 -R . tests/framework/packages/Controls.lean
```

[Controls](../../../tests/framework/packages/Controls.lean) checks one
idempotent installation, eleven specific errors, and the final dependency
order. The [registration controls](../pair/isolation.md) exercise a
package-local operation inserted into the proof environment. For an
edit to the actual operation, use the [portable patches](../edit-package/README.md).
