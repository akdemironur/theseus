#!/usr/bin/env bash
# Two focused open clients. Use trusted prepared inputs at the project root.
set -euo pipefail
if (( $# != 3 )); then
  echo "usage: bash $0 OPEN_STACK AUDIT_HELPERS NEW_OUTPUT" >&2
  exit 2
fi
for path in "$@"; do
  [[ "$path" = /* && "$path" != *:* && "$(realpath -m "$path")" = "$path" ]] || exit 2
done
stack=$1
helpers=$2
out=$3
src=tests/framework/public-entry
unset LEAN_PATH LEAN_SRC_PATH THESEUS_PROJECT
export LEAN_NUM_THREADS=1
base=$(lake env printenv LEAN_PATH)
lib="$PWD/.lake/build/lib/lean"
[[ -f "$lib/Theseus/Framework/PublicEntry.olean" && "$out" != "$PWD" && "$out" != "$PWD/"* ]]
mkdir "$out"
mkdir "$out"/{sources,visible,scalar,stack,controls,installed}
mkdir -p "$out/helpers/tests/framework"
for tool in KernelDeps AuditModules AuditParts PackageScope; do
  cp "$helpers/tests/framework/$tool.olean" "$out/helpers/tests/framework/"
done
cp "$stack/link/EntryLink.olean" "$out/installed/"

# Expose the union of the public imports. Do not expose the full project
# build, either native program, the provider or any witness to a caller.
pub="$out/visible"
for dep in Qq batteries iris/Iris; do
  pub="$pub:$PWD/.lake/packages/$dep/.lake/build/lib/lean"
done
pub="$pub:$(lean --print-prefix)/lib/lean"
for root in Theseus.Framework.PublicEntry Theseus.Framework.Client Theseus.Framework.FiniteClient \
    Theseus.Library.Tutorial.Contract Theseus.Declarations OpenModel; do
  LEAN_PATH="$stack/model:$base" lean -j1 --run scripts/ReplayInventory.lean --closure "$root" \
    > "$out/sources/$root.tsv"
done
LC_ALL=C sort -u "$out"/sources/*.tsv > "$out/imports.tsv"
while IFS=$'\t' read -r mod file; do
  case "$mod" in
    Theseus.Library.Tutorial.Contract) ;;
    Theseus.Applications.*|Theseus.Library.*|Theseus.Trial.*|Theseus.Framework.FiniteMode|\
    Theseus.Framework.FiniteLink|Theseus.Framework.FiniteWitness|Theseus.Framework.FiniteSequence)
      echo "private dependency $mod" >&2; exit 1 ;;
    Theseus.*|OpenModel) ;;
    Init|Init.*|Lean|Lean.*|Std|Std.*|Lake|Lake.*|Iris|Iris.*|Qq|Qq.*|Batteries|Batteries.*) continue ;;
    *) echo "unexpected public dependency $mod" >&2; exit 1 ;;
  esac
  dst="$out/visible/${mod//.//}"
  mkdir -p "$(dirname "$dst")"
  for ext in .olean .olean.private .olean.server .ir .ir.sig; do
    part="${file%.olean}$ext"
    if [[ -f "$part" ]]; then ln -s "$part" "$dst$ext"; fi
  done
done < "$out/imports.tsv"

compile_unit() {
  LEAN_PATH="$1" lean -j1 -DElab.async=false -R "$2" -o "$out/$3/$4.olean" "$2/$4.lean"
}
for case_name in Award Stack; do
  LEAN_PATH="$stack/program:$base" lean -j1 --run "$src/Project$case_name.lean" \
    > "$out/sources/${case_name}Body.lean"
  compile_unit "$pub" "$out/sources" sources "${case_name}Body"
done
compile_unit "$out/sources:$pub" "$src" scalar AwardOpen
compile_unit "$out/sources:$pub" "$src" stack StackOpen
compile_unit "$out/stack:$out/scalar:$out/sources:$pub" "$src" controls BoundaryControls

paths="$out/installed:$out/stack:$out/scalar:$out/controls:$out/sources:$out/helpers"
paths="$paths:$stack/model:$stack/header:$stack/provider:$stack/program:$stack/witness:$base"
for name in AwardInstall StackInstall EntryResults BoundaryAudit; do
  compile_unit "$paths" "$src" installed "$name"
done
mods=(Theseus.Framework.PublicEntry AwardBody StackBody AwardOpen StackOpen BoundaryControls \
      AwardInstall StackInstall EntryResults BoundaryAudit)
printf 'replaying %s\n' "${mods[@]}" | LC_ALL=C sort > "$out/expected"
LEAN_PATH="$paths" leanchecker -v "${mods[@]}" > "$out/replayed"
LC_ALL=C sort "$out/replayed" | cmp "$out/expected" -
