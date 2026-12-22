#!/usr/bin/env bash
# From the checkout root. --plan only reads sources and prints the commands.
set -euo pipefail
die() { printf 'composed: %s\n' "$*" >&2; exit 1; }
[[ $# == 2 && ($1 == --plan || $1 == --check) && $2 == /* && $2 != *:* && $2 != *$'\n'* ]] ||
  die 'usage: bash tests/framework/transfer/composed/check.sh (--plan|--check) /absolute/new-output'
mode=$1
out=$2
tf=tests/framework/transfer
tc=$tf/composed
ts=tests/framework/synthesis
header=$tc/Both.hpp
inventory=scripts/ReplayInventory.lean
inventorySHA=ed73482d98c5c8fd37c9a88922eb03d739d953f24e5968b7cb726ac28fb3c875
cli=$PWD/.lake/build/bin/theseus
tool=leanprover/lean4:v4.37.1
[[ $(<lean-toolchain) == "$tool" && -f $tc/BindCalls.lean ]] || die 'use pinned checkout root'
bin=${ELAN_HOME:-$HOME/.elan}/toolchains/leanprover--lean4---v4.37.1/bin
lib=$PWD/.lake/build/lib/lean
pkg=$PWD/.lake/packages
roots=("$pkg/Qq/.lake/build/lib/lean" "$pkg/batteries/.lake/build/lib/lean"
       "$pkg/iris/Iris/.lake/build/lib/lean" "$lib" "${bin%/*}/lib/lean")
base=$(IFS=:; printf '%s' "${roots[*]}")
envs=(HOME="$HOME" PATH="$bin:/usr/bin:/bin" TMPDIR="$out/tmp" LC_ALL=C.UTF-8
      CLANGXX=clang++-22 CXX=g++ LEAN_NUM_THREADS=1 LEAN_ABORT_ON_PANIC=1)
tags=(Credit Empty)
native=("$header" "$tc/Toll.hpp" "$ts/Recurrence.hpp" examples/library/int_list.hpp
        "$tc/Credit.cpp" "$tc/Empty.cpp")
if [[ $mode == --check ]]; then
  [[ $out == "$(realpath -m -- "$out")" && $out != "$PWD" && $out != "$PWD/"* ]] ||
    die 'use a canonical external output path'
  [[ -x $cli && -x $bin/lean && -x $bin/leanchecker && -s $lib/Theseus/Framework/ScalarCall.olean ]] ||
    die 'prebuild the CLI, project dependencies and Theseus.Framework.ScalarCall'
  for path in "${roots[@]}"; do [[ -d $path ]] || die "missing $path"; done
  printf '%s  %s\n' "$inventorySHA" "$inventory" | sha256sum --strict --quiet -c -
  umask 077
  mkdir -- "$out"  # existing paths are never reused or removed
  mkdir "$out"/{logs,tmp}
  ulimit -v 12500000
  sha256sum lean-toolchain "$inventory" "$cli" "$bin/lean" "$bin/leanchecker" "${native[@]}" > "$out/inputs.sha256"
  exec 3>"$out/plan.tsv"
else
  exec 3>&1
fi

run() {
  local id=$1 search=$2 log=$out/logs/$1 status=0
  shift 2
  local -a cmd=(env -i "${envs[@]}" LEAN_PATH="$search" "$@")
  printf 'step\t%s\t' "$id" >&3
  printf '%q ' "${cmd[@]}" >&3
  printf '\n' >&3
  [[ $mode == --check ]] || return 0
  mkdir "$log"
  { printf 'cd %q\n' "$PWD"; printf '%q ' "${cmd[@]}"; printf '\n'; } >"$log/command"
  printf '%s\n' "$id"
  /usr/bin/time -v -o "$log/time" timeout 235 "${cmd[@]}" </dev/null \
    >"$log/stdout" 2>"$log/stderr" || status=$?
  printf '%s\n' "$status" >"$log/status"
  if ((status)) || [[ -s $log/stderr ]] || grep -Eq 'warning:|error:|sorryAx|Lean.ofReduce' "$log/stdout"; then
    cat "$log/stdout" "$log/stderr" >&2
    die "inspect $log"
  fi
}

translate() {
  local tag=$1 name=$2 src=$3 dir=$out/generated/$1
  local file=$dir/$name.lean
  shift 3
  local -a args=("$cli" import "$src" "$file" --name "Theseus.Tests.$name.program"
    --include "$ts" --include examples/library --declarations "$@")
  if [[ $mode == --check ]]; then mkdir -p "$dir"; fi
  run "$tag.write" "$base" "${args[@]}" --write
  run "$tag.read" "$base" "${args[@]}"
  if [[ $mode == --check ]]; then
    printf 'Checked %s as Theseus.Tests.%s.program in %s\n' "$src" "$name" "$file" |
      cmp - "$out/logs/$tag.read/stdout"
    sha256sum "$file" >>"$out/inputs.sha256"
  fi
}

# Each compilation gets a single new search root, containing only copies of
# its transitive local imports. Equal flat names in different clients never meet.
declare -A closure=() object=()
declare -a built=()
stage() {
  local root=$1 key src file
  shift
  [[ $mode == --check ]] || return 0
  mkdir -p "$root"
  for key in "$@"; do
    src=${object[$key]}
    file=$root/${src#"$out/work/$key/"}
    [[ -s $src && ! -e $file ]] || die "missing or conflicting $key"
    mkdir -p "${file%/*}"
    cp -- "$src" "$file"
    cmp "$src" "$file"
  done
}

build() {
  local id=$1 dir=$2 name=${1#*/} view=$out/work/$1
  local rel=${name//.//} dep key src=$dir/${name//.//}.lean
  local -a needs=() target=()
  local -A seen=()
  shift 2
  [[ ! -v closure[$id] ]] || die "duplicate $id"
  for dep in "$@"; do
    [[ -v closure[$dep] ]] || die "unbuilt dependency $dep"
    target+=("${dep#*/}")
    for key in ${closure[$dep]}; do
      [[ -z ${seen[$key]+x} ]] || continue
      seen[$key]=1
      needs+=("$key")
    done
  done
  # Validate actual flat and audit-module imports against the reviewed edges.
  if [[ $mode == --check || $dir != "$out/generated/"* ]]; then
    local word imported extra
    local -a imports=()
    while read -r word imported extra; do
      [[ $word == import ]] || continue
      case $imported in Lean|Theseus.*) continue;; esac
      imports+=("$imported")
    done < "$src"
    [[ ${imports[*]} == "${target[*]}" ]] || die "changed imports at $src"
  fi
  printf 'source\t%s\t%s\t%s\n' "$id" "$src" "${needs[*]}" >&3
  if [[ $mode == --check ]]; then
    for dep in "${roots[@]}"; do
      [[ ! -e $dep/$rel.olean ]] || die "unexpected $dep/$rel.olean"
    done
    if [[ $dir != "$out/generated/"* ]]; then sha256sum "$src" >>"$out/inputs.sha256"; fi
    if [[ $rel == */* ]]; then mkdir -p "$view/${rel%/*}"; fi
  fi
  stage "$view" "${needs[@]}"
  object[$id]=$view/$rel.olean
  run "${id//\//.}" "$view:$base" "$bin/lean" -j1 -DElab.async=false -R "$dir" -o "${object[$id]}" "$src"
  if [[ $mode == --check ]]; then sha256sum "${object[$id]}" >>"$out/objects.sha256"; fi
  closure[$id]="${needs[*]} $id"
  built+=("$id")
}

translate Both JoinedHeader "$header" --library
for tag in "${tags[@]}"; do translate "$tag" RecurrenceSource "$tc/$tag.cpp" --link "$header"; done

# Seal both pending calls before either implementation or the runs are built.
build shared/PublicCalls "$tf"
build shared/PublicEntry "$tf" shared/PublicCalls
build shared/PublicTrace "$tf" shared/PublicEntry
build shared/BindCalls "$tc" shared/PublicTrace
for tag in "${tags[@]}"; do
  build "$tag/RecurrenceSource" "$out/generated/$tag"
  build "$tag/${tag}Query" "$tc" "$tag/RecurrenceSource" shared/BindCalls
done

build shared/JoinedHeader "$out/generated/Both"
build shared/ScalarProvider "$tc" shared/PublicCalls
build shared/Charge "$tc" shared/JoinedHeader shared/ScalarProvider
for tag in "${tags[@]}"; do
  build "$tag/RecurrenceCases" "$ts" "$tag/RecurrenceSource"
  build "$tag/RecurrenceSeries" "$ts" "$tag/RecurrenceCases"
  build "$tag/RecurrenceActivation" "$ts" "$tag/RecurrenceCases"
  build "$tag/RecurrenceSeriesCall" "$ts" "$tag/RecurrenceSeries" "$tag/RecurrenceActivation"
  build "$tag/Install" "$tc" "$tag/RecurrenceSeriesCall" shared/Charge
done
for tag in "${tags[@]}"; do build "$tag/${tag}Link" "$tc" "$tag/${tag}Query" "$tag/Install"; done

build shared/NormalWalk "$tc"
for tag in "${tags[@]}"; do build "$tag/${tag}Run" "$tc" "$tag/RecurrenceSource" shared/NormalWalk; done
build shared/tests.framework.KernelDeps .
build shared/tests.framework.AuditModules . shared/tests.framework.KernelDeps
for tag in "${tags[@]}"; do
  build "$tag/${tag}Audit" "$tc" "$tag/${tag}Link" "$tag/${tag}Run" shared/tests.framework.AuditModules
done

replay() {
  local tag=$1 dir=$out/replay/$1 id
  local -a keys=() names=()
  for id in "${built[@]}"; do
    [[ $id == shared/* || $id == "$tag/"* ]] || continue
    [[ " ${closure[$tag/${tag}Audit]} " == *" $id "* ]] || die "unreachable $id"
    keys+=("$id")
    names+=("${id#*/}")
  done
  [[ ${#names[@]} == 20 ]] || die "changed replay roster"
  stage "$dir" "${keys[@]}"
  run "$tag.replay" "$dir:$base" "$bin/leanchecker" -v "${names[@]}"
  if [[ $mode == --check ]]; then
    LC_ALL=C sort "$out/logs/$tag.replay/stdout" > "$out/$tag.replayed"
    printf 'replaying %s\n' "${names[@]}" | LC_ALL=C sort | cmp - "$out/$tag.replayed"
  fi
  run "$tag.imports" "$dir:$base" "$bin/lean" -j1 --run "$inventory" "${names[@]}"
  run "$tag.closure" "$dir:$base" "$bin/lean" -j1 --run "$inventory" --closure "${tag}Audit"
}

for tag in "${tags[@]}"; do replay "$tag"; done
if [[ $mode == --check ]]; then
  sha256sum --strict --quiet -c "$out/inputs.sha256" "$out/objects.sha256"
  printf 'Checked Credit and Empty. Logs in %s\n' "$out"
fi
