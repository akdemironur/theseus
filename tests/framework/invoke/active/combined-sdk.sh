#!/usr/bin/env bash
# Run from the project root. --list and --plan only use Bash builtins.
set -euo pipefail
export LC_ALL=C
die(){ printf 'combined-sdk: %s\n' "$*" >&2; exit 1; }
usage(){ die 'use --list | --check | --plan /absolute/new-dir | --build /absolute/new-dir'; }
mode=${1:-}; out=${2:-}
case "$mode" in
  --list|--check) (( $# == 1 )) || usage ;;
  --plan|--build) (( $# == 2 )) || usage
    [[ $out == /* && $out != *:* && $out != *\\* &&
       $out != *$'\n'* && $out != *$'\r'* && $out != "$PWD" && $out != "$PWD/"* &&
       $out != */ && ! -e $out && ! -L $out && -d ${out%/*}/ ]] || usage ;;
  *) usage ;;
esac

here=${BASH_SOURCE[0]%/*}
v=verification/deterministic
f=tests/framework
job=$f/invoke
table=$v/applications/costs/translations.json
cli=.lake/build/bin/theseus
[[ $(<lean-toolchain) == leanprover/lean4:v4.37.1 ]] || die 'expected Theseus root and Lean 4.37.1'
prefix=${ELAN_HOME:-$HOME/.elan}/toolchains/leanprover--lean4---v4.37.1
base=("$PWD/.lake/packages/Qq/.lake/build/lib/lean" "$PWD/.lake/packages/batteries/.lake/build/lib/lean"
      "$PWD/.lake/packages/iris/Iris/.lake/build/lib/lean" "$PWD/.lake/build/lib/lean" "$prefix/lib/lean")
pins=$here/combined-sdk.sha256
declare -A src=() native=() opts=() inputs=() translated=() cpp=() seen=() wanted=() used=() engine=()
declare -a order=() flat=() units=()

register(){
  local folder=$1 m
  shift
  for m; do
    [[ ! -v src[$m] && -f $folder/$m.lean ]] || die "missing or duplicate $m"
    src[$m]=$folder/$m.lean
  done
}
# Match the flat package search and four private dotted helpers from One.
register "$f" AccumulatorPublic Accumulator OwnerDestroy Shift TransportSource AdvanceRegion \
  DestroyRegion TransportWitness Transported LinkedShift
register "$f/clients" OwnerPublic OwnerClient OwnerLifetime AccumulatorClient CombinedClient \
  CombinedBindings AccumulatorLifetime AccumulatorMethods OwnerTransfer OwnerProvider \
  OwnerSingle OwnerInstall OwnerBindings CombinedMethods
register "$f/edits" Reset Replace
register "$v/pair" PairBindings
register "$f/derived" DerivedShape
register "$f/derived/owners" OuterBinding OuterLife OuterMap OuterRetire PairedBinding \
  PairedFacts PairedIssue PairedProvider PairedPublic PairedStart
for m in Region PairScope Cursor Compose ScopeCombined InstallScopeCombined; do
  src[tests.framework.invoke.$m]=$job/$m.lean
done

# Restrict the reader to the pinned, single-line string arrays in translations.json.
source_row='^   "(examples/deterministic/[a-zA-Z./]+)": "([a-f0-9]{64})",?$'
unit_row='^   \["pair/([A-Za-z]+)\.lean", "(Pair\.[A-Za-z]+)", \[([A-Za-z./", ]+)\], \[([A-Za-z./", -]+)\], "([a-f0-9]{64})"\],?$'
while IFS= read -r line; do
  if [[ $line =~ $source_row ]]; then
    cpp[${BASH_REMATCH[1]}]=${BASH_REMATCH[2]}
  elif [[ $line == *'"pair/'* ]]; then
    [[ $line =~ $unit_row ]] || die 'unexpected pair translation syntax'
    m=${BASH_REMATCH[1]}; def=${BASH_REMATCH[2]}
    sources=${BASH_REMATCH[3]}; flags=${BASH_REMATCH[4]}
    translated[$m]=${BASH_REMATCH[5]}
    [[ ! -v src[$m] ]] || die "duplicate module $m"
    units+=("$m"); native[$m]=$def
    sources=${sources//\"/}; flags=${flags//\"/}
    inputs[$m]=${sources//,/}; opts[$m]=${flags//,/}
    src[$m]=pair/$m.lean
  fi
done < "$table"
(( ${#units[@]} == 13 && ${#cpp[@]} == 12 )) || die 'unexpected pair subset'

# Traverse each local include in the same order as the native recipe.
collect(){
  local file=$1 directive inc dir
  [[ -v cpp[$file] && -f $file && ! -L $file ]] || die "unreviewed input $file"
  [[ ! -v walked[$file] ]] || return 0
  walked[$file]=1; used[$file]=1; closure+=("$file")
  while IFS= read -r directive || [[ -n $directive ]]; do
    [[ $directive != *'#'* || $directive == '#pragma once' ]] && continue
    [[ $directive =~ ^#include\ \"([a-zA-Z./]+)\"$ ]] || die "preprocessor input $file"
    inc=${BASH_REMATCH[1]}
    for dir in "${file%/*}" "${include[@]}"; do
      if [[ -e $dir/$inc ]]; then collect "$dir/$inc"; continue 2; fi
    done
    die "unresolved $inc"
  done < "$file"
}
check_unit(){
  local m=$1
  local -A walked=()
  local -a closure=() include=()
  set -- ${opts[$m]}
  if [[ $1 == --link ]]; then
    [[ ${inputs[$m]} == *" $2 "* || ${inputs[$m]} == *" $2" ]] || die "link $m"
    shift 2
  else
    [[ $1 == --library ]] || die "mode $m"
    shift
  fi
  [[ $1 == --declarations ]] || die "missing table $m"
  shift
  while (( $# )); do
    [[ $1 == --include && $2 == examples/deterministic* ]] || die "include $m"
    include+=("$2"); shift 2
  done
  collect "${inputs[$m]%% *}"
  [[ ${closure[*]} == "${inputs[$m]}" ]] || die "source order $m"
}
for m in "${units[@]}"; do check_unit "$m"; done
(( ${#used[@]} == 12 )) || die 'unused C++ input'

# Only read the entry and installer to derive the closure, never build them here.
visit(){
  local mod=$1 key imp extra
  [[ -v src[$mod] ]] || die "unreviewed import $mod"
  if [[ -v seen[$mod] ]]; then [[ ${seen[$mod]} == done ]] || die "cycle $mod"; return; fi
  seen[$mod]=visiting
  if [[ ! -v native[$mod] ]]; then
    while read -r key imp extra; do
      [[ $key == import ]] || continue
      [[ $imp =~ ^[A-Za-z.]+$ && -z $extra ]] || die "import syntax in $mod"
      if [[ $imp == Theseus.* ]]; then engine[$imp]=1; else visit "$imp"; fi
    done < "${src[$mod]}"
  fi
  seen[$mod]=done
  case $mod in
    tests.framework.invoke.ScopeCombined|tests.framework.invoke.InstallScopeCombined) return ;;
    tests.framework.invoke.*) ;;
    *) flat+=("$mod") ;;
  esac
  order+=("$mod")
}
visit tests.framework.invoke.InstallScopeCombined
(( ${#seen[@]} == ${#src[@]} && ${#order[@]} == 55 && ${#flat[@]} == 51 )) || die 'wrong module graph'

list(){
  local m tier
  for m in "${order[@]}"; do
    tier=proof
    if [[ -v native[$m] ]]; then tier=native; elif [[ $m == *.* ]]; then tier=private; fi
    printf '%s\t%s\t%s\n' "$tier" "$m" "${src[$m]}"
  done
}
if [[ $mode == --list ]]; then list; exit; fi

# The manifest binds the executable recipe, SDK roster and worker imports.
fixed=(lean-toolchain lake-manifest.json lakefile.toml "$table" "$v/pair/generate.py" \
       "$v/b1_invoke.py" "$v/invoke-audit/audit.py" "$v/invoke-audit/probe.py" \
       "$job/active/jobs.json" "$job/active/One.lean" "$job/AuditScopeCombined.lean")
for m in "${fixed[@]}" "${!cpp[@]}"; do wanted[$m]=1; done
for m in "${!src[@]}"; do if [[ ! -v native[$m] ]]; then wanted[${src[$m]}]=1; fi; done
declare -A listed=()
while read -r pin path more; do
  [[ $pin =~ ^[0-9a-f]{64}$ && -z $more && -v wanted[$path] && ! -v listed[$path] &&
     -f $path && ! -L $path ]] || die "pin inventory $path"
  if [[ -v cpp[$path] ]]; then [[ $pin == "${cpp[$path]}" ]] || die "C++ digest $path"; fi
  listed[$path]=$pin
done < "$pins"
(( ${#listed[@]} == ${#wanted[@]} )) || die 'missing input pin'
if [[ $mode != --plan ]]; then
  sha256sum --strict --quiet -c "$pins"
  if [[ $mode == --check ]]; then printf 'Reviewed %d inputs, 13 translations, 38 support and 4 private helpers.\n' "${#listed[@]}"; exit; fi
fi

export LEAN_NUM_THREADS=1 LEAN_ABORT_ON_PANIC=1 THESEUS_INVOKE_EXPORT=0
unset LEAN_SRC_PATH LEAN_SYSROOT THESEUS_PROJECT
export LEAN_PATH="$out/private:$out/objects"
for p in "${base[@]}"; do LEAN_PATH+=:$p; done
if [[ $mode == --build ]]; then
  [[ $(realpath -m "$out") == "$out" && $(pwd -P) == "$PWD" ]] || die 'canonical paths only'
  [[ -x $cli && -x $prefix/bin/lean && -x $prefix/bin/leanchecker ]] || die 'install the pinned build'
  for p in "${base[@]}"; do
    [[ -d $p && ! -e $p/$job ]] || die "missing or preloaded root $p"
    for m in "${flat[@]}"; do [[ ! -e $p/$m.olean ]] || die "shadowed module $m"; done
  done
  umask 077
  mkdir "$out"
  mkdir -p "$out"/{pair,logs,objects,private/tests/framework/invoke}
  list > "$out/order.tsv"
  cp "$pins" "$out/inputs.sha256"
  sha256sum "${BASH_SOURCE[0]}" "$pins" "$cli" "$prefix"/bin/{lean,leanchecker} > "$out/tools.sha256"
  # Record the installed direct engine inputs. Global build provenance belongs to the supervisor.
  for m in "${!engine[@]}" Theseus.Syntax Theseus.Declarations; do
    stem=${m//.//}
    sha256sum "$stem.lean" ".lake/build/lib/lean/$stem.olean" >> "$out/engine.sha256"
  done
fi

step(){
  local id=$1 log=$out/logs/$1 status=0
  shift
  if [[ $mode == --plan ]]; then printf '%s\t' "$id"; printf '%q ' "$@"; printf '\n'; return; fi
  {
    printf 'cd %q && env -u LEAN_SRC_PATH -u LEAN_SYSROOT -u THESEUS_PROJECT ' "$PWD"
    printf 'LEAN_NUM_THREADS=1 LEAN_ABORT_ON_PANIC=1 THESEUS_INVOKE_EXPORT=0 LEAN_PATH=%q ' "$LEAN_PATH"
    printf '%q ' timeout -k 2s 240s "$@"; printf '\n'
  } > "$log.command"
  /usr/bin/time -v -o "$log.time" timeout -k 2s 240s "$@" > "$log.stdout" 2> "$log.stderr" || status=$?
  printf '%s\n' "$status" > "$log.status"
  (( status == 0 )) && [[ ! -s $log.stderr ]] || die "failed step $id, see $log"
  if grep -Eq 'sorry|warning:|error:|native_decide' "$log.stdout"; then die "unexpected diagnostics $log"; fi
}

# Exactly the order of units and flags in the public table. No C++ execution.
for m in "${units[@]}"; do
  dest=$out/${src[$m]}
  read -r -a flags <<< "${opts[$m]}"
  argv=("$cli" import "${inputs[$m]%% *}" "$dest" --name "${native[$m]}" "${flags[@]}")
  step "$m-write" "${argv[@]}" --write
  if [[ $mode == --build ]]; then
    [[ ! -L $dest && $(sha256sum "$dest" | cut -d" " -f1) == "${translated[$m]}" ]] || die "bad write $m"
  fi
  step "$m-read" "${argv[@]}"
  if [[ $mode == --build ]]; then
    printf '%s  %s\n' "${translated[$m]}" "${src[$m]}" >> "$out/generated.sha256"
    [[ $(sha256sum "$dest" | cut -d' ' -f1) == "${translated[$m]}" ]] || die "translation mismatch $m"
  fi
done
if [[ $mode == --plan ]]; then printf 'LEAN_PATH=%q\n' "$LEAN_PATH"; fi
for m in "${order[@]}"; do
  file=${src[$m]}; obj=$out/objects/$m.olean
  if [[ $m == *.* ]]; then
    obj=$out/private/${m//.//}.olean; root=.
  else
    if [[ -v native[$m] ]]; then file=$out/$file; fi
    root=${file%/*}
  fi
  step "$m" "$prefix/bin/lean" -j1 -R "$root" -o "$obj" "$file"
  if [[ $mode == --build ]]; then sha256sum "$obj" >> "$out/objects.sha256"; fi
done
step replay "$prefix/bin/leanchecker" -v "${order[@]}"
if [[ $mode == --plan ]]; then exit; fi
printf 'replaying %s\n' "${order[@]}" | sort > "$out/expected"
sort "$out/logs/replay.stdout" | cmp - "$out/expected"
sha256sum --quiet --strict -c "$out"/{inputs,tools,engine,objects}.sha256
(
  cd "$out"
  sha256sum --quiet --strict -c generated.sha256
  mkdir publish
  for m in "${flat[@]}"; do
    cp "objects/$m.olean" "publish/$m.olean"
    cmp "objects/$m.olean" "publish/$m.olean"
  done
  shopt -s dotglob
  leaves=(publish/*)
  (( ${#leaves[@]} == 51 )) || die 'SDK inventory'
  mv -T publish sdk
  sha256sum sdk/*.olean > sdk.sha256
)
printf 'Prepared %s/sdk only. Keep private and objects out of the worker search path.\n' "$out"
