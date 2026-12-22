#!/usr/bin/env bash
# Focused test against an installed library. Run from the Theseus root.
set -euo pipefail
export LEAN_NUM_THREADS=1 LEAN_ABORT_ON_PANIC=1 LC_ALL=C
out=$1
lib=$(realpath -e "${2:-.lake/build/lib/lean}")
[[ $out == /* && $out != *:* && $lib != *:* && -d $lib/Theseus && $# -le 2 ]]
mkdir "$out"
deps="$PWD/.lake/packages"
external="$deps/Qq/.lake/build/lib/lean:$deps/batteries/.lake/build/lib/lean:$deps/iris/Iris/.lake/build/lib/lean:$(lean --print-prefix)/lib/lean"
iv=tests/framework/invoke
sub=$iv/isolated
compile() {
  local root=$1 obj=$2 file=$3
  lean -j1 -DElab.async=false -R "$root" -o "$obj/$file.olean" "$root/$file.lean"
}

inventory() {
  lean -j1 --run scripts/ReplayInventory.lean --closure "$1"
}

replay() {
  local log=$1
  shift
  local names=("$@")
  leanchecker -v "${names[@]//\//.}" > "$log"
  printf 'replaying %s\n' "${names[@]//\//.}" | sort > "$log.expected"
  sort "$log" | cmp - "$log.expected"
}

reject() {
  local root=$1 file=$2 reason=$3 code=0
  compile "$root" "$root" "$file" > "$root/failure" 2>&1 || code=$?
  [[ $code == 1 ]]
  grep -F "$reason" "$root/failure"
}

check_pair() {
  local kind=$1 api=$2 unit=$3 entry=$4 header=$5 cpp=$6 view=$iv/$7 result=$8 count=$9
  local client=$sub/Isolated$kind link=$sub/Link$kind audit=$sub/${kind}InstallAudit
  local here=$out/$kind folder=Theseus/Library/$kind prefix=Theseus.Library.$kind
  local public=$here/open installed=$here/provider
  mkdir -p "$public/$sub"
  export LEAN_PATH="$lib:$external"
  .lake/build/bin/theseus import "examples/library/$header" "$folder/Library.lean" --name "$prefix.library" --library
  .lake/build/bin/theseus import "examples/library/$cpp" "$folder/$unit.lean" --name "$prefix.$entry" --link "examples/library/$header"

  # Copy only the dependencies of these two public roots, before compiling
  # the client. Do not infer the allowlist from the proposed client's imports.
  inventory "Theseus.Applications.$api" > "$here/api"
  inventory "$prefix.$unit" > "$here/unit"
  grep -h '^Theseus\.' "$here/api" "$here/unit" | sort -u > "$here/roots"
  [[ $(wc -l < "$here/roots") == "$count" ]]
  local name path file
  while IFS=$'\t' read -r name path; do
    file=${name//.//}.olean
    [[ $path == "$lib/$file" ]]
    install -D -m 644 "$path" "$public/$file"
    printf '%s\t%s\n' "$name" "$public/$file"
  done < "$here/roots" > "$here/expected"
  export LEAN_PATH="$public:$external"
  compile . "$public" "$client"
  inventory "${client//\//.}" > "$here/inventory"
  grep -E '^(Theseus|tests)\.' "$here/inventory" | sort > "$here/actual"
  printf '%s\t%s\n' "${client//\//.}" "$public/$client.olean" >> "$here/expected"
  cmp "$here/expected" "$here/actual"
  replay "$here/client.log" "$client"
  mkdir -p "$here/wrong/$sub"
  sed "s/(· = $result)/(· = $((result+1)))/" "$client.lean" > "$here/wrong/$client.lean"
  reject "$here/wrong" "$client" 'unsolved goals'

  # Only the provider side has access to the view and the implementation.
  mkdir -p "$installed/$sub"
  cp "$public/$client.olean" "$installed/$client.olean"
  export LEAN_PATH="$installed:$lib:$external"
  local workers=(tests/framework/KernelDeps tests/framework/AuditModules "$view" "$iv/$kind"
                 "$link" "$iv/Check" "$sub/ConsumerCheck" "$audit")
  for file in "${workers[@]}"; do
    compile . "$installed" "$file" | tee "$here/${file##*/}.log"
  done
  cmp "$public/$client.olean" "$installed/$client.olean"
  replay "$here/installed.log" "$client" "${workers[@]}"

  local d
  for d in "$here/leak" "$here/fallback"; do
    mkdir -p "$d/$sub"
    for file in "${workers[@]}"; do
      if [[ $file != "$link" && $file != "$audit" ]]; then
        cp "$installed/$file.olean" "$d/$file.olean"
      fi
    done
    export LEAN_PATH="$d:$lib:$external"
    if [[ $d == "$here/leak" ]]; then
      { echo "import ${view//\//.}"; cat "$client.lean"; } > "$d/$client.lean"
      compile "$d" "$d" "$client"
      compile . "$d" "$link"
      cp "$audit.lean" "$d/$audit.lean"
      reject "$d" "$audit" 'different direct imports'
    else
      # Resolve the identically typed original caller, then make both
      # callers visible to the audit. Only a dependency check distinguishes them.
      tail -n +2 "$link.lean" > "$d/$link.lean"
      compile "$d" "$d" "$link"
      cp "$public/$client.olean" "$d/$client.olean"
      { head -1 "$link.lean"; cat "$audit.lean"; } > "$d/$audit.lean"
      reject "$d" "$audit" "depends on forbidden InvokeCases.$kind.caller"
    fi
  done
}

check_pair Queue QueuePublic A clientA queue.hpp queue_a.cpp CircularView 0 112
check_pair Unique OwnerRegistration ProgramB programB unique_int.hpp unique_b.cpp PointerView 20 146
