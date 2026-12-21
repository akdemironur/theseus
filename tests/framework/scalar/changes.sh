#!/usr/bin/env bash
# Compare two keys against each one-line edit, then check that the original
# proof fails on the newly imported function. Keep the other function fixed.
set -euo pipefail
src=$(cd "$(dirname "$0")" && pwd)
cli=${1:?expected absolute path to theseus}
out=${2:?expected unused output directory}
prefix=$(cd "$src" && lean --print-prefix)
export PATH="$prefix/bin:$PATH"
mkdir "$out"
cd "$out"
out=$PWD
expect() {
  local label=$1 file=$2 expected=$3 result
  result=$("$cli" "$file")
  [[ $result == "ok $expected" ]] || { echo "$file returned $result" >&2; exit 1; }
  printf '%-9s  %-4s  %s\n' "$label" "$4" "$result"
}
printf 'Program    Key   Theseus main (10 * position + count)\n'
for kind in original lower count; do
  mkdir "$kind"
  (
    cd "$kind"
    case "$kind" in
      original) cp "$src/search.cpp" . ;;
      lower)
        sed 's/hi = mid;/hi = mid - 1;/' "$src/search.cpp" > search.cpp
        module=LowerBound ;;
      count)
        sed 's/data\[i\] == key/data[i] != key/' "$src/search.cpp" > search.cpp
        module=CountEqual ;;
    esac
    sed -e 's/values, 8, 7/values, 8, 4/' -e 's/more, 6, 7/more, 6, 4/' search.cpp > key4.cpp
    expect "$kind" search.cpp 23 7
    case "$kind" in
      original) expect "$kind" key4.cpp 11 4; exit 0 ;;
      lower) expect "$kind" key4.cpp 1 4 ;;
      count) expect "$kind" key4.cpp 15 4 ;;
    esac
    cp "$src/$module.lean" .
    export LEAN_PATH="$PWD:$LEAN_PATH"
    "$cli" import search.cpp Program.lean --name Demo.program --write > import.log
    "$cli" import search.cpp Program.lean --name Demo.program > freshness.log
    lean -j1 -DElab.async=false -R . -o Program.olean Program.lean
    log="$out/$kind-rejected.txt"
    status=0
    lean -j1 -DElab.async=false -R . "$module.lean" > "$log" 2>&1 || status=$?
    if (( status != 1 )); then
      echo "expected a Lean elaboration error for $kind, got status $status" >&2
      exit 1
    fi
    case "$kind" in
      lower)
        grep -m1 -F 'LowerBound.lean:92:59: error: Application type mismatch' "$log"
        grep -qF '/ 2) - 1' "$log" ;;
      count)
        grep -m1 -F 'CountEqual.lean:46:2: error: unsolved goals' "$log"
        grep -qF 'case rest.rest.body.guard' "$log"
        grep -qF '"!=" c.xs[i] key' "$log" ;;
    esac
  )
done
sha256sum -c --quiet "$src/rejections.sha256"
