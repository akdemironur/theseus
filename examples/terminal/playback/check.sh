#!/usr/bin/env bash
# Run in a trusted directory with an installed theseus on PATH.
set -euo pipefail
example=$(cd "$(dirname "$0")" && pwd)
work=$(mktemp -d)
echo "$work"
for trial in Correct LessEqual Constant; do
  mkdir "$work/$trial"
  cd "$work/$trial"
  cp "$example"/{CMakeLists.txt,search.cpp} .
  case $trial in
    Correct) witness='{"schema":1,"value":7,"key":7,"observed":0}' ;;
    LessEqual)
      sed -i 's/data\[mid\] < key/data[mid] <= key/' search.cpp
      witness='{"schema":1,"value":7,"key":7,"observed":1}' ;;
    Constant)
      sed -i '2,$d' search.cpp
      echo '  return 0; }' >> search.cpp
      witness='{"schema":1,"value":1,"key":2,"observed":0}' ;;
  esac
  cmake -S . -B build -G Ninja -DCMAKE_CXX_COMPILER=clang++-22
  cmake --build build
  theseus init
  theseus inspect --target search --function 'lower_bound(int const*, int, int)'
  theseus generate
  dir=verification/search
  cat "$example/Intent.lean.in" "$example/$trial.lean.in" > "$dir/Spec.lean"
  cp "$example/Evidence.lean" "$dir/"
  if [[ $trial == Correct ]]; then
    cp "$example/Search.lean" "$dir/"
    cp "$example/Strong.lean" "$dir/Proof.lean"
  else
    cp "$example/$trial.lean" "$dir/Proof.lean"
  fi
  echo "$witness" > "$dir/playback.json"
  theseus lock
  theseus playback --native --json > result.json
  if [[ $trial == Correct ]]; then
    grep -q '"status":"passed"' result.json
    theseus audit --json > assessment.json
    grep -q '"status":"witnessed"' assessment.json
    grep -q '"name":"App.Audit.abstractExit"' assessment.json
    grep -q '"name":"App.Audit.contractGap"' assessment.json
    # The JSON is a request. There is no such proof, so do not run native code.
    echo '{"schema":1,"value":7,"key":7,"observed":1}' > "$dir/playback.json"
    if theseus playback --json > wrong.json; then exit 1; fi
    grep -q '"status":"rejected"' wrong.json
    echo "$witness" > "$dir/playback.json"
    # Equivalent comparison, fixed claim. The old script misses a guard premise.
    sed -i 's/data\[mid\] < key/key > data[mid]/' search.cpp
    theseus generate --apply
    theseus lock --update-source
    if theseus check --json > repair.json; then exit 1; fi
    grep -q '⊢ Ty' repair.json
    sed -i '/cpp_scalar_if/a\    case guard => exact .bool' "$dir/Search.lean"
    theseus playback --native --json > equivalent.json
    grep -q '"status":"passed"' equivalent.json
    # A replay budget of zero proves nothing about the implementation.
    sed -i 's/witness 200/witness 0/g' "$dir/Proof.lean"
    if theseus check --json > inconclusive.json; then exit 1; fi
    grep -q '"status":"lean_error"' inconclusive.json
    sed -i 's/witness 0 /witness 200 /g' "$dir/Proof.lean"
    echo 'int invalid = ;' >> search.cpp
    if theseus check --json > compile-error.json; then exit 1; fi
    grep -q '"status":"import_failure"' compile-error.json
    sed -i '$d' search.cpp
  else
    grep -q '"status":"regression_reproduced"' result.json
  fi
done
echo "Checked singleton regressions and contracts in $work"
