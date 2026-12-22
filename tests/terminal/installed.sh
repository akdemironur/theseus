#!/usr/bin/env bash
# Developer regression. Restrict the application's PATH after configuring CMake.
set -euo pipefail
sdk=$(realpath "${1:?pass the SDK directory}")
src="$sdk/examples/terminal/search"
root=$(mktemp -d)
echo "Installed SDK reports in $root"
mkdir "$root/bin" "$root/application"
cd "$root/application"
cp "$src"/{CMakeLists.txt,search.cpp} .
cmake -S . -B build -G Ninja -DCMAKE_CXX_COMPILER=clang++-22 -DCMAKE_EXPORT_COMPILE_COMMANDS=ON
cmake --build build
for tool in elan lean clang++-22 sha256sum timeout; do
    ln -s "$(command -v "$tool")" "$root/bin/$tool"
done
unset LEAN_PATH LEAN_SRC_PATH LEAN_SYSROOT ELAN_TOOLCHAIN
if PATH="$sdk/bin:$root/bin" theseus doctor --json > missing.json; then
    exit 1
fi
grep -F '"status":"missing_input"' missing.json | grep -F 'diff'
ln -s "$(command -v diff)" "$root/bin/diff"
export PATH="$sdk/bin:$root/bin"
theseus doctor --json > doctor.json
theseus init
theseus inspect --function 'count_equal(int const*, int, int)' --target count
theseus generate
/usr/bin/cp "$src/count/"{Spec,Proof}.lean verification/count/
theseus lock
theseus check --changed
printf '%s\n' '{"op":"state","compact":true}' '{"op":"close"}' | theseus session > session.jsonl
/usr/bin/grep -F '"status":"checked"' session.jsonl
/usr/bin/grep -F '"status":"closed"' session.jsonl
theseus replay --json > replay.json
/usr/bin/grep -oF '"status":"verified"' replay.json
