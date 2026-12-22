#!/usr/bin/env bash
# Run from anywhere with the installed theseus on PATH. All mutations are local
# to a fresh temporary directory. Leave the reports there for inspection.
set -euo pipefail
example=$(cd "$(dirname "$0")" && pwd)
deb=$(realpath "${1:?pass libboost1.90-dev_1.90.0-6ubuntu1_amd64.deb}")
ring=$(realpath "${2:?pass the pinned ring-span-lite directory}")
printf '%s  %s\n' 7b89698c907fd5d33ccd439674fa53803139923822181c87b910579827aca379 "$deb" | sha256sum -c -
(cd "$ring" && sha256sum -c SHA256SUMS)
work=$(mktemp -d)
echo "$work"
dpkg-deb -x "$deb" "$work/boost"
mkdir "$work/calendar" "$work/ring"
cd "$work/calendar"
cp "$example"/{selector.cpp,CMakeLists.txt} .
cmake -S . -B ../build -G Ninja -DCMAKE_CXX_COMPILER=clang++-22 -DBOOST_INCLUDE="$work/boost/usr/include"
cmake --build ../build
theseus init --compile-commands ../build/compile_commands.json
name='boost::date_time::gregorian_calendar_base<Parts, int>::is_leap_year(int)'
theseus inspect --target calendar --function "$name"
theseus generate
cp "$example"/{Spec,Provider,Proof}.lean verification/calendar/
theseus lock
theseus verify --json > calendar.json
theseus inspect --target client --function 'client(int)'
theseus generate
cp "$example"/caller/*.lean "$example/Provider.lean" verification/client/
theseus lock
theseus verify --json > client.json

# The source property is unchanged. The proof must fail for the new divisor.
ipp="$work/boost/usr/include/boost/date_time/gregorian_calendar.ipp"
cp "$ipp" original.ipp
sed -i 's/year % 400/year % 401/' "$ipp"
if theseus verify --target calendar --json > stale.json; then exit 1; fi
grep -q '"status":"stale"' stale.json
theseus generate --target calendar --apply
if theseus check --target calendar --json > failed.json; then exit 1; fi
grep -Eq '"status":"(lean_error|open)"' failed.json
if theseus verify --target client --json > stale-client.json; then exit 1; fi
grep -q '"status":"stale"' stale-client.json

# A distinct lock for the negation. A failed proof alone would be inconclusive.
theseus inspect --target changed --function "$name"
theseus generate
sed 's/:= Provider p symbol/:= ¬ Provider p symbol/' "$example/Spec.lean" > verification/changed/Spec.lean
cp "$example/mutant/Proof.lean" verification/changed/
theseus lock
theseus verify --json > refutation.json
cp original.ipp "$ipp"
theseus generate --target calendar --apply
theseus replay --target calendar --json > restored.json

cd "$work/ring"
cp "$example"/../ring/{selector.cpp,CMakeLists.txt} .
cmake -S . -B build -G Ninja -DCMAKE_CXX_COMPILER=clang++-22 -DRING_INCLUDE="$ring/include"
cmake --build build
theseus init
theseus inspect --target ring --function 'nonstd::ring_span_lite::ring_span<int, nonstd::ring_span_lite::default_popper<int>, false>::empty()'
theseus generate
cp "$example"/../ring/{Spec,Proof}.lean verification/ring/
theseus lock
theseus verify --json > ring.json
echo "Calendar, independent caller, refutation, restored member and ring checked in $work"
