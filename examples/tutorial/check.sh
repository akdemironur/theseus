#!/usr/bin/env bash
# Run with the path to a built Theseus checkout. The application is private.
set -euo pipefail
[[ $# == 1 ]] || { echo "usage: bash check.sh THESEUS_CHECKOUT" >&2; exit 1; }
repo=$(cd -- "$1" && pwd -P)
kit=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd -P)
verify="$repo/scripts/theseus-verify"
export LEAN_NUM_THREADS=1
project=$(mktemp -d)
trap 'rm -rf -- "$project"' EXIT
project=$(cd -- "$project" && pwd -P)
cd -- "$project"
cp "$kit"/{redeem.hpp,Contract.lean,Body.lean} "$kit/single/"* .
"$verify" import redeem.hpp receipt.cpp

# A changed dependency invalidates the import. Checking leaves it untouched.
cp AppLibrary.lean saved
printf '\n// revised\n' >>redeem.hpp
status=0
"$verify" check redeem.hpp receipt.cpp 20 >stale.log 2>&1 || status=$?
[[ $status == 1 ]]
grep -Fq 'Missing or stale translation' stale.log
cmp saved AppLibrary.lean
cp "$kit/redeem.hpp" .

# Stop the weakened loop proof at the subscript to inspect its obligations.
sed -e 's/valid k := k ≤ xs.length/valid k := k ≤ 2147483647/' \
    -e 's/rw \[size\]; omega/rw [size]; simp; try omega/' \
    -e '/    cpp_vc_next k/,$d' "$kit/Body.lean" >Body.lean
printf '    cpp_report\n\nend App.Restock\n' >>Body.lean
status=0
"$verify" report --unit Body redeem.hpp receipt.cpp >bound.jsonl || status=$?
[[ $status == 2 ]]
for token in '"module":"Body"' 'index.pure.bound' 'redeem.hpp:15:5' \
    '"goal":"k < xs.length"' 'k + 1 ≤ 2147483647'; do
    grep -Fq -- "$token" bound.jsonl || { cat bound.jsonl >&2; exit 1; }
done
cp "$kit/Body.lean" .
"$verify" interactive Body redeem.hpp receipt.cpp

sed -e 's/ = 20/ = 24/' -e '/cpp_client/a\  cpp_report' \
    "$kit/single/Client.lean" >Client.lean
status=0
"$verify" report --unit Client redeem.hpp receipt.cpp >answer.jsonl || status=$?
[[ $status == 2 && $(wc -l <answer.jsonl) == 1 ]]
for token in '"module":"Client"' '"remaining":1' 'receipt.cpp:6:10' 'Int.ofNat 20 = Int.ofNat 24'; do
    grep -Fq -- "$token" answer.jsonl || { cat answer.jsonl >&2; exit 1; }
done
cp "$kit/single/Client.lean" .
"$verify" check redeem.hpp receipt.cpp 20

cp "$kit/repeated/"{checkout.cpp,Client.lean,Witness.lean} .
"$verify" import redeem.hpp checkout.cpp
"$verify" check redeem.hpp checkout.cpp 14
cp "$kit/repeated/Custom.lean" Client.lean
"$verify" check redeem.hpp checkout.cpp 14
echo 'Tutorial passed stale, bound and answer controls, two callers and custom framing.'
