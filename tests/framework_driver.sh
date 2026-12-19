#!/usr/bin/env bash
# Development example only. All changes below are made to private copies.
set -euo pipefail
repo=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")/.." && pwd -P)
verify="$repo/scripts/theseus-verify"
test_files="$repo/tests/framework/driver"
temp=$(mktemp -d)
trap 'rm -rf -- "$temp"' EXIT
temp=$(cd -- "$temp" && pwd -P)
mkdir "$temp/external-project"
cd "$temp/external-project"
cp "$repo/examples/library/"{award.hpp,points.cpp,points_more.cpp} .
cp "$test_files/"*.lean .

reject() {
    local name=$1 pattern=$2 status=0
    shift 2
    "$verify" "$@" >"$temp/$name" 2>&1 || status=$?
    if [[ $status == 0 || $status == 124 ]] || ! grep -Fq -- "$pattern" "$temp/$name"; then
        cat "$temp/$name" >&2
        echo "unexpected outcome for $name ($status)" >&2
        exit 1
    fi
}

"$verify" import award.hpp points.cpp
"$verify" award.hpp points.cpp 42
# Old local products must not satisfy a later verification.
printf 'stale artifact' > Client.olean
cp AppProgram.lean "$temp/program"
printf '\n// source revision\n' >> points.cpp
reject stale 'Missing or stale translation' award.hpp points.cpp 42
cmp AppProgram.lean "$temp/program"
cp "$repo/examples/library/points.cpp" .
printf '\n// header revision\n' >> award.hpp
reject header 'Missing or stale translation' award.hpp points.cpp 42
cp "$repo/examples/library/award.hpp" .
mv Witness.lean "$temp/"
reject missing 'missing required evidence Witness.lean' award.hpp points.cpp 42
mv Body.lean "$temp/"
# Interactive inspection works without implementation or witness.
"$verify" interactive Client award.hpp points.cpp
sed -e 's/ = 42/ = 39/' -e '/cpp_client/a\  cpp_report' "$test_files/Client.lean" >Client.lean
status=0
"$verify" report --unit Client award.hpp points.cpp >"$temp/residual" || status=$?
[[ $status == 2 && $(wc -l <"$temp/residual") == 1 ]]
for key in '"module":"Client"' '"remaining":1' 'Int.ofNat 42 = Int.ofNat 39' 'points.cpp:6:10'; do
    grep -Fq -- "$key" "$temp/residual"
done
mv "$temp/Witness.lean" .
reject unavailable 'missing required evidence Body.lean' award.hpp points.cpp 39
mv "$temp/Body.lean" .
reject wrong 'unsolved goals' award.hpp points.cpp 39
cp "$test_files/Client.lean" .
reject link 'Type mismatch' award.hpp points.cpp 39
# An otherwise unused implementation import breaks client isolation.
{ echo 'import Body'; cat "$test_files/Client.lean"; } >Client.lean
reject leak 'Client imports forbidden module Body' award.hpp points.cpp 42
cp "$test_files/Client.lean" .
# A seemingly well-typed private helper cannot introduce a new assumption.
echo 'private axiom unsupportedEvidence : True' >>Body.lean
reject assumption 'unapproved assumption' award.hpp points.cpp 42
cp "$test_files/Body.lean" .
# Even an unused helper in the symbolic client must stay independent of evaluation.
{ echo 'import Theseus.Run'; cat "$test_files/Client.lean"; echo 'private def boundedHelper := Theseus.run'; } >Client.lean
reject bounded 'depends on forbidden Theseus.run' award.hpp points.cpp 42
cp "$test_files/Client.lean" .
# Reuse the body on an independently imported variation of the tutorial.
"$verify" import award.hpp points_more.cpp
for module in Client Witness; do
    sed 's/42/72/g' "$test_files/$module.lean" >"$module.lean"
done
"$verify" report award.hpp points_more.cpp 72 >"$temp/closed"
[[ ! -s "$temp/closed" ]]
echo 'External driver checked both answers, stale inputs, reports and evidence controls'
