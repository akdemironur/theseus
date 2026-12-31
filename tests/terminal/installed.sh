#!/usr/bin/env bash
# Developer regression. Restrict the application's PATH after configuring CMake.
set -euo pipefail
sdk=$(realpath "${1:?pass the SDK directory}")
# Check the distribution before restricting the tool search path. Unrelated
# modules and experiment records in a developer build must stay in the checkout.
for file in LICENSE THIRD_PARTY_NOTICES.md licenses/{iris,batteries,Qq,Lean,Lean-dependencies,Boost-1.0}.txt \
            examples/terminal/adjustments/{CMakeLists.txt,cases.json,adjustments.cpp} \
            examples/terminal/lookup/{CMakeLists.txt,cases.json,intent.json,lookup.cpp} \
            examples/terminal/adjacent/{CMakeLists.txt,cases.json,adjacent.cpp} \
            examples/terminal/balances/{CMakeLists.txt,cases.json,balances.cpp} \
            examples/terminal/crossing/{CMakeLists.txt,cases.json,crossing.cpp} \
            examples/terminal/distance/{CMakeLists.txt,cases.json,distance.cpp} \
            examples/terminal/windows/{CMakeLists.txt,cases.json,windows.cpp,indices.json,indices.cpp,first.cpp} \
            examples/terminal/excursions/{CMakeLists.txt,cases.json,excursions.cpp} \
            examples/terminal/subarrays/{CMakeLists.txt,cases.json,subarrays.cpp} \
            examples/terminal/records/{CMakeLists.txt,cases.json,records.cpp} \
            examples/terminal/extrema/{CMakeLists.txt,cases.json,extrema.cpp} \
            examples/terminal/transitions/{CMakeLists.txt,cases.json,transitions.cpp} \
            examples/terminal/transform/{CMakeLists.txt,cases.json,transform.cpp} \
            examples/terminal/streaks/{CMakeLists.txt,cases.json,singletons.json,streaks.cpp} \
            skills/theseus-verify/{SKILL.md,agents/openai.yaml} \
            lib/cmake/Theseus/{TheseusConfig,TheseusTests}.cmake \
            lib/lean/Theseus/{KernelEq,Framework/ScalarWitness,Framework/ScalarWindowSearch,Framework/TransformBoundary,Framework/TransformVoid,Framework/TransformMap,Framework/PairCoverage,Framework/TransformUpdate,Framework/MutableFor,Framework/DiscoverConcrete,Framework/CountObservation}.olean \
            docs/{Terminal,TerminalAPI,TerminalProof,TerminalTroubleshooting,CompilationDatabase,Selection,Calendar,Tasks,ContractAudit,Playback}.md; do
    test -s "$sdk/$file"
done
for file in docs/Framework.md docs/LogicAudit.md lib/lean/Main.olean \
            lib/lean/Theseus/{Applications,Inputs,Trial,Terminal} \
            lib/lean/Theseus/{CoreValidator,CoreSafety,Ledger,LifetimeGraph,OwnedFrame,ProofAudit}.olean \
            lib/lean/Theseus/Library/Ring/{Library,LinkedObservers}.olean verification; do
    test ! -e "$sdk/$file"
done
case ${2:-} in
    '') for mod in ModelLaws CallChains MemoryLaws FloatLaws ScopeLaws OrderLaws UnionLaws; do
            test ! -e "$sdk/lib/lean/Theseus/$mod.olean"
        done ;;
    --with-model-laws)
        LEAN_PATH="$sdk/lib/lean" lean --stdin <<'LEAN'
import Theseus.SDK
import Theseus.ModelLaws
#check Theseus.Memory.pointer_roundtrip
#check Theseus.chain_projection
LEAN
        ;;
    *) exit 2 ;;
esac
for script in "$sdk"/examples/terminal/{calendar,playback}/check.sh; do
    test -x "$script"
done
for guide in "$sdk/THIRD_PARTY_NOTICES.md" "$sdk"/docs/*.md; do
    while IFS= read -r target; do
        case "$target" in
            https://*|http://*|'#'*) continue ;;
        esac
        if [[ ! -e "${guide%/*}/${target%%#*}" ]]; then
            echo "Broken SDK link in $guide to $target" >&2
            exit 1
        fi
    done < <(grep -oE '\]\([^)]+\)' "$guide" | sed 's/^..//;s/)$//')
done
src="$sdk/examples/terminal/search"
root=$(mktemp -d)
echo "Installed SDK reports in $root"
copy=$(command -v cp)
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
"$copy" "$src/count/"{Spec,Proof}.lean verification/count/
theseus lock
theseus check --changed
printf '%s\n' '{"op":"state","compact":true}' '{"op":"close"}' | theseus session > session.jsonl
/usr/bin/grep -F '"status":"checked"' session.jsonl
/usr/bin/grep -F '"status":"closed"' session.jsonl
theseus replay --json > replay.json
/usr/bin/grep -oF '"status":"verified"' replay.json
