#!/usr/bin/env bash
# Run the same instructions as a reader with a freshly unpacked Catalog project.
set -euo pipefail
sdk=$(realpath "${1:?pass the installed SDK directory}")
test -x "$sdk/bin/theseus"
work=$(mktemp -d)
trap 'rm -rf -- "$work"' EXIT

awk '
  /^<!-- catalog-quickstart -->$/ {
    if (++blocks != 1 || getline != 1 || $0 != "```bash") exit 1
    active = 1
    next
  }
  active && /^```$/ { active = 0; next }
  active { print; lines++ }
  END { if (blocks != 1 || !lines || active) exit 1 }
' README.md > "$work/quickstart.sh"

unzip -q site/catalog/catalog.zip -d "$work/catalog"
cd "$work/catalog"
env -i HOME="$HOME" PATH="$sdk/bin:$PATH" bash -euo pipefail "$work/quickstart.sh" > "$work/log" || {
  tail -n 30 "$work/log"
  exit 1
}
check_replay() {
  jq -e '
    select(.status == "verified" and .theorem == "App.result : App.Claim App.program"
      and .replayed == ["Imported","Spec","Properties","Provider","Proof","TerminalAudit"])
    | {status, theorem, replayed}'
}
tail -n 1 "$work/log" | check_replay

# Reproduce the edit in the recording. Only the imported implementation may change.
header=vendor/boost/spirit/home/support/char_encoding/ascii.hpp
cp "$header" "$work/original.hpp"
sha256sum verification/catalog/{Spec,Proof,Provider,Properties,Imported}.lean > "$work/original.sha256"
expect_status() {
  local expected_exit=$1 expected_status=$2 actual=0
  shift 2
  "$sdk/bin/theseus" "$@" --json > "$work/response" || actual=$?
  if [[ $actual != "$expected_exit" ]] ||
      ! jq -e --arg expected "$expected_status" '.status == $expected' "$work/response" >/dev/null; then
    cat "$work/response" >&2
    echo "Expected $expected_status (exit $expected_exit) for $*, got exit $actual" >&2
    return 1
  fi
  echo "$* -> $expected_status"
}
refresh_import() {
  expect_status 1 stale generate
  expect_status 0 generated generate --apply
  expect_status 1 stale verify --target catalog
  expect_status 0 locked lock --update-source
}

grep -qF 'return ch >= 0 && ch <= 127;' "$header"
sed -i 's/ch <= 127;/ch <= 128;/' "$header"
cmake --build build
rc=0
./build/catalog || rc=$?
test "$rc" = 1
expect_status 1 stale replay --target catalog
refresh_import
expect_status 1 lean_error verify --target catalog
jq -e 'any(.diagnostics[]; .fileName == "Provider.lean" and .pos.line == 36 and
  (.data | contains("128")))' "$work/response"

cp "$work/original.hpp" "$header"
cmake --build build
./build/catalog
refresh_import
sha256sum -c "$work/original.sha256"
"$sdk/bin/theseus" replay --target catalog --json | check_replay
