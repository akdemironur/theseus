#!/usr/bin/env bash
# Exercise the installed interpreter on a call through an alias and a catch.
set -euo pipefail
project=$(mktemp -d)
cat > "$project/smoke.cpp" <<'CPP'
void bump(int& x) { x += 1; throw 7; }
int main() {
    int x = 34;
    try { bump(x); } catch (int y) { return x + y; }
    return 0;
}
CPP
output=$("${1:?pass the installed SDK directory}/bin/theseus" "$project/smoke.cpp")
printf '%s\n' "$output"
test "$output" = 'ok 42'
