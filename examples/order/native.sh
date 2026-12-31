#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
if [[ $# == 0 ]]; then set -- clang++ g++; fi
for cxx in "$@"; do
  "$cxx" --version | sed -n '1p'
  for source in blur.cpp sequenced.cpp; do
    for opt in -O0 -O2; do
      "$cxx" -std=c++20 -fno-lto -Wall -Wextra -Wpedantic -Werror "$opt" \
        "$source" exhaustive.cpp -o "$work/check"
      printf '%-14s %s  ' "$source" "$opt"
      "$work/check"
    done
  done
done
