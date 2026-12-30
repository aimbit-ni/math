#!/usr/bin/env bash
# SPDX-License-Identifier: MIT
set -euo pipefail
cd "$(dirname "$0")"
flags=(-O3 -std=c++17 -Wall -Wextra -Werror)
if [[ -f /opt/homebrew/include/boost/multiprecision/cpp_bin_float.hpp ]]; then
    flags+=(-isystem /opt/homebrew/include)
fi
"${CXX:-c++}" "${flags[@]}" compare_positional.cpp -o compare_positional
tmp="$(mktemp ./results.txt.XXXXXX)"
trap 'rm -f "$tmp"' EXIT
./compare_positional > "$tmp"
chmod 644 "$tmp"
mv "$tmp" results.txt
cat results.txt
