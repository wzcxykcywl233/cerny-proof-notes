#!/bin/sh
set -eu
dir=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
tmp=$(mktemp -d)
cxx=${CXX:-c++}
"$cxx" -std=c++17 -O3 "$dir/d2_deep_signatures.cpp" -o "$tmp/signatures"
"$cxx" -std=c++17 -O3 "$dir/d2_deep_sheets.cpp" -o "$tmp/sheets"
"$cxx" -std=c++17 -O3 "$dir/d2_deep_four_pool.cpp" -o "$tmp/pools"
for name in outside quotient stable two three exception four five saturated; do
    "$tmp/signatures" "$name" "$tmp/$name.txt"
    case "$name" in
        exception|four|five|saturated) "$tmp/sheets" "$name" "$tmp/$name.txt" ;;
    esac
done
"$tmp/pools" 4 2 > "$tmp/pools.log"
tail -1 "$tmp/pools.log"
echo "All eleven-state deep branches passed"
