#!/bin/sh
set -eu
dir=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
tmp=$(mktemp -d)
"${CXX:-c++}" -O3 -std=c++17 "$dir/six_fixed_menu.cpp" -o "$tmp/verify"
"$tmp/verify" 15 > "$tmp/cpp.log"
diff -u "$dir/six_fixed_menu.log" "$tmp/cpp.log"
python3 "$dir/core_menu_graph_audit.py" 15
