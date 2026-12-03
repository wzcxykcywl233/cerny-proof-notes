#!/bin/sh
set -eu
dir=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
tmp=$(mktemp -d)
for f in finite_graph_cores core_audit nested_cores same_label_audit; do
  "${CXX:-c++}" -O2 -std=c++17 "$dir/$f.cpp" -o "$tmp/$f"
  "$tmp/$f" > "$tmp/$f.log"
  diff -u "$dir/$f.log" "$tmp/$f.log"
done
echo 'Both enumeration pairs agree with their recorded bounds'
