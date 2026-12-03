#!/bin/sh
set -eu
dir=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
tmp=$(mktemp -d)
echo "Replay directory $tmp"
cxx=${CXX:-c++}
for tool in ten_five_pools ten_five_signatures ten_raw_gates ten_physical_pin ten_transversal; do
    "$cxx" -O3 -std=c++17 "$dir/$tool.cpp" -o "$tmp/$tool"
done
cd "$tmp"
for j in 1 2 3; do
    case "$j" in 3) orbits=2 ;; *) orbits="2 3 4 5" ;; esac
    for g in $orbits; do
        label=$j-$g
        ./ten_five_pools "$j" "$g" 2 > "fm$label"
        ./ten_raw_gates lift 0 "$j" "fm$label" "pre$label"
        python3 "$dir/ten_zero_feasible.py" "$j" "pre$label" "live$label"
        ./ten_raw_gates gate 0 "$j" 1 "live$label" "one$label"
        ./ten_raw_gates gate 0 "$j" 2 "one$label" "two$label"
        ./ten_physical_pin gate 0 "$j" 0 "two$label" "pp$label"
        ./ten_raw_gates gate 0 "$j" 3 "pp$label" "end$label"
        if test -s "end$label"; then echo "residuals in $tmp/end$label" >&2; exit 1; fi
    done
done
for k in 0 1 2 6 9 11; do
    ./ten_five_signatures "$k" 12 > "sign$k"
    tail -1 "sign$k"
    ./ten_transversal 0 6 sig "sign$k" > "lift$k"
    tail -1 "lift$k"
    if ! tail -1 "lift$k" | grep -q 'bad 0$'; then exit 1; fi
done
echo "Every ten-state first-depth-zero branch passed"
