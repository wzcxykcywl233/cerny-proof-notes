#!/bin/sh
# Run from any directory. All compiled binaries and intermediate menus are temporary.
set -eu
dir=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
work=$(mktemp -d)
echo "Replay directory $work"
cxx=${CXX:-c++}
"$cxx" -O3 -std=c++17 "$dir/d1_five_pool.cpp" -o "$work/five"
"$cxx" -O3 -std=c++17 "$dir/d1_five_deep.cpp" -o "$work/deep"
"$cxx" -O3 -std=c++17 "$dir/d1_raw_lifts.cpp" -o "$work/raw"
"$work/deep"
"$work/five" three-special
for j in 1 2 3 4; do
    case "$j" in
        1|2) orbit_counts="2 3 4 5" ;;
        3) orbit_counts="2 3" ;;
        4) orbit_counts="2" ;;
    esac
    for g in $orbit_counts; do
        base=$work/pool-$j-$g
        "$work/five" "$j" "$g" > "$base.log"
        tail -n 1 "$base.log"
        case "$j-$g" in
            1-3|1-4|1-5|2-4|2-5)
                "$work/raw" lift "$j" "$base.log" "$base-0.txt"
                for k in 1 2 3; do
                    previous=$((k-1))
                    "$work/raw" gate "$j" "$k" "$base-$previous.txt" "$base-$k.txt"
                done
                if [ -s "$base-3.txt" ]; then
                    echo "Unresolved physical menus in $base-3.txt" >&2
                    exit 1
                fi
                ;;
        esac
    done
done
echo "Every physical branch fits 100"
