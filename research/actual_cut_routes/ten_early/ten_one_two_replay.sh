#!/bin/sh
set -eu
src=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
tmp=$(mktemp -d)
echo "Replay directory $tmp"
for a in ten_refined_five_pools ten_list_six_lifts ten_two_letter_lifts ten_graph_gates; do
  "${CXX:-c++}" -O3 -std=c++17 "$src/$a.cpp" -o "$tmp/$a"
done
cd "$tmp"
for k in 2 3 4 5; do
 ./ten_refined_five_pools 2 "$k" 3 > "pool$k"
 tail -1 "pool$k"
 ./ten_list_six_lifts 1 2 pool "pool$k" > "five$k"
 tail -1 "five$k"
 ./ten_two_letter_lifts "five$k" > "phys$k"
 ./ten_graph_gates "phys$k" 1 "$k" > "end$k"
 test ! -s "end$k"
done
echo 'Every ten-state first-one second-two branch passed'
