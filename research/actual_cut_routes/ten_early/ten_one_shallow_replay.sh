#!/bin/sh
set -eu
src=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
tmp=$(mktemp -d)
echo "Replay directory $tmp"
for a in ten_five_pools ten_raw_gates ten_physical_pin; do
  "${CXX:-c++}" -O3 -std=c++17 "$src/$a.cpp" -o "$tmp/$a"
done
cd "$tmp"
for g in 2 3 4 5; do
 ./ten_five_pools 1 "$g" 3 > "five$g"
 ./ten_raw_gates lift 1 1 "five$g" "raw$g"
 ./ten_physical_pin gate 1 1 0 "raw$g" "zero$g"
 ./ten_raw_gates gate 1 1 1 "zero$g" "one$g"
 ./ten_raw_gates gate 1 1 2 "one$g" "two$g"
 ./ten_raw_gates gate 1 1 3 "two$g" "three$g"
 test ! -s "three$g"
done
echo 'Every ten-state first-one second-one branch passed'
