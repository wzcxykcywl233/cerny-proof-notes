#!/bin/sh
set -eu
cd "$(dirname "$0")"
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT HUP INT TERM
for name in ten_long_signed_check ten_long_gates_check ten_quotient_check ten_separators_check ten_shallow_signed_check ten_depth_two_shallow_check; do
  c++ -O3 -std=c++17 "$name.cpp" -o "$work/$name"
done
python3 ten_four_point_head_check.py
for mode in two uniform saturated; do "$work/ten_long_signed_check" "$mode"; done
"$work/ten_long_gates_check"
for mode in quotient outside; do "$work/ten_quotient_check" "$mode"; done
for mode in three bridge; do "$work/ten_shallow_signed_check" "$mode"; done
for b in 2 3 4; do
  for mode in 1 2; do "$work/ten_separators_check" "$b" "$mode"; done
done
"$work/ten_separators_check" 4 3
for b in 2 3 4; do
  for inner in 0 1 2 3; do "$work/ten_depth_two_shallow_check" "$b" "$inner"; done
done
