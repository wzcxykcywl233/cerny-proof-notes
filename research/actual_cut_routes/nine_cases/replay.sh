#!/bin/sh
set -eu
cd "$(dirname "$0")"
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT HUP INT TERM
c++ -O3 -std=c++17 nine_first_signed_check.cpp -o "$work/first"
c++ -O3 -std=c++17 nine_long_weighted_check.cpp -o "$work/long"
"$work/first" three
"$work/first" five
python3 nine_cycle_raw_step.py
"$work/long" two-four
"$work/long" three-four
"$work/long" two-five
