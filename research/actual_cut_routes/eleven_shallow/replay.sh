#!/bin/sh
set -eu
cd "$(dirname "$0")"
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT HUP INT TERM
c++ -std=c++17 -O3 eleven_depth_two_check.cpp -o "$work/check"
for orbits in 2 3 4 5; do
  for depth in 0 1 2 3; do
    "$work/check" "$orbits" "$depth"
  done
done
