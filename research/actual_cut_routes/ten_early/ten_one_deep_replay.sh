#!/bin/sh
set -eu
dir=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
tmp=$(mktemp -d)
echo "Replay directory $tmp"
for a in ten_zero_middle ten_five_pools ten_raw_gates ten_physical_pin ten_quotient_signatures ten_cycle_lift ten_five_signatures ten_transversal; do
  "${CXX:-c++}" -O3 -std=c++17 "$dir/$a.cpp" -o "$tmp/$a"
done
cd "$tmp"
for i in 0 1; do
  ./ten_zero_middle "$i" 0 1 > "zero$i"
  ./ten_physical_pin gate 1 0 1 "zero$i" "za$i"
  ./ten_raw_gates gate 1 0 2 "za$i" "zb$i"
  ./ten_raw_gates gate 1 0 3 "zb$i" "zc$i"
  test ! -s "zc$i"
done
for j in 8 5 4 10; do
  ./ten_five_signatures "$j" 12 > "w$j"
  tail -1 "w$j"
  ./ten_transversal 1 3 sig "w$j" > "s$j"
  tail -1 "s$j"
  if test "$j" != 4; then tail -1 "s$j" | grep -q 'bad 0$'; fi
done
python3 - <<'PY'
p=open('s4').read().splitlines()
expect=['unresolved 586:6,'+str(c)+':8,586:5, y'+str(y)+' b01234' for y,c in enumerate([430,2931,2935,2955,3055])]
assert p[:-1]==expect and p[-1]=='menus 26940 physical 16164000 bad 5',p
PY
./ten_cycle_lift > cycle
cat cycle
grep -q '0 unpaid$' cycle
./ten_five_pools 3 2 3 > pt
./ten_raw_gates lift 1 3 pt yr
./ten_physical_pin gate 1 3 1 yr end
test ! -s end
for i in 0 1 2; do
  ./ten_quotient_signatures "$i" 10 > "sq$i"
  tail -1 "sq$i"
  tail -1 "sq$i" | grep -q 'bad0 max81$'
done
echo 'All ten-state branches in ten_one_deep.md passed'
