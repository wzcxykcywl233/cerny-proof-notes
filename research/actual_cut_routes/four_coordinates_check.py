"""Verify the four-coordinate obstruction and every pair that resolves it."""
from itertools import combinations, product

hard = []
for z in product(range(-1, 4), repeat=4):
    if sum(z) == 0 and min(sum(v > 0 for v in z), sum(v < 0 for v in z)) >= 2:
        hard.append(z)
assert len(hard) == 6
count = 0
for x, y in combinations(hard, 2):
    z = tuple(a + b for a, b in zip(x, y))
    if not any(z):
        continue
    assert sorted(z) == [-2, 0, 0, 2]
    neg, pos = z.index(-2), z.index(2)
    for cut in product((0, 1), repeat=4):
        if not cut[neg] and cut[pos]:
            assert max(sum(a*b for a, b in zip(v,cut)) for v in (x,y)) > 0
    count += 1
assert count == 12
print(len(hard), "obstruction rows;", count, "independent unordered pairs checked")
