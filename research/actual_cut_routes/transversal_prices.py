"""Verify pair-layer bounds from original maps. No third-party dependencies."""
from collections import deque
from itertools import combinations, combinations_with_replacement, product
from math import comb
import sys


def cross(sizes):
    n = sum(sizes)
    return comb(n, 2) - sum(comb(b, 2) for b in sizes)


def balanced(n, r):
    q, a = divmod(n, r)
    return [q] * (r - a) + [q + 1] * a


def fibre_cap(sizes):
    n = sum(sizes)
    d = len(sizes)
    if d < 2:
        return 0
    x, y = sorted(sizes)[:2]
    return cross(sizes) - max(0, x - 1, x * y - (n - d + 1))


def shapes(n, r, low=1):
    if r == 1:
        if n >= low:
            yield (n,)
        return
    for a in range(low, n // r + 1):
        for tail in shapes(n-a, r-1, a):
            yield (a,) + tail


def debts(n, rows, v):
    pairs = list(combinations(range(n), 2))
    # Distances for physically merging each pair and distances to v's kernel.
    rev = {p: [] for p in pairs}
    direct = []
    for p in pairs:
        i, j = p
        for a in rows:
            q = tuple(sorted((a[i], a[j])))
            if q[0] == q[1]:
                direct.append(p)
            else:
                rev[q].append(p)
    def bfs(starts):
        ds = {p: 0 for p in starts}
        todo = deque(ds)
        while todo:
            p = todo.popleft()
            for q in rev[p]:
                if q not in ds:
                    ds[q] = ds[p] + 1
                    todo.append(q)
        return ds
    physical = bfs(direct)
    if len(physical) < len(pairs):
        return False
    kernel = [p for p in pairs if v[p[0]] == v[p[1]]]
    diagonal = (-1, -1)
    rev[diagonal] = direct
    hit = bfs(kernel + [diagonal])
    del hit[diagonal]
    assert len(hit) == len(pairs)
    sizes = [v.count(x) for x in set(v)]
    r = len(sizes)
    if r > 1:
        x, y = sorted(sizes)[:2]
        assert sum(1 for k in hit.values() if k == 1) >= x
        l = n-r+1
        hard = set(p for p in pairs if hit[p] > l)
        assert len(hard) <= cross(sizes)-x*y
        assert len(hard) <= cross(balanced(n, r-1))
        for subset in combinations(range(n), r):
            assert any(p not in hard for p in combinations(subset, 2))
    return True


if __name__ == "__main__":
    n = int(sys.argv[1]) if len(sys.argv)>1 else 4
    rows = list(product(range(n), repeat=n))
    seen = tested = 0
    for a, b in combinations_with_replacement(rows, 2):
        ab = tuple(b[q] for q in a)
        ba = tuple(a[q] for q in b)
        if debts(n, (a, b), a):
            seen += 1
            for v in set((a, b, ab, ba)):
                debts(n, (a, b), v)
                tested += 1
    print("Synchronizing unordered binary tables:", seen, "distinct word probes within tables:", tested)
    for n in (25, 50, 100):
        m = max(fibre_cap(s) for r in range(2,6) for s in shapes(n,r))
        b = fibre_cap(balanced(n,5))
        budget = (n-1)**2-7*n+24
        print(n, "tail offsets:", m, b, "prefix budgets:", (budget-m)//9, (budget-b)//9)
