"""Exact fractional-colour and raw-word checks, using only the standard library."""
from collections import deque
from fractions import Fraction
from functools import lru_cache
from itertools import combinations
from math import isqrt
from random import Random


@lru_cache(None)
def fractional(r, edges):
    # Primal simplex for the fractional-clique LP, with Bland pivot choices.
    masks = [(1 << x) | (1 << y) for x, y in edges]
    inds = [s for s in range(1, 1 << r) if all(s & m != m for m in masks)]
    maximal = [s for s in inds if all(s == t or s & t != s for t in inds)]
    size = r + len(maximal)
    base = list(range(r, size))
    cols = []
    for i, s in enumerate(maximal):
        row = [int(bool(s & (1 << j))) for j in range(r)]
        row += [int(i == t) for t in range(len(maximal))] + [1]
        cols.append(list(map(Fraction, row)))
    obj = list(map(Fraction, [-1]*r + [0]*(size+1-r)))
    while min(obj[:-1]) < 0:
        j = next(j for j in range(size) if obj[j] < 0)
        _, _, i = min((row[-1]/row[j], base[i], i) for i, row in enumerate(cols) if row[j] > 0)
        pivot = [x/cols[i][j] for x in cols[i]]
        for h, row in enumerate(cols):
            if h != i and row[j]:
                cols[h] = [a-row[j]*b for a,b in zip(row, pivot)]
        cols[i] = pivot
        obj = [a-obj[j]*b for a,b in zip(obj,pivot)]
        base[i] = j
    return obj[-1]


def local_check(rows):
    r = len(rows[0])
    pairs = list(combinations(range(r), 2))
    edge_next = {p: {tuple(sorted((a[p[0]],a[p[1]]))) for a in rows} for p in pairs}
    count = refined = 0
    for k in range(2, r+1):
        for S in combinations(range(r), k):
            edges = set(combinations(S, 2))
            values = []
            for depth in range(1 + len(pairs)):
                if any(x == y for x,y in edges):
                    break
                value = fractional(r, tuple(sorted(edges)))
                values.append(value)
                if depth == r-k+1:
                    assert value > k
                if depth >= r-1:
                    assert value > values[depth-(r-1)]
                    count += 1
                refined += int(value.denominator > 1)
                edges |= set().union(*(edge_next[p] for p in edges))
            else:
                raise AssertionError('no collision')
    return count, refined


def label_route(n, start, target):
    todo = deque([start])
    words = {start: ()}
    while todo:
        cur = todo.popleft()
        if cur == target:
            return words[cur]
        for j in range(n-1):
            nxt = tuple(j + (x == j) if x in (j,j+1) else x for x in cur)
            if nxt not in words:
                words[nxt] = words[cur] + (j,)
                todo.append(nxt)
    raise AssertionError('unreachable label pair')


def paley(p, g, d):
    n, c = isqrt(p), isqrt(p)*p
    size = c+d
    sq = {i*i % p for i in range(1,p)}
    scale = pow(g, 2, p)
    assert {pow(scale, i, p) for i in range((p-1)//2)} == sq
    rows = []
    for j in range(n-1):
        rows.append(tuple((j+int(i == j) if i in (j,j+1) else i)*p+x
                          for i in range(n) for x in range(p)) + ((1 if j==0 else 0)*p,)*d)
    shift, mult = len(rows), len(rows)+1
    rows += [tuple(i*p+(x+1)%p for i in range(n) for x in range(p))+(0,)*d,
             tuple(i*p+(x*scale)%p for i in range(n) for x in range(p))+(0,)*d]
    fold = {}
    for diff in (1,g):
        fold[diff] = len(rows)
        rows.append(tuple(0 if i==diff else i for i in range(c))+(0,)*d)
    exit_row, march, retract = len(rows), len(rows)+1, len(rows)+2
    rows += [tuple(c if x==0 else x for x in range(size)),
             tuple(range(c)) + tuple(range(c+1,size)) + (p,),
             tuple(range(c)) + (0,)*d]
    assert all(len(set(row)) < size for row in rows)
    common = (exit_row,) + (march,)*d + (retract,)
    def read(S, word):
        for a in word:
            S = [rows[a][x] for x in S]
        return S
    projected = read(range(c), common)
    assert sum(x//p == 1 for x in projected) == p+1
    # The two nonzero difference orbits each have clique number < n.
    def clique(candidates, k):
        if k <= 0:
            return True
        for j,x in enumerate(candidates):
            if len(candidates)-j < k:
                break
            if clique([y for y in candidates[j+1:] if (y-x) % p in sq], k-1):
                return True
        return False
    assert not clique(list(range(p)), n)
    # A common tag-changing word, with a separate reachable edge chosen for each input.
    @lru_cache(None)
    def tags(a,b):
        return label_route(n, (a,b), (0,1))
    def place(x,y):
        delta = (y-x) % p
        target = 0 if not delta else (1 if delta in sq else g)
        exponent = next(j for j in range((p-1)//2) if delta * pow(scale,j,p) % p == target)
        return (shift,)*((-x)%p) + (mult,)*exponent, target
    def merge(i,j):
        a,x = divmod(i,p)
        b,y = divmod(j,p)
        if a != b:
            move, target = place(x,y)
            w = tags(a,b) + move + common
            i,j = read([i,j], w)
        else:
            w = ()
        if i != j:
            a,x = divmod(i,p)
            b,y = divmod(j,p)
            assert a == b
            move,target = place(x,y)
            w += tuple(range(a-1,-1,-1)) + move + (fold[target],)
        return w
    maxcost = 0
    for i,j in combinations(range(c),2):
        w = merge(i,j)
        result = read([i,j],w)
        assert result[0] == result[1]
        maxcost = max(maxcost,len(w))
    S = set(read(range(size), (retract,)))
    length, segments = 1, 0
    while len(S) > 1:
        w = merge(min(S), max(S))
        T = set(read(S, w))
        assert len(T) < len(S) and max(T) < c
        S = T
        length += len(w)
        segments += 1
    return c, maxcost, length, segments


if __name__ == '__main__':
    rng = Random(331)
    long_layers = fractional_layers = 0
    for r in (4,5,6,7):
        cyc = tuple((x+1)%r for x in range(r))
        unit = tuple(list(range(r-1))+[0])
        for rows in [(cyc,unit)] + [(cyc,unit,tuple(rng.randrange(r) for _ in range(r))) for _ in range(3)]:
            a,b = local_check(rows)
            long_layers += a
            fractional_layers += b
    assert long_layers and fractional_layers
    print('strict extra growth layers', long_layers, 'nonintegral graph layers', fractional_layers)
    for p,g in ((17,3),(29,2),(37,2),(41,6)):
        print('Paley p, core size, max constructed pair length, total, operations', p, paley(p,g,2))
