"""Check integer histogram tests against literal subset expansion and priced raw words."""
from collections import deque
from fractions import Fraction
from heapq import heappop, heappush
from itertools import product
from random import Random


def power_tests(m):
    out = []
    d, p = m, 2
    while p <= d:
        n = 1
        while d % p == 0:
            n *= p
            d //= p
            out.append((p, n))
        p += 1
    return out


def active(counts, p, n):
    hist = [sum(counts[j::n]) for j in range(n)]
    return any(hist[j] != hist[(j + n // p) % n] for j in range(n))


def move(counts, row):
    nxt = [0] * len(row)
    for i, value in enumerate(counts):
        nxt[row[i]] += value
    return tuple(nxt)


def profile(m, actions, prune):
    """The unpruned version enumerates count vectors and supplies a separate oracle."""
    tests = power_tests(m)
    prices = {}
    heap = [(0, (1,) * m)]
    seen = set()
    basis = {}
    while heap:
        cost, counts = heappop(heap)
        if counts in seen:
            continue
        seen.add(counts)
        if prune:
            vec = list(map(Fraction, counts))
            for j in sorted(basis):
                if vec[j]:
                    a = vec[j]
                    vec = [x - a * y for x, y in zip(vec, basis[j])]
            if not any(vec):
                continue
            pivot = next(j for j, x in enumerate(vec) if x)
            basis[pivot] = [x / vec[pivot] for x in vec]
        for p, n in tests:
            if active(counts, p, n):
                prices.setdefault((p, n), cost)
        if len(prices) == len(tests):
            break
        for row, price in actions:
            nxt = move(counts, row)
            if nxt not in seen:
                heappush(heap, (cost + price, nxt))
    return prices


def direct_cover(m, rows, targets):
    tests = power_tests(m)
    counts = [[b.count(i) for i in range(m)] for b in rows]
    passes = all(any(active(v, p, n) for v in counts) for p, n in tests)
    def expands(mask):
        k = bin(mask).count("1")
        return any(sum((mask >> ((x + t) % m)) & 1 for x in row) > k
                   for row in rows for t in range(m))
    if not passes:
        p, n = next((p, n) for p, n in tests if not any(active(v, p, n) for v in counts))
        witness = sum(1 << x for x in range(m) if x % n < n // p)
        assert not expands(witness)
    assert passes == all(expands(s) for s in targets)
    return passes


def noncyclic(moduli, rng):
    points = list(product(*(range(n) for n in moduli)))
    index = {x: i for i, x in enumerate(points)}
    m = len(points)
    sums = [[index[tuple((a + b) % n for a, b, n in zip(x, y, moduli))]
             for y in points] for x in points]
    quotients = []
    for p, n in power_tests(m):
        for coeff in product(range(n), repeat=len(moduli)):
            if any(a * b % n for a, b in zip(coeff, moduli)):
                continue
            values = [sum(a * b for a, b in zip(coeff, x)) % n for x in points]
            if len(set(values)) == n:
                quotients.append((p, n, values))
    rows_to_test = [[(1, *range(1, m))], [tuple(range(m))]]
    rows_to_test.extend([[tuple(rng.randrange(m) for _ in points) for _ in range(2)]
                         for _ in range(5)])
    for rows in rows_to_test:
        missing = []
        for p, n, values in quotients:
            if not any(active([sum(values[x] == j for x in row) for j in range(n)], p, n)
                       for row in rows):
                missing.append((p, n, values))
        def grows(s):
            k = bin(s).count("1")
            return any(sum((s >> shift[x]) & 1 for x in row) > k
                       for row in rows for shift in sums)
        assert (not missing) == all(grows(s) for s in range(1, (1 << m) - 1))
        for p, n, values in missing:
            witness = sum(1 << i for i, z in enumerate(values) if z < n // p)
            assert not grows(witness)


def remote(q, t):
    m = 2 * q
    cycle = tuple((x + 1) % m for x in range(m))
    b = (2, *range(1, m))
    f = (q, *range(1, m))
    assert profile(m, [(cycle, 1), (b, 1), (f, t)], True) == {(q, q): 1, (2, 2): t}
    # In phase coordinates explicitly prepend the cheapest allowed expanding action.
    target = {0}
    words = deque()
    while len(target) < m:
        chosen = None
        for name, row in (("b", b), ("f", f)):
            for j in range(m):
                larger = {x for x in range(m) if (row[x] + j) % m in target}
                if len(larger) > len(target):
                    chosen = (name, j, larger)
                    break
            if chosen is not None:
                break
        name, j, target = chosen
        words.appendleft((name, j))
    # Use 0..t-1 for core, t-1+i for exterior phase i.
    def rotate(x):
        phase = 0 if x < t else x - t + 1
        p = (phase + 1) % m
        return t - 1 + p if p else 0
    image = {rotate(x) for x in range(t + m - 1)}
    length = 1
    expensive = 0
    for name, j in words:
        if name == "f":
            for i in range(t - 1):
                image = {x + 1 if x == i else x for x in image}
            image = {t - 1 + q if x == t - 1 else x for x in image}
            length += t
            expensive += 1
        else:
            image = {t + 1 if x < t else x for x in image}
            length += 1
        for _ in range(j):
            image = {rotate(x) for x in image}
        length += j
    assert len(image) == expensive == 1 and length <= 1 + (m - 1)**2 + m - 2 + t
    return length


def main():
    rng = Random(3607)
    checked = 0
    for m in (4, 6, 8, 9, 10, 12):
        for _ in range(10):
            rows = [tuple(rng.randrange(m) for _ in range(m)) for _ in range(2)]
            direct_cover(m, rows, range(1, (1 << m) - 1))
            cycle = tuple((x + 1) % m for x in range(m))
            actions = [(cycle, 1), (rows[0], 5), (rows[1], 2)]
            assert profile(m, actions, True) == profile(m, actions, False)
            checked += 1
    # Verify the count of sizes above each possible price, including repeated prices.
    for m in range(2, 350):
        tests = power_tests(m)
        prices = {(p, n): rng.randrange(1, 9) for p, n in tests}
        primes = sorted({p for p, _ in tests})
        for z in range(9):
            divisor = 1
            for p in primes:
                divisor *= p**sum(prices[t] <= z for t in tests if t[0] == p)
            count = 0
            for k in range(1, m):
                quotas = {p: sum(k % n == 0 for a, n in tests if a == p) for p in primes}
                count += all(sum(prices[t] <= z for t in tests if t[0] == p) <= quotas[p]
                             for p in primes)
            assert count == m // divisor - 1
    print(f"{checked} direct cyclic-menu comparisons and independent shortest-price comparisons")
    print("Layer counts verified for all m=2..349 at nine prices")
    for moduli in ((2, 2, 3), (4, 2), (3, 3)):
        noncyclic(moduli, rng)
    print("Direct checks on C2 x C2 x C3, C4 x C2 and C3 x C3")
    for q, t in ((3, 28), (5, 126), (7, 344), (11, 1332)):
        print("states, one-gate raw word:", t + 2*q - 1, remote(q, t))


if __name__ == "__main__":
    main()
