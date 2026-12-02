"""Replay absolute state sets. Compute all-pair distances and the upper target's inverse BFS."""
from collections import deque
from itertools import combinations
from random import Random


def table(m, offsets):
    ell = m - 1
    a = list(range(1, m)) + [0] + list(range(m + 1, m + ell)) + [m]
    b = list(range(m - 1)) + [m + ell - 1]
    b += [i + offsets[i] for i in range(ell - 1)] + [m - 1]
    return (tuple(a), tuple(b))


def phase(x, m):
    if x < m:
        return x
    if x == 2 * m - 2:
        return m - 1
    return x - m


def span_left(S, m):
    site = sorted({phase(x, m) for x in S})
    gap, left = max((site[i] - site[i - 1] if i else m + site[0] - site[-1], site[i])
                    for i in range(len(site)))
    return m - gap, left


def pair_distances(A, m):
    n = len(A[0])
    pairs = list(combinations(range(n), 2))
    pred = {p: [] for p in pairs}
    dist = {}
    todo = deque()
    for p in pairs:
        for f in A:
            x, y = f[p[0]], f[p[1]]
            if x == y:
                if p not in dist:
                    dist[p] = 1
                    todo.append(p)
            else:
                pred[tuple(sorted((x, y)))].append(p)
    while todo:
        p = todo.popleft()
        for q in pred[p]:
            if q not in dist:
                dist[q] = dist[p] + 1
                todo.append(q)
    assert len(dist) == len(pairs)
    hard_pair = (0, m // 2)
    assert dist[hard_pair] >= (m // 2 + 1) * (m // 2 - 1)
    seen = {hard_pair}
    todo = deque(seen)
    while todo:
        target = todo.popleft()
        for source in pred[target]:
            if source not in seen:
                seen.add(source)
                todo.append(source)
    assert len(seen) == len(pairs)
    return dist


def inverse_cost(A, m):
    n = len(A[0])
    fibers = [[0] * n for _ in A]
    for j, f in enumerate(A):
        for x, y in enumerate(f):
            fibers[j][y] |= 1 << x
    U = ((1 << n) - 1) ^ ((1 << m) - 1)
    todo = deque([(U, 0)])
    seen = {U}
    while todo:
        s, level = todo.popleft()
        if bin(s).count("1") > n - m:
            return level
        pts = []
        tmp = s
        while tmp:
            bit = tmp & -tmp
            pts.append(bit.bit_length() - 1)
            tmp ^= bit
        for row in fibers:
            u = 0
            for y in pts:
                u |= row[y]
            if u not in seen:
                seen.add(u)
                todo.append((u, level + 1))
    raise AssertionError("target cannot be expanded")


def audit_rank_only(rows, m, distances):
    """Check reachable hard representatives of every lower rank and every possible next letter."""
    full = frozenset(range(m))
    seen = {full}
    queue = deque(seen)
    while queue:
        source = queue.popleft()
        assert sum(x >= m for x in source) <= 1
        for row in rows:
            target = frozenset(row[x] for x in source)
            assert len(source) - len(target) <= 1
            if target not in seen:
                seen.add(target)
                queue.append(target)
    for k in range(2, m + 1):
        hard = frozenset(j * m // k for j in range(k))
        assert hard in seen
        first_drop = min(distances[pair] for pair in combinations(sorted(hard), 2))
        assert first_drop >= (m // 2 + 1) * (m // k - 1)
    return len(seen)


def audit_remaining_cost(rows, m):
    """Exact distances to singletons, with independent full-subset transitions."""
    n = len(rows[0])
    masks = 1 << n
    parents = [[] for _ in range(masks)]
    for row in rows:
        outputs = [0] * masks
        for subset in range(1, masks):
            bit = subset & -subset
            outputs[subset] = outputs[subset ^ bit] | (1 << row[bit.bit_length() - 1])
            parents[outputs[subset]].append(subset)
    dist = {1 << x: 0 for x in range(n)}
    queue = deque(dist)
    while queue:
        target = queue.popleft()
        for source in parents[target]:
            if source not in dist:
                dist[source] = 1 + dist[target]
                queue.append(source)
    assert len(dist) == masks - 1
    for subset, cost in dist.items():
        points = [x for x in range(n) if subset & (1 << x)]
        width = span_left(points, m)[0]
        assert (m // 2 + 1) * (width - 1) <= cost <= 4 + (2 * m + 1) * (width + 1)
    return len(dist)


class Replay:
    def __init__(self, table_rows, start, m):
        self.rows = table_rows
        self.S = set(start)
        self.m = m
        self.last_height = span_left(start, m)[0]
        self.since = 0
        self.cost = 0
        self.drop_costs = []

    def read(self, word):
        for a in word:
            before = len(self.S)
            self.S = {self.rows[a][x] for x in self.S}
            self.cost += 1
            self.since += 1
            if len(self.S) < before:
                height = span_left(self.S, self.m)[0]
                unit = 2 * self.m + 1
                assert self.since <= unit + 4 + unit * (self.last_height - height)
                self.last_height = height
                self.drop_costs.append(self.since)
                self.since = 0

    def move(self, x):
        m = self.m
        j = (m - 1 - x) % m
        old = self.S
        self.read([0] * j + [1] + [0] * m + [1])
        expect = {(y + j + (y == x)) % m for y in old}
        assert self.S == expect
        return j


def layers(A, m, s, dists):
    k = m // s
    p = Replay(A, range(len(A[0])), m)
    p.read([1, 0, 1, 1])
    assert p.S == set(range(m))
    offset = 0
    for start in range(0, m, s):
        for i in range(start, start + s - 1):
            offset = (offset + p.move((i + offset) % m)) % m
    assert p.S == {(s * j - 1 + offset) % m for j in range(1, k + 1)}
    witnesses = []
    while len(p.S) > 1:
        before = p.S.copy()
        rank = len(before)
        exact = min(dists[tuple(sorted(pair))] for pair in combinations(before, 2))
        h, left = span_left(before, m)
        for step in range(s):
            j = p.move(left)
            left = (left + j + 1) % m
            assert len(p.S) == rank - (step == s - 1)
        h2 = span_left(p.S, m)[0]
        assert h - h2 == s
        used = p.drop_costs[-1]
        assert (s - 1) * (m // 2 + 1) <= exact <= used <= (2 * m + 1) * s
        witnesses.append((exact, used))
    return witnesses


def main():
    rng = Random(2711)
    cases = paths = tested_pairs = 0
    for m in [8, 9, 10, 12, 16, 25, 36, 49, 64, 81]:
        c = m // 2
        offsets = [int(i >= c) for i in range(m - 2)]
        for trial in range(2):
            if trial:
                offsets = [rng.randrange(2) if i >= c else 0 for i in range(m - 2)]
            A = table(m, offsets)
            if m == 8 and trial == 0:
                print("Exact remaining costs verified on all nonempty subsets:", audit_remaining_cost(A, m))
            dist = pair_distances(A, m)
            tested_pairs += len(dist)
            if m == 64 and trial == 0:
                print("Pairs reaching the same hard pair:", len(dist), "its exact merge cost:", dist[0, m // 2])
            for s in range(2, m):
                if m % s == 0:
                    witnesses = layers(A, m, s, dist)
                    cases += len(witnesses)
                    if m in (16, 36, 64, 81) and s * s == m and not trial:
                        print("m", m, "long segments (shortest possible, constructed)", witnesses)
            for _ in range(20):
                start = {x for x in range(2 * m - 1) if rng.randrange(3) == 0} or {0}
                trace = Replay(A, start, m)
                trace.read([1, 0, 1, 1])
                while len(trace.S) > 1:
                    h, left = span_left(trace.S, m)
                    trace.move(left)
                    assert span_left(trace.S, m)[0] < h
                paths += 1
            if m <= 10:
                assert audit_rank_only(A, m, dist) >= (1 << m) - 1
                ans = inverse_cost(A, m)
                assert ans >= 2 + (c + 2) * (c // 2)
                if not trial:
                    print("m", m, "hard upper target exact extension", ans)
    print("Verified long configurations", cases, "point pairs", tested_pairs, "extra actual routes", paths)


if __name__ == "__main__":
    main()
