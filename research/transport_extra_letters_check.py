"""Replay the variable-block construction with single or multiple crossing labels."""
from collections import deque
from itertools import combinations
from random import Random


def tree_moves(n, edges):
    swaps = []
    for u, v in edges:
        new = list(range(n))
        new[u], new[v] = v, u
        swaps.append(new)
    return swaps


def label_paths(controls):
    cache = {}

    def paths(start):
        if start not in cache:
            todo = deque([start])
            result = {start: ()}
            while todo:
                s = todo.popleft()
                for a, row in enumerate(controls):
                    t = tuple(row[x] for x in s)
                    if t not in result:
                        result[t] = result[s] + (a,)
                        todo.append(t)
            cache[start] = result
        return cache[start]
    return paths


def make(k, n, batches, rng, affine):
    if affine:
        primitive = {5: 2, 7: 3, 11: 2}[n]
        controls = [[(x+1) % n for x in range(n)], [(primitive*x) % n for x in range(n)]]
    else:
        edges = [(i, rng.randrange(i)) for i in range(1, n)]
        controls = tree_moves(n, edges)
    paths = label_paths(controls)
    if affine:
        for x, y in combinations(range(n), 2):
            for pair in ((x, y), (y, x)):
                targets = paths(pair)
                assert len(targets) == n*(n-1)
                assert max(map(len, targets.values())) <= 3*n-4
    rows = [tuple(i*n + s[j] for i in range(k) for j in range(n)) for s in controls]
    starts = []
    for i in range(k):
        group = tuple(sorted(rng.sample(range(n), n//2 if batches else 1)))
        starts.append(group)
        perm = list(range(n))
        rng.shuffle(perm)
        row = tuple(((u + int(i == u and j in group)) % k)*n + perm[j]
                    for u in range(k) for j in range(n))
        assert k*n - len(set(row)) == len(group)
        rows.append(row)
    # This last letter is required to create any common label from different ones.
    extra = tuple(i*n + (j % (n//2) if i == 0 else j) for i in range(k) for j in range(n))
    assert k*n - len(set(extra)) == n - n//2
    return rows + [extra], paths, starts


def pair_bfs(rows):
    pairs = list(combinations(range(len(rows[0])), 2))
    rev = {p: [] for p in pairs}
    rev[()] = []
    for p in pairs:
        for a in rows:
            t = tuple(sorted((a[p[0]], a[p[1]])))
            rev[() if t[0] == t[1] else t].append(p)
    dist = {(): 0}
    todo = deque(dist)
    while todo:
        p = todo.popleft()
        for s in rev[p]:
            if s not in dist:
                dist[s] = dist[p] + 1
                todo.append(s)
    return dist


def route(k, n, rows, paths, starts, initial):
    pair = list(initial)
    steps = []

    def apply(word):
        for a in word:
            steps.append(a)
            pair[:] = [rows[a][z] for z in pair]

    def move(which, goal, distinct):
        for _ in range(k):
            u = pair[which] // n
            if u == goal:
                return
            x = pair[which] % n
            other = pair[1-which]
            allowed = starts[u]
            if distinct and other // n == u:
                labels = (x, other % n)
                if len(allowed) == 1:
                    # Align the selected particle; distinctness protects the other.
                    steer = paths((x,))[(allowed[0],)]
                else:
                    slot = next(y for y in range(n) if y not in allowed)
                    steer = paths(labels)[(allowed[0], slot)]
            else:
                steer = paths((x,))[(allowed[0],)]
            apply(steer)
            gate_offset = len(rows) - len(starts) - 1
            apply((gate_offset + u,))
            assert pair[1-which] // n == other // n
            assert pair[which] // n == (u + 1) % k
        raise AssertionError("block route failed")

    if pair[0] % n != pair[1] % n:
        move(0, 0, True)
        move(1, 0, True)
        apply(paths(tuple(z % n for z in pair))[(0, n//2)])
        apply((len(rows) - 1,))
    assert pair[0] % n == pair[1] % n
    move(0, pair[1] // n, False)
    assert pair[0] == pair[1]
    return len(steps)


def check(k, n, batches, rng, affine=False):
    rows, paths, sets = make(k, n, batches, rng, affine)
    r = k*n
    incomplete = pair_bfs(rows[:-1])
    for x, y in combinations(range(r), 2):
        assert ((x,y) in incomplete) == (x % n == y % n)
    dist = pair_bfs(rows)
    assert len(dist) == 1 + r*(r-1)//2
    limit = (2*(k-1)*(4*n-5) + (4*n-5) + (k-1)*n) if batches else (3*r+n-5)
    longest = 0
    for p in combinations(range(r), 2):
        cost = route(k, n, rows, paths, sets, p)
        assert dist[p] <= cost <= limit
        longest = max(longest, cost)
    return len(dist)-1, max(dist.values()), longest


if __name__ == '__main__':
    rng = Random(3203)
    for batches in (False, True):
        count = maximum = longest = 0
        for k, n in [(2, 4), (3, 4), (6, 4), (4, 6), (5, 8), (9, 6)]:
            for _ in range(3):
                total, d, c = check(k, n, batches, rng)
                count += total
                maximum = max(maximum, d)
                longest = max(longest, c)
        print("batch gates" if batches else "single-source gates",
              "pairs replayed", count, "max exact", maximum, "max constructed", longest)
    for p in (5, 7, 11):
        counts, exact, constructed = check(4, p, False, rng, affine=True)
        print("affine controls", p, "pairs replayed", counts,
              "max exact", exact, "max constructed", constructed)
