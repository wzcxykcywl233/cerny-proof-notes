"""Real-letter replay and independent shortest paths for the two-slot gap potential."""
from collections import deque
from itertools import combinations
from random import Random


def table(m):
    def step(x, a):
        i, charge = divmod(x, 2)
        if a < 2:
            return 2 * ((i + 1) % m) + (charge if i != a else 0)
        if a == 4:
            return 2 * i
        if i == 0:
            return 3
        if charge and i % 2 == a - 2:
            return 2 * ((i + 1) % m)
        return x
    return [tuple(step(x, a) for x in range(2 * m)) for a in range(5)]


def positions(s, m):
    return sorted({x // 2 for x in s})


def width(s, m):
    p = positions(s, m)
    gaps = [b - a for a, b in zip(p, p[1:])] + [p[0] + m - p[-1]]
    return m - max(gaps)


def image(s, row):
    return frozenset(row[x] for x in s)


def exact_reset_distances(maps):
    n = len(maps[0])
    parents = [[] for _ in range(1 << n)]
    for row in maps:
        outputs = [0] * (1 << n)
        for mask in range(1, 1 << n):
            low = mask & -mask
            outputs[mask] = outputs[mask ^ low] | (1 << row[low.bit_length() - 1])
            parents[outputs[mask]].append(mask)
    dist = {1 << i: 0 for i in range(n)}
    q = deque(dist)
    while q:
        target = q.popleft()
        for source in parents[target]:
            if source not in dist:
                dist[source] = dist[target] + 1
                q.append(source)
    assert len(dist) == (1 << n) - 1
    return dist


def chart(m, maps):
    blocks = [frozenset([2 * i, 2 * i + 1]) for i in range(m)]
    dist = {}
    largest = [0]
    for d in range(1, m):
        bins = [frozenset((i + h) % m for h in range(d + 1)) for i in range(m)]
        back = [set() for _ in range(m)]
        scores = [None] * m
        for i, bin_ids in enumerate(bins):
            source = frozenset().union(*(blocks[j] for j in bin_ids))
            for row in maps:
                out = image(source, row)
                if width(out, m) < d:
                    scores[i] = 1
                else:
                    projected = set(positions(out, m))
                    for j, to in enumerate(bins):
                        if projected <= to:
                            back[j].add(i)
        q = deque(i for i in range(m) if scores[i] == 1)
        while q:
            j = q.popleft()
            for i in back[j]:
                if scores[i] is None:
                    scores[i] = scores[j] + 1
                    q.append(i)
        assert all(v is not None and v <= m for v in scores)
        dist[d] = (bins, scores)
        largest.append(max(scores))

    def potential(s):
        if len(s) == 1:
            return 0
        d = width(s, m)
        if d == 0:
            return 1  # one flush letter
        projected = set(positions(s, m))
        bins, scores = dist[d]
        return 1 + sum(largest[1:d]) + min(
            scores[i] for i, b in enumerate(bins) if projected <= b)
    return potential


def pair_distances(maps):
    n = len(maps[0])
    diag = (-1, -1)
    parents = {}
    for u, v in combinations(range(n), 2):
        for row in maps:
            a, b = sorted((row[u], row[v]))
            target = diag if a == b else (a, b)
            parents.setdefault(target, []).append((u, v))
    dist = {diag: 0}
    q = deque([diag])
    while q:
        t = q.popleft()
        for p in parents.get(t, ()):
            if p not in dist:
                dist[p] = dist[t] + 1
                q.append(p)
    assert len(dist) == n * (n - 1) // 2 + 1
    return dist


def sparse_route(k, spacing):
    m = k * spacing
    maps = table(m)
    live = frozenset(range(2 * m))
    last = live
    time = last_time = shift = 0
    records = []
    def play(a):
        nonlocal live, last, time, last_time
        time += 1
        live = image(live, maps[a])
        if len(live) < len(last):
            dt = time - last_time
            assert dt <= m + 1 + m * (width(last, m) - width(live, m))
            records.append((dt, live))
            last, last_time = live, time
    play(2 + (1 - (m - 1) % 2))
    play(4)
    assert live == frozenset(2 * i for i in range(1, m))

    def advance(x):
        nonlocal shift
        turns = (-x - shift) % m
        for _ in range(turns):
            play(0)
        shift = (shift + turns) % m
        play(2)
        play(4)

    keep = set(range(spacing - 1, m, spacing))
    for x in range(1, m):
        if x not in keep:
            advance(x)
    assert live == frozenset(2 * ((i + shift) % m) for i in keep)
    dist = pair_distances(maps)
    waits, shortest = [], []
    for x in sorted(keep)[:-1]:
        before = live
        pp = positions(before, m)
        assert min((pp[(j + 1) % len(pp)] - p) % m for j, p in enumerate(pp)) == spacing
        best = min(dist[(i, j)] for i, j in combinations(sorted(before), 2))
        assert 2 * best >= m * (spacing - 2)
        start = len(records)
        for i in range(x, x + spacing):
            advance(i)
        assert len(records) == start + 1
        dt, after = records[-1]
        assert width(before, m) - width(after, m) == spacing
        assert best <= dt <= spacing * (m + 1)
        waits.append(dt)
        shortest.append(best)
    assert len(live) == 1
    return min(waits), max(waits), min(shortest)


def main():
    rng = Random(28)
    proof_checks = 0
    exact_checks = 0
    for m in (4, 6, 8, 10):
        maps = table(m)
        assert all(len(set(row)) < 2 * m for row in maps)
        potential = chart(m, maps)
        if m <= 6:
            subsets = (frozenset(i for i in range(2 * m) if mask & (1 << i))
                       for mask in range(1, 1 << (2 * m)))
        else:
            subsets = [frozenset(rng.sample(range(2 * m), rng.randrange(1, 2 * m + 1)))
                       for _ in range(400)]
        for s in subsets:
            if len(s) >= 2:
                assert min(potential(image(s, a)) for a in maps) < potential(s)
                proof_checks += 1
        if m <= 6:
            for mask, distance in exact_reset_distances(maps).items():
                s = [i for i in range(2 * m) if mask & (1 << i)]
                d = width(s, m)
                assert m * (d - 3) <= 2 * distance
                assert distance <= m * d + 1
                exact_checks += 1
    print("Actual configurations with a decreasing single-letter move:", proof_checks)
    print("Exact full-subset reset distances inside both bounds:", exact_checks)
    for k, s in [(2, 4), (3, 5), (4, 4), (5, 5), (8, 8), (10, 10)]:
        a, b, lower = sparse_route(k, s)
        print("m", k * s, "states", 2 * k * s, "consecutive real waits", k-1,
              "range", (a, b), "minimum of exact first-drop distances", lower)


if __name__ == "__main__":
    main()
