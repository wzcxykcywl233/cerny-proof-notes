"""Replay a layered degree-two menu over F2 and independently check subset distances."""
from collections import deque
from itertools import combinations


def size(mask):
    return bin(mask).count("1")


def switch(n, i, j):
    row = list(range(n))
    row[i], row[j] = row[j], row[i]
    return tuple(row)


def two_arm(m):
    n = 2 * m + 2
    edges = [(0, 1)]
    for arm in (range(2, m + 2), range(m + 2, n)):
        parent = 1
        for x in arm:
            edges.append((parent, x))
            parent = x
    rows = [switch(n, x, y) for x, y in edges]
    gate = list(range(n))
    gate[1] = 0
    shuffle = list(range(n))
    for x in range(2, m + 2, 2):
        shuffle[x], shuffle[x + m] = shuffle[x + m], shuffle[x]
    return tuple(rows + [tuple(gate), tuple(shuffle)])


def image(mask, row):
    result = 0
    while mask:
        bit = mask & -mask
        result |= 1 << row[bit.bit_length() - 1]
        mask -= bit
    return result


def bfs(starts, graph):
    dist = {s: 0 for s in starts}
    todo = deque(dist)
    while todo:
        s = todo.popleft()
        for t in graph[s]:
            if t not in dist:
                dist[t] = dist[s] + 1
                todo.append(t)
    return dist


def degree_two_menu(rows):
    n = len(rows[0])
    terms = [()] + [(i,) for i in range(n)] + list(combinations(range(n), 2))
    idx = {t: i for i, t in enumerate(terms)}
    d = len(terms)
    pivots = {}

    def admit(f):
        vector = 0
        for i, t in enumerate(terms):
            target = tuple(sorted({f[x] for x in t}))
            vector |= 1 << (i * d + idx[target])
        while vector:
            pivot = vector.bit_length() - 1
            if pivot not in pivots:
                pivots[pivot] = vector
                return True
            vector ^= pivots[pivot]
        return False

    ident = tuple(range(n))
    assert admit(ident)
    kept = [((), ident)]
    for w, f in kept:
        if len(w) == d - 1:
            break
        for i, a in enumerate(rows):
            g = tuple(a[y] for y in f)
            if admit(g):
                kept.append((w + (i,), g))
    return kept


def check(m, compute_menu=True):
    rows = two_arm(m)
    n = len(rows[0])
    full = (1 << n) - 1
    graph = [[] for _ in range(full + 1)]
    back = [[] for _ in graph]
    for s in range(1, full + 1):
        for row in rows:
            t = image(s, row)
            graph[s].append(t)
            back[t].append(s)
    forward = bfs([full], graph)
    suffix = bfs([1 << i for i in range(n)], back)
    heights = [0, 1] + list(range(2, m + 2)) * 2
    for s in range(1, full + 1):
        exact = sum(h for i, h in enumerate(heights) if s & (1 << i))
        assert suffix[s] == (0 if size(s) == 1 else exact)
    frontier = {}
    for s, dist in forward.items():
        k = size(s)
        frontier[k] = min(dist, frontier.get(k, dist))
    for e in range(n):
        assert frontier[n - e] == e + e * e // 4
    if not compute_menu:
        print(f"r={n} subsets={full} reset={suffix[full]}")
        return
    kept = degree_two_menu(rows)
    s, cost = full, 0
    while size(s) > 1:
        x = min((i for i in range(1, n) if s & (1 << i)), key=heights.__getitem__)
        winners = [w for w, f in kept if len(w) == heights[x] and f[0] == f[x] == 0]
        assert winners
        for w in winners:
            current = s
            for pos, a in enumerate(w, 1):
                current = image(current, rows[a])
                assert size(current) == size(s) - (pos == len(w))
            assert current == s ^ (1 << x)
        cost += len(winners[0])
        s ^= 1 << x
        assert cost == frontier[size(s)]
    max_len = max(len(w) for w, f in kept)
    min_rank = min(len(set(f)) for w, f in kept)
    print(f"r={n} subsets={full} reset={cost} menu={len(kept)} "
          f"max_word={max_len} min_menu_rank={min_rank} half={n//2}")


def check_root_targets(rows, kept):
    n = len(rows[0])
    states = [s for s in range(1, 1 << n) if size(s) <= 2]
    reverse = [[] for _ in range(1 << n)]
    for s in states:
        for row in rows:
            reverse[image(s, row)].append(s)
    checks = 0
    for roots in range(1, 1 << n):
        singles = [1 << q for q in range(n) if roots & (1 << q)]
        dist = bfs(singles, reverse)
        ranked = []
        for root in singles:
            costs = sorted(dist.get(root | (1 << i), float("inf"))
                           for i in range(n) if 1 << i != root)
            ranked.append(costs)
        budgets = [max(column) for column in zip(*ranked)]
        for s in range(1, 1 << n):
            if not s & roots:
                continue
            cap = sum(budgets[n - size(s):])
            if cap == float("inf"):
                continue
            t, used = s, 0
            while size(t) > 1:
                root = (t & roots) & -(t & roots)
                pair = min((root | (1 << i) for i in range(n)
                            if t & (1 << i) and 1 << i != root),
                           key=lambda z: dist.get(z, float("inf")))
                cost = dist[pair]
                w, f = next((w, f) for w, f in kept if len(w) == cost
                            and image(pair, f) in singles)
                nxt = image(t, f)
                assert size(nxt) < size(t) and nxt & roots
                t, used = nxt, used + len(w)
            assert used <= cap
            checks += 1
    return checks


def check_ties():
    # Here the root is far from one of the gates, and the graph has a cycle.
    n, root = 6, 0
    edges = [(0, 1), (1, 2), (2, 3), (3, 4), (1, 5), (4, 5)]
    sources = [3, 4]
    rows = [switch(n, x, y) for x, y in edges]
    graph = [[] for _ in range(n)]
    for x, y in edges:
        graph[x].append(y)
        graph[y].append(x)
    h = {i: d + 1 for i, d in bfs(sources, graph).items()}
    for f in sources:
        row = list(range(n))
        row[f] = root
        rows.append(tuple(row))
    extra = (0, 1, 5, 4, 3, 2)
    assert all(h[i] == h[y] for i, y in enumerate(extra))
    rows.append(extra)
    kept = degree_two_menu(rows)
    checked = 0
    for s in range(3, 1 << n, 2):
        others = [i for i in range(1, n) if s & (1 << i)]
        for x in others:
            if h[x] != min(h[y] for y in others):
                continue
            good = [w for w, f in kept if len(w) == h[x] and f[x] == f[root] == root]
            assert good
            for w in good:
                t = s
                for i, a in enumerate(w, 1):
                    t = image(t, rows[a])
                    assert size(t) == size(s) - (i == len(w))
                assert t == s ^ (1 << x)
                checked += 1
    print(f"multi-gate menu ties={checked}")


if __name__ == "__main__":
    check_ties()
    arbitrary_rows = [(1, 2, 3, 0), (2, 0, 2, 1), (3, 3, 0, 2)]
    print("root-target routes checked:", check_root_targets(arbitrary_rows,
                                                           degree_two_menu(arbitrary_rows)))
    for arm_length in (2, 3, 4, 5, 6):
        check(arm_length, compute_menu=arm_length <= 4)
