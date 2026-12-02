"""Discover invariant graphs of cheap pairs and replay actual rank drops."""
from collections import deque
from itertools import combinations, product
from math import inf


def pair(x, y):
    return (min(x, y), max(x, y)) if x != y else None


def pair_data(rows):
    n = len(rows[0])
    edges = {p: tuple(pair(a[p[0]], a[p[1]]) for a in rows)
             for p in combinations(range(n), 2)}
    edges[None] = ()
    pred = {p: [] for p in edges}
    for p, dests in edges.items():
        for idx, q in enumerate(dests):
            pred[q].append((p, idx))
    dist, step = {None: 0}, {}
    todo = deque([None])
    while todo:
        q = todo.popleft()
        for p, idx in pred[q]:
            if p not in dist:
                dist[p], step[p] = dist[q] + 1, idx
                todo.append(p)
    for p in edges:
        dist.setdefault(p, inf)
    # First reverse flood to reach a vertex carries its maximum reachable value.
    cost = {}
    for target in sorted(edges, key=dist.get, reverse=True):
        if target in cost:
            continue
        cost[target] = dist[target]
        todo.append(target)
        while todo:
            q = todo.popleft()
            for p, _ in pred[q]:
                if p not in cost:
                    cost[p] = dist[target]
                    todo.append(p)
    return edges, dist, step, cost


def min_threshold(n, costs):
    parent = list(range(n))
    def root(x):
        while parent[x] != x:
            parent[x] = parent[parent[x]]
            x = parent[x]
        return x
    components = n
    for x, y in sorted(combinations(range(n), 2), key=costs.get):
        p, q = root(x), root(y)
        if p != q:
            parent[p] = q
            components -= 1
            if components == 1:
                return costs[(x, y)]


def graph_distances(n, edges):
    links = [[] for _ in range(n)]
    for p in edges:
        x, y = p
        links[x].append(y)
        links[y].append(x)
    out = {}
    for x in range(n):
        unseen = {x: 0}
        todo = deque([x])
        while todo:
            u = todo.popleft()
            for y in links[u]:
                if y not in unseen:
                    unseen[y] = unseen[u] + 1
                    todo.append(y)
        assert len(unseen) == n
        for y in range(x + 1, n):
            out[(x, y)] = unseen[y]
    return out


def replay(rows, allowed, graph_edges, true_d=None):
    n = len(rows[0])
    edges, d, step, _ = pair_data(allowed)
    assert all(d[p] < inf for p in graph_edges)
    if true_d is None:
        true_d = d
    graph_edges = set(graph_edges)
    assert all(q is None or q in graph_edges for p in graph_edges for q in edges[p])
    radius = max(d[p] for p in graph_edges)
    gd = graph_distances(n, graph_edges)
    shell_min, shell_max = {}, {}
    for p, j in gd.items():
        shell_min[j] = min(shell_min.get(j, inf), true_d[p])
        shell_max[j] = max(shell_max.get(j, 0), true_d[p])
    error = max(max(shell_max[j] for j in range(1,k+1)) -
                max(shell_min[j] for j in range(1,k+1))
                for k in shell_min)
    s = set(range(n))
    lengths = []
    def diameter(points):
        return max((true_d[p] for p in combinations(sorted(points), 2)), default=0)
    while len(s) > 1:
        p = next(p for p in sorted(graph_edges) if p[0] in s and p[1] in s)
        old_d, rank, ticks = diameter(s), len(s), 0
        while len(s) == rank:
            i = step[p]
            s = {allowed[i][x] for x in s}
            p = edges[p][i]
            ticks += 1
        assert ticks <= radius and ticks + diameter(s) - old_d <= radius + error
        lengths.append(ticks)
    assert sum(lengths) <= (n-1) * radius
    return radius, error, len(lengths), max(lengths), sum(lengths)


def small():
    n = 3
    pairs = tuple(combinations(range(n), 2))
    graphs = [{p for i, p in enumerate(pairs) if mask & (1<<i)} for mask in range(8)]
    count = strict = claims = 0
    for rows in product(tuple(product(range(n), repeat=n)), repeat=2):
        edges, dist, _, H = pair_data(rows)
        if any(dist[p] == inf for p in pairs):
            continue
        count += 1
        # Every possible undirected edge set, every integer threshold.
        for limit in range(4):
            union = set()
            for graph in graphs:
                if all(dist[p] <= limit and all(q is None or q in graph for q in edges[p])
                       for p in graph):
                    union |= graph
            assert union == {p for p in pairs if H[p] <= limit}
            claims += 1
        limit = min_threshold(n, H)
        graph = {p for p in pairs if H[p] <= limit}
        assert len(graph) >= 2
        strict += limit < max(dist.values())
        replay(rows, rows, graph)
    print("3-state binary synchronizing tables, thresholds checked, optimal L < full D:",
          count, claims, strict)


def cube(s):
    n = 1 << s
    generators = [tuple(x ^ (1 << i) for x in range(n)) for i in range(s)]
    for i, j in combinations(range(s), 2):
        bitmask = (1 << i) | (1 << j)
        generators.append(tuple(x ^ bitmask if ((x >> i) ^ (x >> j)) & 1 else x
                                for x in range(n)))
    geodesic = tuple((1 << bin(x).count("1")) - 1 for x in range(n))
    folded = tuple((0, 1, 0, 2, 0, 4, 0)[min(bin(x).count("1"), 6)] for x in range(n))
    allowed = tuple(generators) + (geodesic, folded)
    # A nonlinear extra input destroys the graph; include it in the true distance.
    extra = tuple(n-1 if x in (0, 7, 14) else x for x in range(n))
    rows = allowed + (extra,)
    graph = {p for p in combinations(range(n), 2) if bin(p[0] ^ p[1]).count("1") == 1}
    _, d, _, _ = pair_data(rows)
    assert any(pair(extra[x],extra[y]) not in graph | {None} for x, y in graph)
    S = set(geodesic)
    T = {folded[x] for x in S}
    assert T == {0,1,2,4}
    assert max(sum(pair(x,y) in graph for y in S) for x in S) == 2
    assert sum(pair(0,y) in graph for y in T) == 3
    print("cube dimension, states, L, E, drops, max gap, length:",
          s, n, *replay(rows, allowed, graph, d))


def path_family(n):
    points = range(n)
    reflect = tuple(reversed(points))
    cuts = [tuple(x - (x > i) for x in points) for i in range(n-1)]
    rows = (reflect, *cuts)
    _, dist, _, costs = pair_data(rows)
    graph = {p for p in combinations(points, 2) if costs[p] <= 1}
    assert graph == {(i, i+1) for i in range(n-1)}
    assert all(dist[x, y] == y-x for x, y in combinations(points, 2))
    assert replay(rows, rows, graph) == (1, 0, n-1, 1, n-1)


if __name__ == '__main__':
    small()
    cube(7)
    for n in range(3, 31):
        path_family(n)
    print("path family: exact threshold L=1, D=n-1, route=n-1 for n=3..30")
