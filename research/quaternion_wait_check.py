"""Quaternion gates: raw replay, pair-graph BFS, and configuration potential."""
from collections import deque
from itertools import combinations


def certificate(s):
    m = s*s
    ring, n = 2*m, 4*m
    identity, rotation, twist = 0, 1, ring
    step = m//2-1

    def mul(a, b):
        i, p = a % ring, a // ring
        j, q = b % ring, b // ring
        return (i + (-j if p else j) + m*p*q) % ring + ring * (p ^ q)

    v, w = step, mul(step, twist)
    labels = list(range(n))
    common = [rotation, twist, twist, twist]
    rows = [[mul(g, x) for x in labels] for g in common]
    rows[2][identity] = mul(twist, v)
    rows[3][identity] = mul(twist, w)
    assert all(len(set(row)) == n-1 and all(i != j for i, j in enumerate(row))
               for row in rows[2:])

    rev = [[] for _ in labels]
    for a, row in enumerate(rows[:2]):
        for x, y in enumerate(row):
            rev[y].append((x, a))
    route = {identity: ()}
    todo = deque([identity])
    while todo:
        y = todo.popleft()
        for x, a in rev[y]:
            if x not in route:
                route[x] = (a,) + route[y]
                todo.append(x)
    assert len(route) == n
    diameter = max(map(len, route.values()))
    unit = pow(step, -1, ring)

    def span(points):
        if len(points) <= 1:
            return 0
        ys = sorted((x % ring) * unit % ring for x in points)
        gaps = [ys[0] + ring - ys[-1]] + [y-x for x, y in zip(ys, ys[1:])]
        return ring - max(gaps)

    def tau(occupied):
        costs = []
        for main in range(2):
            outer = [x for x in occupied if x // ring != main]
            projected = {mul(x, w) for x in outer}
            projected.update(x for x in occupied if x // ring == main)
            costs.append(len(outer) + span(projected))
        return min(costs)

    # All pairs with no order. This reverse BFS does not use the group formulas.
    # The diagonal is encoded by -1 as a single terminal node.
    backwards = [[] for _ in range(n*n)]
    to_diagonal = []
    for x, y in combinations(labels, 2):
        pair = n*x+y
        for row in rows:
            i, j = sorted((row[x], row[y]))
            if i == j:
                to_diagonal.append(pair)
            else:
                backwards[n*i+j].append(pair)
    dist = {z: 1 for z in to_diagonal}
    todo = deque(dist)
    while todo:
        y = todo.popleft()
        for x in backwards[y]:
            if x not in dist:
                dist[x] = dist[y]+1
                todo.append(x)
    assert len(dist) == n*(n-1)//2

    def first_wait(image):
        return min(dist[n*x+y] for x, y in combinations(sorted(image), 2))

    # Compare the closed formula to explicit parent paths in all translated trees.
    if s == 4:
        parent = {x: mul(x, w if x >= ring else v) for x in labels if x != identity}
        samples = [{i, (7*i+3) % n, (19*i+8) % n} for i in labels]
        costs = [[] for _ in samples]
        for root in labels:
            par = {mul(root, y): mul(root, z) for y, z in parent.items()}
            for idx, image in enumerate(samples):
                vertices = set()
                for z in image:
                    while z != root and z not in vertices:
                        vertices.add(z)
                        z = par[z]
                costs[idx].append(len(vertices))
        assert all(min(row) == tau(image) for image, row in zip(samples, costs))

    occupied = set(labels)
    common_shift = identity
    ticks, rank_drops = 0, 0

    def push(x, gate, drop):
        nonlocal occupied, common_shift, ticks, rank_drops
        old_size = len(occupied)
        live = mul(common_shift, x)
        assert live in occupied
        for a in route[live]:
            occupied = {rows[a][y] for y in occupied}
            common_shift = mul(common[a], common_shift)
            ticks += 1
            assert len(occupied) == old_size
        assert mul(common_shift, x) == identity
        occupied = {rows[gate][y] for y in occupied}
        common_shift = mul(common[gate], common_shift)
        ticks += 1
        assert len(occupied) == old_size-int(drop)
        rank_drops += int(drop)

    for x in range(ring, n):
        before, width = ticks, tau(occupied)
        push(x, 3, True)
        assert ticks-before <= diameter+1 and tau(occupied) <= width

    anchors = set(range(0, m, s))
    for j in range(1, ring):
        if j not in anchors:
            before, width = ticks, tau(occupied)
            push(j*step % ring, 2, True)
            assert ticks-before <= diameter+1 and tau(occupied) <= width

    waits, actually_used = [], []
    lower = s + (m//2-1)*(s//2-1)
    for i in range(s-1):
        expected = {mul(common_shift, j*s*step % ring) for j in range(i, s)}
        assert occupied == expected
        exact = first_wait(occupied)
        assert exact >= lower
        width, before = tau(occupied), ticks
        for j in range(i*s, (i+1)*s):
            push(j*step % ring, 2, j == (i+1)*s-1)
        delta = width-tau(occupied)
        assert delta == s and exact <= ticks-before <= (diameter+1)*delta
        waits.append(exact)
        actually_used.append(ticks-before)

    antipodes = [identity, (m//2)*step % ring]
    assert first_wait(antipodes) >= m//2 + step * (m//4-1)
    assert rank_drops == n-1 and len(occupied) == 1
    print(f"r={n}, D={diameter}, attained ranks {s} down to 1, "
          f"exact first waits {waits}, selected lengths {actually_used}, "
          f"total {ticks}, antipodal pair {first_wait(antipodes)}")


if __name__ == "__main__":
    certificate(4)
    certificate(8)
