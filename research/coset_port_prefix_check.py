"""Check a raw coset-portal automaton against the weighted inner table."""
from heapq import heappop, heappush
from itertools import product
from math import inf


def move(active, row):
    return frozenset(row[x] for x in active)


def distance(active, menus):
    active = frozenset(active)
    order = 0
    heap = [(0, order, active)]
    visited = {active: 0}
    while heap:
        cost, _, states = heappop(heap)
        if visited[states] != cost:
            continue
        if len(states) == 1:
            return cost
        for row, price in menus:
            dest = move(states, row)
            new_cost = cost + price
            if new_cost < visited.get(dest, inf):
                visited[dest] = new_cost
                order += 1
                heappush(heap, (new_cost, order, dest))
    return inf


def verify(m, b):
    k = len(b)
    p = m * k
    a = tuple((x // p) * p + (x + 1) % p for x in range(2 * p))
    f = tuple((i if i % m else p + i) for i in range(p)) + tuple(
        i if i % m else 1 + m * b[(i // m - 1) % k] for i in range(p))
    Q = set(range(2 * p))
    B = frozenset(range(1, p, m))
    prefix = "ff" + ("a" * (m - 1) + "ff") * (m - 2)
    active = Q
    for letter in prefix:
        active = move(active, a if letter == "a" else f)
    assert active == B and len(prefix) == m * (m - 1)
    inner = distance(range(k), [(tuple((x + 1) % k for x in range(k)), m), (b, m + 1)])
    remaining = distance(B, [(a, 1), (f, 1)])
    total = distance(Q, [(a, 1), (f, 1)])
    assert remaining == inner
    if total == inf or inner == inf:
        assert total == inner
        return False
    assert max(m * m + 1, inner) <= total <= len(prefix) + inner
    if len(set(b)) == 1:
        assert total == m * m + 1
    if b == (1, *range(1, k)):
        assert inner == m * (k - 1) ** 2 + k - 1
    return True


if __name__ == "__main__":
    tables = synced = 0
    for m, k in ((2, 2), (3, 2), (4, 2), (5, 2), (2, 3), (3, 3), (2, 4)):
        for b in product(range(k), repeat=k):
            tables += 1
            synced += verify(m, b)
    print(f"{tables} complete tables, {synced} synchronizing; prefix image, inner price and total verified")
