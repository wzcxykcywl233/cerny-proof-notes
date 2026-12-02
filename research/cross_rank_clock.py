"""Independently replay joint-action closure, weighted optimum and the two-cycle family."""
from collections import deque
from heapq import heappush, heappop
from itertools import permutations, product
from random import Random


def apply(s, a):
    image = 0
    for x, y in enumerate(a):
        if (s >> x) & 1:
            image |= 1 << y
    return image


def inv(s, a):
    return sum(1 << x for x, y in enumerate(a) if (s >> y) & 1)


def mask_full(n):
    return (1 << n) - 1


def gate_family(n):
    result = set()
    for y in range(n):
        for mask in range(1, 1 << n):
            a = tuple(y if (mask >> i) & 1 else i for i in range(n))
            if any(x != t for x, t in enumerate(a)):
                result.add(a)
    return sorted(result)


def cost(table, weights):
    full = mask_full(len(table[0]))
    todo = [(0, full)]
    dist = {full: 0}
    while todo:
        d, s = heappop(todo)
        if d != dist[s]:
            continue
        if s & (s-1) == 0:
            return d
        for a, w in zip(table, weights):
            t = apply(s, a)
            if d + w < dist.get(t, float('inf')):
                dist[t] = d + w
                heappush(todo, (d + w, t))
    return None


def scc_closed(S, gates):
    old = 0
    while old != S:
        old = S
        for b in gates:
            S |= inv(S, b)
    return S


def saturate(S, gates):
    words = []
    while True:
        for i, b in enumerate(gates):
            T = inv(S, b)
            if T != S and (T & S) == S:
                S = T
                words.append(i + 1)
                break
        else:
            return S, words


def formula(a, gates):
    n = len(a)
    full = mask_full(n)
    predecessors = [scc_closed(inv(1 << i, a), gates) for i in range(n)]
    def prev(s):
        answer = 0
        for i, z in enumerate(predecessors):
            if s & (1 << i):
                answer |= z
        return answer
    masks = [1 << i for i in range(n)]
    target = None
    for tau in range(1, (n - 1)**2 + 3):
        masks = [prev(s) for s in masks]
        if full in masks:
            target = masks.index(full)
            break
    if target is None:
        return None
    s = 1 << target
    rev = []
    for _ in range(tau):
        q = inv(s, a)
        rev.append(0)
        s, gates_used = saturate(q, gates)
        assert s == scc_closed(q, gates)
        rev.extend(gates_used)
    assert s == full
    if len(set(a)) == n:
        rev = rev[1:]
    return tau, rev[::-1]


def verify(a, gates):
    n = len(a)
    table = (a, *gates)
    result = formula(a, gates)
    actual = cost(table, (1,) * len(table))
    if result is None:
        assert actual is None
        return
    tau, w = result
    active = mask_full(n)
    for i in w:
        active = apply(active, table[i])
    assert active & (active - 1) == 0
    c = n - len(set(a))
    if c:
        assert len(w) <= tau + (n-1) + c*tau
        return
    assert len(w) <= (n-1)**2
    assert cost(table, (1,) + (0,) * len(gates)) == tau-1
    elementary = all(sum(i != y for i, y in enumerate(g)) == 1 for g in gates)
    if elementary:
        for A, B in ((1, 1), (1, 4), (3, 1)):
            assert cost(table, (A,) + (B,) * len(gates)) == (tau-1)*A + (n-1)*B


def two(p, q):
    n = p + q
    a = tuple((i+1) % p for i in range(p)) + tuple(p+(i+1) % q for i in range(q))
    b = (p,) + tuple(range(1, n))
    c = tuple(0 if i == p else i for i in range(n))
    return a, (b, c)


def main():
    rng = Random(20261129)
    n = 3
    gates = gate_family(n)
    tables = 0
    for a in product(range(n), repeat=n):
        for bits in range(1 << len(gates)):
            verify(a, tuple(b for i, b in enumerate(gates) if bits & (1 << i)))
            tables += 1
    print("All three-state clocks and semiconstant subalphabets:", tables)
    for n in range(4, 9):
        bg = gate_family(n)
        pure = [g for g in bg if sum(i != x for i, x in enumerate(g)) == 1]
        for i in range(200):
            if i % 3:
                p = list(range(n))
                rng.shuffle(p)
            else:
                p = [rng.randrange(n) for _ in range(n)]
            pool = pure if i % 2 else bg
            ns = rng.randrange(1, min(9, len(pool)))
            verify(tuple(p), tuple(rng.sample(pool, ns)))
        print("Sampled clocks and multiple gates:", n, 200)
    from math import gcd
    for p in range(3, 9):
        for q in range(p+1, 12):
            if gcd(p, q) == 1:
                a, g = two(p, q)
                t, w = formula(a, g)
                assert t == p*(q-1)+1
                assert w.count(0) == t-1 and len(w) == t-1+p+q-1
                if p+q <= 13:
                    assert cost((a, *g), (1, 1, 1)) == len(w)
    print("Coprime two-cycle thresholds checked, 3<=p<=8, p<q<=11")


if __name__ == "__main__":
    main()
