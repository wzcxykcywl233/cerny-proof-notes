"""Extract a phase-labelled leader certificate and replay its word on the full original table."""

from collections import deque, namedtuple
from itertools import product
from math import gcd
from random import Random

from cross_rank_clock import cost, gate_family, two

Arc = namedtuple('Arc', 'x y symbol phase')


def paths(starts, edges, backwards=False):
    by_state = {}
    for edge in edges:
        x = edge.y if backwards else edge.x
        by_state.setdefault(x, []).append(edge)
    paths_by_state = {x: () for x in starts}
    todo = deque(starts)
    while todo:
        x = todo.popleft()
        for edge in by_state.get(x, ()):
            y = edge.x if backwards else edge.y
            if y not in paths_by_state:
                paths_by_state[y] = ((edge,) + paths_by_state[x] if backwards
                                     else paths_by_state[x] + (edge,))
                todo.append(y)
    return paths_by_state


def clock_cycles(a):
    visited = set()
    cycles = []
    for x in range(len(a)):
        path = []
        while x not in visited:
            visited.add(x)
            path.append(x)
            x = a[x]
        if x in path:
            cycles.append(tuple(path[path.index(x):]))
    return cycles


def replay(states, word, letters):
    result = set(states)
    for i in word:
        result = {letters[i][x] for x in result}
    return result


def construct(letters, ci, C):
    n, s = len(letters[0]), len(C)
    pos = {x: i for i, x in enumerate(C)}
    edges = []
    for b, f in enumerate(letters):
        for k in range(s):
            off = {f[x] for i, x in enumerate(C) if f[x] != C[(i+k) % s]}
            if len(off) > 1:
                continue
            for x, y in enumerate(f):
                if not off or y in off:
                    edges.append(Arc(x, y, b, k))

    home = paths(C, edges, True)
    if len(home) != n:
        return None

    outward = paths(C, edges)
    V = set(outward)
    v = len(V)
    short = [(outward[x] + home[x], x, x) for x in V]
    short.extend((outward[e.x] + (e,) + home[e.y], e.x, e.y)
                 for e in edges if e.x in V and e.y in V)
    library = {}
    for P, x, y in short:
        first = P[0].x if P else x
        last = P[-1].y if P else y
        k = sum(e.phase for e in P) % s
        correction = (pos[last] - pos[first] - k) % s
        if not correction:
            continue
        word = tuple(e.symbol for e in P)
        if correction in library and len(library[correction][3]) <= len(word):
            continue
        for i, z in enumerate(C):
            end = replay({z}, word, letters).pop()
            assert end in (last, C[(i+k) % s])
        assert len(word) <= 2*(v-s)+1
        library[correction] = (pos[first], pos[last], k, word)
    group_gcd = s
    for delta in library:
        group_gcd = gcd(group_gcd, delta)
    if group_gcd != 1:
        return None

    active = set(range(n))
    entry = []
    while active - set(C):
        outer = active - set(C)
        P = min((home[x] for x in outer), key=len)
        w = [e.symbol for e in P]
        assert len(w) <= n-s-len(outer)+1
        active = replay(active, w, letters)
        assert len(active - set(C)) < len(outer)
        entry.extend(w)
    assert len(entry) <= (n-s)*(n-s+1)//2

    suffix = []
    if s >= 2:
        target = next(iter(library.values()))[1]
        covered = {target}
        while len(covered) < s:
            options = [(d, info, t) for d, info in library.items() for t in covered
                       if (t-d) % s not in covered]
            if len(covered) == 1:
                start = [tr for tr in options if tr[1][1] in covered]
                if not suffix:
                    options = start
            d, (src, dst, k, w), t = min(options, key=lambda z: len(z[1][3]) + (z[2]-z[1][1]) % s)
            align = (t - dst) % s
            block = list(w) + [ci]*align
            next_covered = {j for j, x in enumerate(C)
                            if pos[replay({x}, block, letters).pop()] in covered}
            assert len(next_covered) > len(covered)
            suffix = block + suffix
            covered = next_covered
    assert len(suffix) <= (s-1)*(2*v-s-1)
    word = entry + suffix
    assert len(replay(range(n), word, letters)) == 1
    assert len(word) <= (n-1)**2
    return word


def lift(p, q, h):
    a, _ = two(p, q)
    base = p + q
    n = base + 2*h
    rows = [tuple([0] + list(range(base, base+h))),
            tuple([p] + list(range(base+h, n)))]
    result = [tuple(a) + (a[0],)*h + (a[p],)*h]
    for source, destination in zip(rows, rows[::-1]):
        result.append(tuple(destination[0] if i in source else i for i in range(n)))
        for x in source:
            result.append(tuple(destination[0] if i == x else i for i in range(n)))
        for x in source[1:]:
            result.append(tuple(x if i == source[0] else i for i in range(n)))
    return tuple(result)


def primitive(table):
    n = len(table[0])
    for x in range(n):
        for y in range(x):
            labels = list(range(n))
            pairs = deque([(x, y)])
            while pairs:
                a, b = pairs.popleft()
                ca, cb = labels[a], labels[b]
                if ca == cb:
                    continue
                labels = [ca if c == cb else c for c in labels]
                pairs.extend((f[a], f[b]) for f in table)
            if len(set(labels)) != 1:
                return False
    return True


def test(table):
    actual = cost(table, [1]*len(table))
    results = [construct(table, 0, C) for C in clock_cycles(table[0])]
    if actual is None:
        assert not any(w is not None for w in results)
    else:
        assert any(w is not None for w in results)
    return sum(w is not None for w in results)


def main():
    n = 3
    gates = gate_family(n)
    cases = successes = 0
    for a in product(range(n), repeat=n):
        for bits in range(1 << len(gates)):
            table = (a,) + tuple(b for i, b in enumerate(gates) if bits & (1 << i))
            successes += test(table)
            cases += 1
    print("All 3-state clocks/semiconstant alphabets:", cases, "working core certificates:", successes)
    rng = Random(20261129)
    for n in range(4, 9):
        for _ in range(120):
            a = [rng.randrange(n) for _ in range(n)]
            table = [a]
            for _ in range(rng.randint(1, 6)):
                nominal = a if rng.randrange(2) else range(n)
                target = rng.randrange(n)
                table.append([target if rng.randrange(3) == 0 else nominal[i] for i in range(n)])
            test(table)
        print("Arbitrary clock and deviations from clock/identity:", n, 120)
    for p, q, h in ((3,4,1),(3,5,2),(4,5,3),(5,7,4),(6,7,6)):
        table = lift(p,q,h)
        n = len(table[0])
        assert primitive(table)
        for C in clock_cycles(table[0]):
            word = construct(table, 0, C)
            assert word is not None
        if n <= 18:
            for A,G in ((1,1),(1,5),(3,1)):
                assert cost(table, [A] + [G]*(len(table)-1)) == p*(q-1)*A+(p+q-1)*G
        print("Primitive singular lift:", p,q,h,"states", n,"unit threshold",p*(q-1)+p+q-1)


if __name__ == "__main__":
    main()
