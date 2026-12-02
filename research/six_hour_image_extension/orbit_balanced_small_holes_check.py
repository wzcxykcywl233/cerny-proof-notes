"""Construct each fixed-hole certificate on small raw tables and replay the positive word."""
from collections import Counter, deque
from itertools import combinations
from math import comb
from random import Random


def induced_group(inverse_generators):
    n = len(inverse_generators[0])
    identity = tuple(range(n))
    words = {identity: ()}
    group = [identity]
    for elem in group:
        for letter, row in enumerate(inverse_generators):
            out = tuple(row[elem[x]] for x in range(n))
            if out not in words:
                group.append(out)
                words[out] = words[elem] + (letter,)
    return group, words


def backward(row, target):
    return frozenset(i for i, dest in enumerate(row) if dest in target)


def first_deviation(rows, target):
    queue = deque([(target, ())])
    seen = {target}
    k = len(target)
    while queue:
        state, prefix = queue.popleft()
        for c, row in enumerate(rows):
            dest = backward(row, state)
            if len(dest) != k:
                assert len(prefix) + 1 <= len(row)
                return state, prefix
            if dest not in seen:
                seen.add(dest)
                queue.append((dest, prefix + (c,)))
    raise AssertionError("no inverse cardinality deviation")


def align(rows, group, group_words, state, counts, d):
    k = len(state)
    live = sorted(state)
    while live:
        cluster = [live[0]]
        stabilizer = [p for p in group if p[live[0]] == live[0]]
        while True:
            y = next((y for y in live if y not in cluster and
                      len({p[y] for p in stabilizer}) <= k*d), None)
            if y is None:
                break
            cluster.append(y)
            stabilizer = [p for p in stabilizer if p[y] == y]
        outs = set(live) - set(cluster)
        variants = {tuple(p[y] for y in cluster) for p in group}
        assert len(variants) <= len(rows[0]) * (k*d)**(k-1)
        clock = None
        for c, h in enumerate(counts):
            negative = next((t for t in sorted(variants) if sum(h[y] for y in t) < 0), None)
            if negative is not None:
                clock = c, negative
                break
        if clock is None:
            assert all(sum(h[y] for y in where) == 0 for h in counts for where in variants)
            live = sorted(outs)
            continue
        c, negative = clock
        h = counts[c]
        bad = {y for y, v in enumerate(h) if v > 0}
        choices = [p for p in group if tuple(p[y] for y in cluster) == negative and
                   not ({p[y] for y in outs} & bad)]
        p = min(choices, key=lambda p: len(group_words[p]))
        cost = len(group_words[p])
        assert cost < len(variants)*comb(len(outs)+len(bad), len(outs))
        new = backward(rows[c], frozenset(p[y] for y in state))
        assert len(new) < k
        return new, group_words[p] + (c,)
    raise AssertionError("nonzero row deviation required")


def components(perms, n):
    rest = set(range(n))
    out = []
    while rest:
        u = min(rest)
        orbit = {p[u] for p in perms}
        out.append(orbit)
        rest -= orbit
    return out


def verify(name, generators, others, weights, max_k=4):
    n = len(generators[0])
    inv = [tuple(row.index(i) for i in range(n)) for row in generators]
    group, words = induced_group(inv)
    orbits = components(group, n)
    rows = generators + others
    counts = [(lambda T: tuple(T[i]-1 for i in range(n)))(Counter(r)) for r in rows]
    d = max(sum(v > 0 for v in h) for h in counts)
    for orbit in orbits:
        discrepancy = [sum(h[i] for i in orbit) for h in counts[len(generators):]]
        assert sum(z*t for z, t in zip(weights, discrepancy)) == 0
    profiles = []
    checked = 0
    for k in range(1, max_k+1):
        max_cost = 0
        for forbidden in combinations(range(n), k):
            state = frozenset(forbidden)
            inverse = []
            while state:
                y, prefix = first_deviation(rows, state)
                state, segment = align(rows, group, words, y, counts, d)
                inverse.extend(prefix + segment)
            assert len(inverse) <= k*n*(1+(k*d)**(k-1)*comb(k-1+d, d))
            image = set(range(n))
            for c in reversed(inverse):
                image = {rows[c][x] for x in image}
            assert not image.intersection(forbidden)
            max_cost = max(max_cost, len(inverse))
            checked += 1
        profiles.append(max_cost)
    print(name, "orbits", list(map(len, orbits)), "group", len(group), "d", d,
          "replayed", checked, "worst constructed by k", profiles, flush=True)


def two_cycles(p, q):
    return tuple((i+1) % p for i in range(p)) + tuple(p+(i+1) % q for i in range(q))


if __name__ == '__main__':
    a = two_cycles(3, 4)
    f = (3, 0, 3, 1, 0, 4, 4)
    # Output 1 has its only inverse in another orbit: no group completion of f.
    assert f.index(1) == 3 and f.count(1) == 1
    verify("noncompletion", [a], [f], [1])
    a = two_cycles(4, 5)
    rng = Random(4402)
    # The rows have opposite nonzero orbit discrepancies and individually fail balance.
    L, R = list(range(4)), list(range(4, 9))
    minus = rng.choices(L, k=2) + rng.choices(R, k=7)
    plus = rng.choices(L, k=5) + rng.choices(R, k=4)
    rng.shuffle(minus)
    rng.shuffle(plus)
    verify("two unbalanced rows of weights 1,2", [a], [tuple(minus), tuple(plus)], [1, 2])
    a = (1, 0, 2, 3, 4, 5, 6, 7)
    # S_5 on the first block and a simultaneous independent 3-cycle.
    b = (1, 2, 3, 4, 0, 6, 7, 5)
    f = (5, 2, 3, 4, 5, 1, 1, 6)
    assert sum(z<5 for z in f) == 5
    verify("nonabelian", [a, b], [f], [1])
