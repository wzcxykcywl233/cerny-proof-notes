"""Verify the sink-count lemma and replay words on the two-level raw family."""

from collections import deque
from itertools import permutations
from random import Random


def components(n, edges):
    out = [1 << i for i in range(n)]
    for x, y in edges:
        out[x] |= 1 << y
    for j in range(n):
        for x in range(n):
            if out[x] >> j & 1:
                out[x] |= out[j]
    ids = []
    for x in range(n):
        ids.append(min(y for y in range(n) if (out[x] >> y & 1) and (out[y] >> x & 1)))
    return tuple(ids)


def growth(n, original, generators):
    history = []
    edges = frozenset(original)
    while not history or history[-1] != edges:
        history.append(edges)
        edges = edges | {(p[x], p[y]) for p in generators for x, y in edges}
    target = components(n, edges)
    if any(target[x] != target[y] for x, y in edges):
        return None
    depth = next(i for i, stage in enumerate(history) if components(n, stage) == target)
    count = len(set(target))
    assert depth <= 2 * n - 2 * count - 1
    return depth


def test_graphs():
    n = 3
    pairs = [(x, y) for x in range(n) for y in range(n) if x != y]
    generators = list(permutations(range(n)))[1:]
    passed = 0
    for e in range(1, 1 << len(pairs)):
        edges = [p for i, p in enumerate(pairs) if e >> i & 1]
        for g in range(1 << len(generators)):
            chosen = [p for i, p in enumerate(generators) if g >> i & 1]
            if growth(n, edges, chosen) is not None:
                passed += 1
    rng = Random(3602)
    for n in range(4, 15):
        for _ in range(35):
            raw = [rng.sample(range(n), n) for _ in range(1 + rng.randrange(3))]
            cut = rng.randrange(1, n)
            # Half of the generating lists preserve a nontrivial split.
            if rng.randrange(2):
                raw = [rng.sample(range(cut), cut) + rng.sample(range(cut, n), n - cut)
                       for _ in raw]
            edges = {tuple(rng.sample(range(n), 2)) for _ in range(1 + rng.randrange(n))}
            if growth(n, edges, raw) is not None:
                passed += 1
    return passed


def family_rows(m):
    n = 2 * m
    turn = [(x // m) * m + (x % m + 1) % m for x in range(n)]
    changes = []
    for off in (0, m):
        changes.append([(off + 1, off), (off + 3, off + 2)])
        changes.append([(off + 4, off), (off + 2, off + 3)])
    changes.append([(m + 5, 5), (m + 6, 6)])
    changes.append([(5, m + 5), (6, m + 6)])
    rows = [turn]
    for change in changes:
        row = list(range(n))
        for x, y in change:
            row[x] = y
        rows.append(row)
    return rows, changes


def size(mask):
    return bin(mask).count("1")


def backward_turn(mask, m):
    size_mask = (1 << m) - 1
    def rotate(part):
        return (part >> 1) | ((part & 1) << (m - 1))
    return rotate(mask & size_mask) | (rotate(mask >> m) << m)


def expand(mask, m, changes):
    placed = mask
    for t in range(m):
        for idx, arrows in enumerate(changes):
            before = placed
            for x, y in arrows:
                if placed >> y & 1:
                    before |= 1 << x
                else:
                    before &= ~(1 << x)
            if size(before) > size(mask):
                return before, [idx + 1] + [0] * t
        placed = backward_turn(placed, m)
    raise AssertionError("No admissible growth")


def replay(n, rows, word):
    states = set(range(n))
    for letter in word:
        states = {rows[letter][s] for s in states}
    return states


def test_family():
    rng = Random(459207)
    total = 0
    lengths = {}
    for m in range(7, 32):
        n = 2 * m
        rows, changes = family_rows(m)
        turn = rows[0]
        first = [(h, h + off) for h in (0, m) for off in (1, 4)]
        assert growth(n, first, [turn]) == m - 1
        assert growth(2, {(0, 1), (1, 0)}, [(0, 1)]) == 0
        full = (1 << n) - 1
        targets = range(1, full) if m == 7 else [rng.randrange(1, full) for _ in range(100)]
        for target in targets:
            bigger, word = expand(target, m, changes)
            assert len(word) <= m and size(bigger) > size(target)
            total += 1
        target = 1
        segments = []
        while target != full:
            target, word = expand(target, m, changes)
            segments.append(word)
        word = [a for segment in reversed(segments) for a in segment]
        assert replay(n, rows, word) == {0}
        assert len(word) <= 1 + (n - 2) * m
        lengths[m] = len(word)
    return total, lengths


def quotient_family(m):
    n = 3 * m
    rows = []
    for j in range(m):
        for x, y in ((0, 1), (1, 0), (1, 2), (2, 1)):
            row = list(range(n))
            row[3 * j + x] = 3 * j + y
            rows.append(row)
    c = [3 * ((q // 3 + 1) % m) + q % 3 for q in range(n)]
    c[-1] = 0
    f = [3 if q < 6 else q for q in range(n)]
    return rows + [c, f]


def minimum_raw_reset(rows):
    n = len(rows[0])
    full = (1 << n) - 1
    queue = deque([(full, 0)])
    known = {full}
    while queue:
        mask, dist = queue.popleft()
        if mask & (mask - 1) == 0:
            return dist
        for row in rows:
            dest = 0
            for q in range(n):
                if mask >> q & 1:
                    dest |= 1 << row[q]
            if dest not in known:
                known.add(dest)
                queue.append((dest, dist + 1))
    raise AssertionError("Reset state was not reached")


def test_quotient_family():
    for m in range(4, 41):
        rows = quotient_family(m)
        assert all(len(set(row)) < 3 * m for row in rows)
        c, f = len(rows) - 2, len(rows) - 1
        lifted = ([f] + [c] * (m - 1)) * (m - 2) + [f]
        assert len(lifted) == (m - 1) ** 2
        assert replay(3 * m, rows, lifted) == {3}
        if m == 4:
            assert minimum_raw_reset(rows) == len(lifted)
    return 37


if __name__ == "__main__":
    print("Strong-closure graph cases:", test_graphs())
    count, lengths = test_family()
    print("Target expansions:", count)
    print("Raw reset lengths for m=7,8,15,31:", [(m, lengths[m]) for m in (7, 8, 15, 31)])
    print("No-permutation slow quotient tables replayed:", test_quotient_family())
