"""Replay the two-pool extension algorithm on actual transition rows."""
from collections import Counter, deque
from itertools import product
from random import Random


def family(m):
    assert m >= 4 and m % 2 == 0
    domain = list(product(range(m), range(2), range(2)))
    p = len(domain)
    loc = {s: i for i, s in enumerate(domain)}
    park = [p, p + 1]
    internal, returns, exits = [], [], []
    for edge, flip, bit in product(range(m - 1), range(2), range(2)):
        def action(s):
            x, b, _ = s
            if x in (edge, edge + 1):
                x = 2 * edge + 1 - x
            return loc[x, b ^ flip, bit]
        internal.append(tuple(map(action, domain)) + tuple(park))
    for i in range(2):
        r = [loc[2 * (x // 2) + i, b, c] for x, b, c in domain]
        returns.append(tuple(r + [loc[1 - i, 0, 0]] * 2))
        r[0] = park[i]
        exits.append(tuple(r + [0, 0]))
    return p, internal, returns, exits


def path(start, targets, moves):
    queue, parent = deque([start]), {start: None}
    while queue:
        x = queue.popleft()
        if x in targets:
            labels = []
            while parent[x] is not None:
                x, label = parent[x]
                labels.append(label)
            return labels[::-1]
        for a in moves:
            y = a[x]
            if y not in parent:
                parent[y] = (x, a)
                queue.append(y)
    raise AssertionError("the required endpoint is inaccessible")


def pre(row, target, domain):
    return frozenset(x for x in domain if row[x] in target)


def neutral(path_word, target, moves, d):
    suffix = []
    k = len(target)
    for a in reversed(path_word):
        s = pre(a, target, d)
        if len(s) < k:
            a, s = next((b, v) for b in moves if len(v := pre(b, target, d)) > k)
        suffix.insert(0, a)
        target = s
        if len(s) > k:
            break
    return suffix, target


def grow(target, p, moves, returns, exits):
    d = range(p)
    k = len(target)
    vstar = returns[0]
    j = vstar[p]
    z = next(y for y in d if sum(a[:p].count(y) for a in exits) < len(exits))
    g, after = neutral(path(j, target, moves), target, moves, d)
    if len(after) > k:
        return g
    for v in returns:
        if len(pre(v, after, d)) > k:
            return [v] + g
    b = pre(vstar, after, d)
    assert j in after and len(b) == k
    h, after_h = neutral(path(z, set(d) - b, moves), b, moves, d)
    if len(after_h) > k:
        return h + [vstar] + g
    assert z not in after_h
    covered = after_h | {p, p + 1}
    t = next(a for a in exits if len(pre(a, covered, d)) > k)
    return [t] + h + [vstar] + g


def reverse_word(word, target, domain):
    for a in reversed(word):
        target = pre(a, target, domain)
    return target


def check(m, all_sets=False):
    rng = Random(m)
    p, a, v, t = family(m)
    d = range(p)
    full = range(p + 2)
    for rows in (a, v):
        indeg = Counter(y for row in rows for y in row[:p])
        assert all(indeg[y] == len(rows) for y in d)
    assert all(len(set(row)) < p + 2 for row in a + v + t)
    indeg = Counter(y for row in t for y in row[:p])
    assert all(indeg[y] <= len(t) for y in d) and indeg[0] < len(t)
    for start in (0, p, p + 1):
        for stop in full:
            path(start, {stop}, a + v + t)
    # Verifying a section never counts an intermediate stop outside D as a new target.
    def step(target):
        word = grow(target, p, a, v, t)
        assert len(word) <= 2 * p
        assert sum(row in t for row in word) <= 1
        assert sum(row in v for row in word) <= 1
        image = list(d)
        for row in word:
            image = [row[x] for x in image]
        assert all(y < p for y in image)
        new_target = reverse_word(word, target, full) & set(d)
        assert len(new_target) > len(target)
        return word, new_target
    targets = (({i for i in d if mask >> i & 1} for mask in range(1, 2**p - 1))
               if all_sets else (set(rng.sample(list(d), rng.randrange(1, p))) for _ in range(100)))
    tested = 0
    for target in targets:
        step(target)
        tested += 1
    goal = p - 1
    target, blocks = {goal}, []
    while len(target) < p:
        word, target = step(target)
        blocks.append(word)
    route = [v[0]] + [row for word in reversed(blocks) for row in word]
    image = set(full)
    for row in route:
        image = {row[x] for x in image}
    assert image == {goal}
    print(f"N={p + 2} targets={tested} segments={len(blocks)} original_length={len(route)}")


if __name__ == "__main__":
    import sys
    for m in (4, 6, 12, 24):
        check(m, m == 4 and "--all" in sys.argv)

