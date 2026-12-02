"""Exact product-graph checks for the two short-return criteria."""
from collections import deque
from itertools import product
from random import Random


def shortest(start, rows, step, accept):
    queue = deque([start])
    parent = {start: None}
    while queue:
        q = queue.popleft()
        if accept(q):
            word = []
            while parent[q] is not None:
                q, a = parent[q]
                word.append(a)
            return word[::-1]
        for a, row in enumerate(rows):
            target = step(q, row)
            if target not in parent:
                parent[target] = q, a
                queue.append(target)
    return None


def image(s, row):
    return frozenset(row[x] for x in s)


def follow(s, word, rows):
    for a in word:
        s = image(s, rows[a])
    return s


def candidate_labels(rows, m):
    labels = [set() for _ in rows[0]]
    for z in range(len(labels)):
        for h in range(m):
            step = lambda p, row: (row[p[0]], row[p[1]])
            word = shortest((z, h), rows, step, lambda p: p[0] == p[1] and p[0] < m)
            if word is not None:
                labels[z].add(h)
    return labels


def machine(n, second):
    m = 3
    r = 6 + 3*n if second else 3 + n
    ident = list(range(r))
    rows = []
    if second:
        start = (3, 4, 5)
        banks = [list(range(6 + h*n, 6 + (h+1)*n)) for h in range(3)]
        for h, bank in enumerate(banks):
            row = ident[:]
            row[3:6] = [h, bank[-2], bank[-1]]
            rows.append(row)
        exits = [1, 2]
    else:
        banks = [list(range(3, 3+n))]
        start = tuple(banks[0][-3:])
        exits = [0, 1, 2]
    for i in range(n-1):
        row = ident[:]
        for bank in banks:
            x, y = bank[i:i+2]
            row[x], row[y] = y, x
        rows.append(row)
    for shift in exits:
        row = ident[:]
        for h, bank in enumerate(banks):
            row[bank[0]] = (h+shift) % m
        rows.append(row)
    row = ident[:]
    row[:3] = [1, 2, 0]
    if second:
        for h, bank in enumerate(banks):
            for i, x in enumerate(bank):
                row[x] = banks[(h+1) % 3][i]
    rows.append(row)
    return [tuple(row) for row in rows], start


def check_families():
    for second in (False, True):
        for n in range(3, 13):
            rows, start = machine(n, second)
            labels = candidate_labels(rows, 3)
            assert all(labels[x] == {0, 1, 2} for x in start)
            outsiders = range(6 if second else 3, len(labels))
            assert all(len(labels[x]) == (2 if second else 3) for x in outsiders)
            rank_target = lambda s: len(s) < 3 and max(s) < 3
            best = shortest(frozenset(start), rows, image, rank_target)
            assert len(best) == (2*n if second else 3*n-3)
            # Exact universal word lower bound on one initially full bank.
            if n <= 7:
                first_bank = frozenset(range(6, 6+n) if second else range(3, 3+n))
                shortest_drain = shortest(first_bank, rows, image, lambda s: max(s) < 3)
                assert len(shortest_drain) == n*(n+1)//2
                if not second:
                    to_one = shortest(first_bank, rows, image,
                                      lambda s: sum(x >= 3 for x in s) < 2)
                    assert len(to_one) == n*(n-1)//2
    print("20 parametric shortest returns and 10 whole-bank drain distances verified")


def score_witness(rows, start, labels, h):
    m = len(start)
    # For a fixed initial hole follow the current label alongside each particle.
    # These checks count f times the proposed weights, all integers.
    def step(conf, row):
        points, mark = conf
        return tuple(row[x] for x in points), row[mark]

    def observation(conf):
        points, mark = conf
        return sum(1 if len(labels[p]) == m else m * (mark in labels[p])
                   for p in points) != m

    n = len(rows[0]) - m
    word = shortest((tuple(start), h), rows, step, observation)
    if word is None:
        return None
    assert len(word) <= m*n+1
    p, mark = tuple(start), h
    for a in word:
        p, mark = step((p, mark), rows[a])
    committed = [x for x in p if len(labels[x]) == 1]
    others = [x for x in p if len(labels[x]) == m]
    if others:
        dest = next(iter(labels[committed[0]]))
        extra = shortest((others[0], dest), rows,
                         lambda v, row: (row[v[0]], row[v[1]]),
                         lambda v: v[0] == v[1] and v[0] < m)
        assert len(extra) <= m*n
        word += extra
    s = follow(frozenset(start), word, rows)
    while max(s) >= m:
        z = max(s)
        extra = shortest(z, rows, lambda point, row: row[point], lambda point: point < m)
        s = follow(s, extra, rows)
        word += extra
    assert len(s) < m and len(word) <= 3*m*n+2
    return word


def random_full():
    rng = Random(39031)
    positive = negative = 0
    for m in range(2, 6):
        # The negative class uses moving external copies of a permutation
        # section, with the eventual settling letter chosen among bijections.
        for _ in range(120):
            states = list(range(2*m))
            initial = tuple(range(m, 2*m))
            rows = []
            for j in range(rng.randrange(2, 6)):
                inner = list(range(m))
                rng.shuffle(inner)
                out = list(range(m))
                rng.shuffle(out)
                if j == 0 or rng.random() < 0.5:
                    if rng.random() < 0.35:
                        out[rng.randrange(m)] = rng.randrange(m)
                else:
                    out = [v+m for v in out]
                rows.append(inner+out)
            labels = candidate_labels(rows, m)
            if not all(len(labels[x]) == m for x in initial):
                continue
            exact = shortest(frozenset(initial), rows, image, lambda s: len(s) < m and max(s) < m)
            found = [score_witness(rows, initial, labels, h) for h in range(m)]
            assert any(x is not None for x in found) == (exact is not None)
            if exact is None:
                negative += 1
            else:
                positive += 1
    print("positive and negative full-candidate comparisons:", positive, negative)
    assert positive and negative


if __name__ == "__main__":
    check_families()
    random_full()
