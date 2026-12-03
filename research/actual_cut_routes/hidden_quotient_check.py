"""Compute the first observable line directly from shadow-chain transition tables."""
from collections import Counter, deque
from fractions import Fraction


def independent(rows):
    pivots = {}
    for row in rows:
        v = {j: Fraction(x) for j, x in row.items() if x}
        while v:
            j = min(v)
            if j not in pivots:
                a = v[j]
                pivots[j] = {i: x / a for i, x in v.items()}
                break
            a = v[j]
            for i, x in pivots[j].items():
                value = v.get(i, 0) - a * x
                if value:
                    v[i] = value
                else:
                    v.pop(i, None)
    return len(pivots)


def table(q, e):
    r = q + 3
    core = tuple(range(r))
    color = core + (0,) * e
    rows = [color]
    for i in range(r - 1):
        rows.append(tuple(i + 1 if v == i else i if v == i + 1 else v for v in color))
    advance = list(range(r + e))
    advance[0] = r
    for i in range(r, r + e - 1):
        advance[i] = i + 1
    rows.append(tuple(advance))
    for i in range(q):
        read = list(color)
        read[r + e - q + i] = i + 1
        rows.append(tuple(read))
    return r, color, rows


def check(q, e):
    r, color, rows = table(q, e)
    core = tuple(range(r))
    profile = []
    for x in range(r, r + e):
        change = Counter()
        for b, row in enumerate(rows):
            change[b, color[row[x]]] += 1
            change[b, color[row[color[x]]]] -= 1
        profile.append(change)
    assert independent(profile) == q
    queue = deque([(core, 0)])
    visited = {core}
    d = None
    tests = {}
    observed = []
    while queue:
        state, level = queue.popleft()
        if d is not None and level >= d:
            break
        change = Counter()
        for b, row in enumerate(rows):
            nxt = tuple(sorted(row[x] for x in state))
            projected = Counter(color[x] for x in nxt)
            for i in core:
                change[b, i] = projected[i] - 1
            if len(projected) != r:
                if d is None:
                    d = level + 1
                assert d == level + 1
                observed.append(sorted(x for x in (projected[i] - 1 for i in core) if x))
            elif nxt not in visited:
                visited.add(nxt)
                queue.append((nxt, level + 1))
        tests[state] = change
    assert q == e - d + 2
    assert independent(tests.values()) == 1
    assert observed and all(v == [-1, 1] for v in observed)
    print("q", q, "physical states", r + e, "surplus", e, "first wait", d,
          "observed dimension", 1, "first singular transitions", len(observed))


if __name__ == "__main__":
    for rank in range(2, 6):
        check(rank, 2**rank + rank * 2**(rank - 1))
