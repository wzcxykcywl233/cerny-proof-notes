"""Reconstruct the common forward word by true inverse expansion on the core."""
def make_rows(p):
    m = 2 * p
    height = p - 1
    n = m + 2 * height
    base = [(i // p) * p + (i % p + 1) % p for i in range(m)]
    for lane in range(2):
        base.extend([lane*p] + list(range(m+lane*height, m+(lane+1)*height-1)))
    rows = [base]
    for x, target in ((1, 0), (0, 1), (p, 0)):
        row = list(base)
        row[x] = m + (target+1)*height - 1
        rows.append(row)
    rows.append([(v+p) % m for v in base[:m]] + base[m:])
    assert all(len(row) == n and len(set(row)) < n for row in rows)
    return rows


def compose(rows, word, points):
    result = tuple(points)
    for a in word:
        result = tuple(rows[a][x] for x in result)
    return result


def inverse(wordmap, target):
    return frozenset(x for x,y in enumerate(wordmap) if y in target)


def construct(p, target=None):
    rows = make_rows(p)
    full = range(len(rows[0]))
    m, h = 2*p, p-1
    core = frozenset(range(m))
    macros = []
    for a in (1, 2, 3):
        for t in range(p):
            word = [a] + [0]*(h+t)
            action = compose(rows, word, range(m))
            assert len(set(action)) == m-1
            macros.append((word, action))
    backwards = []
    if target is None:
        first, action = macros[0]
        root = next(y for y in core if action.count(y) == 2)
        target = frozenset((root,))
        S = inverse(action, target)
        backwards.append(first)
        bound = m*h + (m-1)**2 - (m-2)
    else:
        S = target
        bound = h + (m-len(target))*(h+m)
    while S != core:
        for word, action in macros:
            previous = inverse(action, S)
            if len(previous) > len(S):
                assert len(previous) == len(S)+1
                assert {action[x] for x in previous} == S
                backwards.append(word)
                S = previous
                break
        else:
            raise AssertionError("no actual expansion")
    word = [0]*h
    for block in reversed(backwards):
        word.extend(block)
    assert len(word) <= bound
    assert frozenset(compose(rows, word, full)) == target
    return len(word), bound


if __name__ == "__main__":
    for p in (4, 6, 10, 16, 32):
        actual, bound = construct(p)
        print(f"states={4*p-2}, constructed={actual}, bound={bound}")
        for root in (0, p-1, p):
            construct(p, frozenset((root, (root+1) % (2*p))))
