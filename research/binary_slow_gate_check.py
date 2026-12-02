"""Binary slow gate: raw subset BFS, true first drops, and Galois-field-2 menu."""
from collections import deque
from itertools import combinations


def table(l, h=2):
    m = l*h
    n = m+l
    a = tuple((x+1) % m for x in range(m)) + tuple(m+(y+1) % l for y in range(l))
    b = (m,) + tuple(range(1, m)) + tuple(int(y == l-1) for y in range(l))
    assert len(a) == len(b) == n
    return a, b


def transform(rows, w):
    f = tuple(range(len(rows[0])))
    for a in w:
        f = tuple(rows[a][x] for x in f)
    return f


def exact_half_and_all_ranks(rows):
    n = len(rows[0])
    full = (1 << n)-1
    next_mask = []
    for a in rows:
        moves = [0] * (full+1)
        for s in range(1, full+1):
            bit = s & -s
            moves[s] = moves[s ^ bit] | (1 << a[bit.bit_length()-1])
        next_mask.append(moves)
    earliest = {n: 0}
    dist = {full: 0}
    todo = deque([full])
    while todo:
        s = todo.popleft()
        for moves in next_mask:
            t = moves[s]
            if t not in dist:
                dist[t] = dist[s]+1
                todo.append(t)
                earliest.setdefault(bin(t).count("1"), dist[t])
    return earliest, len(dist)


def full_menu(rows):
    n = len(rows[0])
    points = [()] + [(x,) for x in range(n)] + list(combinations(range(n), 2))
    d = len(points)
    index = {p: i for i, p in enumerate(points)}
    sigmas = []
    for a in rows:
        sigmas.append([index[tuple(sorted({a[x] for x in p}))] for p in points])
    pivots = {}

    def admit(mapping):
        v = 0
        for i, x in enumerate(mapping):
            v |= 1 << (i*d+x)
        while v:
            p = v.bit_length()-1
            if p not in pivots:
                pivots[p] = v
                return True
            v ^= pivots[p]
        return False

    identity = tuple(range(d))
    assert admit(identity)
    entries = [(identity, ())]
    for f, w in entries:
        if len(w) == d-1:
            break
        for a, s in enumerate(sigmas):
            t = tuple(s[x] for x in f)
            if admit(t):
                entries.append((t, w+(a,)))
    return entries


def check(l, h, test_menu):
    a, b = rows = table(l, h)
    m, n = l*h, l*(h+1)
    x = m
    e = tuple(range(m+1))
    rotation = (0, 1, 1)
    slow = (0,) * (l-1) + (1,)
    R = transform(rows, rotation)
    assert R[:m+1] == tuple((i+1) % m for i in range(m)) + (x,)
    E = set(e)
    assert set(b) == E and b[0] == x and b[x] == 0
    for i in range(m):
        word = (0,) * i + (1,)
        f = transform(rows, word)
        assert len({f[z] for z in E}) == len(E) - (i % l == l-1)
    folded = transform(rows, slow + (1,) + rotation*((1-l) % m))
    assert folded[:m+1] == tuple(range(m)) + ((2-l) % m,)
    ranks, reachable = exact_half_and_all_ranks(rows)
    half_dist = min(d for q, d in ranks.items() if q <= n//2)
    assert half_dist >= 1 + l*(m+1-n//2)
    if h == 2 and l % 2:
        for j in range(l+2):
            assert ranks[m+1-j] == 1+l*j
        f = transform(rows, slow)
        image = E
        for i in range(l+1):
            after = {f[z] for z in image}
            assert len(after)+1 == len(image)
            image = after
        assert image == set(range(1, m, 2))
    print(f"l={l} h={h} states={n} reachable={reachable} half={half_dist} reset={ranks[1]}")
    if not test_menu:
        return
    for letter_order in [(0, 1), (1, 0)]:
        ordered = tuple(rows[a] for a in letter_order)
        entries = full_menu(ordered)
        originals = [(f, tuple(letter_order[a] for a in w)) for f, w in entries]
        words = {w for f, w in originals}
        assert (1,) in words and slow in words and (0,)*(m-2) in words
        minimum = min(len(set(f[1:n+1])) for f, w in originals)
        maxlen = max(map(len, words))
        print(f"  order={letter_order} menu={len(entries)} depth={maxlen} minimum_rank={minimum}")
        # Independent pair graph, then actual closest-pair first-drop selections.
        pairs = list(combinations(range(n), 2))
        rev = {p: [] for p in pairs}
        rev[()] = []
        for p in pairs:
            for row in rows:
                z = tuple(sorted({row[i] for i in p}))
                rev[z if len(z) == 2 else ()].append(p)
        dist = {(): 0}
        queue = deque([()])
        while queue:
            t = queue.popleft()
            for p in rev[t]:
                if p not in dist:
                    dist[p] = 1+dist[t]
                    queue.append(p)
        assert len(dist) == len(pairs)+1 and max(dist.values()) < 7*n
        pool = sorted(originals, key=lambda fw: len(fw[1]))
        alive = set(range(n))
        while len(alive) > 1:
            p = min(combinations(sorted(alive), 2), key=dist.get)
            f, w = next((f, w) for f, w in pool if f[p[0]+1] == f[p[1]+1])
            assert len(w) == dist[p]
            rank = len(alive)
            for i, letter in enumerate(w):
                alive = {rows[letter][y] for y in alive}
                assert (len(alive) < rank) == (i+1 == len(w))


if __name__ == "__main__":
    for args in [(3, 2, True), (4, 2, True), (5, 2, True), (3, 3, True), (4, 3, False)]:
        check(*args)
