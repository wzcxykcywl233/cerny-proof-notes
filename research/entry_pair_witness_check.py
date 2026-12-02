"""Compare pair-language certificates to raw subset shortest paths."""
from collections import deque
from itertools import combinations
from random import Random


def reverse_distances(parents, initial):
    dist = {x: 0 for x in initial}
    pending = deque(dist)
    while pending:
        y = pending.popleft()
        for x in parents[y]:
            if x not in dist:
                dist[x] = 1 + dist[y]
                pending.append(x)
    return dist


def pairs_table(rows):
    n = len(rows[0])
    pairs = [None] + list(combinations(range(n), 2))
    ids = {p: j for j, p in enumerate(pairs)}
    out = []
    for a in rows:
        col = [0]
        for x, y in pairs[1:]:
            col.append(0 if a[x] == a[y] else ids[tuple(sorted((a[x], a[y])))])
        out.append(col)
    return pairs, out


def language_test(rows, good_pair):
    pairs, actions = pairs_table(rows)
    m = len(pairs)
    good = {0} | {i for i, p in enumerate(pairs[1:], 1) if good_pair(*p)}
    parents = [[] for _ in pairs]
    product = [[] for _ in range(m * m)]
    for col in actions:
        for u, v in enumerate(col):
            parents[v].append(u)
            for x, y in enumerate(col):
                product[v * m + y].append(u * m + x)
    dist = reverse_distances(parents, good)
    bad = reverse_distances(product, (u * m + v for u in good for v in range(m) if v not in good))
    return pairs, good, dist, lambda p, q: p * m + q not in bad


def safety_bfs(rows, good_pair):
    n = len(rows[0])
    start = frozenset(range(n))
    seen = {start}
    queue = deque([(start, 0)])
    while queue:
        s, d = queue.popleft()
        if all(good_pair(x, y) for x, y in combinations(s, 2)):
            return d, s
        for f in rows:
            t = frozenset(f[u] for u in s)
            if t not in seen:
                seen.add(t)
                queue.append((t, d + 1))
    return None, None


def chain_core(m, k):
    n = m - 1 + k
    start = m - 1
    u = tuple(i + 1 if i < start else i for i in range(n))
    d = tuple(max(0, i - 1) if i < start else i for i in range(n))
    a = tuple(i if i < start else start + ((i - start + 1) % k) for i in range(n))
    b = tuple(start if i == n - 1 else i for i in range(n))
    family = [u, d, a, b]
    good_pair = lambda x, y: x >= start and y >= start
    pairs, good, dist, incl = language_test(family, good_pair)
    pivot = pairs.index((0, start))
    assert all(incl(pivot, q) for q in range(1, len(pairs)))
    representatives = []
    for p in range(1, len(pairs)):
        if p not in good and not any(incl(p, q) and incl(q, p) for q in representatives):
            representatives.append(p)
    assert len(representatives) >= (m - 1) * (m - 2) // 2
    d0, actual = safety_bfs(family, good_pair)
    assert d0 == dist[pivot] == m - 1
    assert len(actual) == k
    d1, _ = safety_bfs(family, lambda x, y: False)
    assert d1 == m - 1 + (k - 1) ** 2
    return len(representatives), d0, d1


def nonclosed(m):
    n = 2 * m + 1
    up = tuple(min(n - 1, x + 1) for x in range(n))
    expand = tuple(0 if x < m else 2 * m for x in range(n))
    G = lambda x, y: abs(x-y) <= m
    assert G(m - 1, m) and not G(expand[m - 1], expand[m])
    rows = [up, expand]
    pairs, _, dist, incl = language_test(rows, G)
    p = pairs.index((0, 2 * m))
    assert all(incl(p, q) for q in range(1, len(pairs)))
    d, S = safety_bfs(rows, G)
    assert d == dist[p] == m and len(S) == m + 1


def slow_observation(r, rng):
    rot = tuple((x + 2) % r for x in range(r))
    sw = tuple(((1 if x == 0 else 0 if x == 1 else x) + 2) % r for x in range(r))
    fold = tuple(((1 if x == 0 else x) + 2) % r for x in range(r))
    rows = (rot, sw, fold)
    pairs, cols = pairs_table(rows)
    parents = [[] for p in pairs]
    for col in cols:
        for u, v in enumerate(col):
            parents[v].append(u)
    dist = reverse_distances(parents, [0])
    hard = dist[pairs.index((0, r // 2))]
    assert 4 * r + 12 * hard >= (r // 2) * r

    def local(x, a):
        turns = ((-x) * ((r + 1) // 2)) % r
        return [0] * turns + [a] + [0] * ((-turns - 1) % r)

    def swap(x, y):
        x, y = sorted((x, y))
        if x == y:
            return []
        seq = list(range(x, y)) + list(range(y-2, x-1, -1))
        return [a for u in seq for a in local(u, 1)]

    def merge(x, y):
        pairs_to_move = []
        if x != 0:
            pairs_to_move.append((x, 0))
            if y == 0:
                y = x
        if y != 1:
            pairs_to_move.append((y, 1))
        a = [s for i,j in pairs_to_move for s in swap(i,j)]
        b = [s for i,j in reversed(pairs_to_move) for s in swap(i,j)]
        return a + local(0, 2) + b

    for _ in range(18):
        src = rng.sample(range(r), 6)
        dst = [rng.randrange(r) for x in src]
        word, reps = [], {}
        for x, y in zip(src, dst):
            if y in reps:
                word.extend(merge(x, reps[y]))
            else:
                reps[y] = x
        for y in list(reps):
            x = reps[y]
            if x != y:
                word.extend(swap(x, y))
                reps = {z: (x if u == y else y if u == x else u) for z,u in reps.items()}
        out = list(range(r))
        for a in word:
            out = [rows[a][x] for x in out]
        assert [out[x] for x in src] == dst
        assert len(set(out)) == r-len(src)+len(set(dst))
    return hard


def matching_audit():
    """Compare the four-traveller DP to independent enumeration of short geodesics."""
    from fractions import Fraction
    from functools import lru_cache
    rng = Random(395)
    tested = successful = strict = 0
    for _ in range(180):
        n = 5
        rows = [tuple(rng.randrange(n) for x in range(n)) for _ in range(3)]
        pairs, acts = pairs_table(rows)
        pred = [[] for p in pairs]
        for col in acts:
            for p, q in enumerate(col):
                pred[q].append(p)
        dist = reverse_distances(pred, [0])
        start = rng.randrange(1, len(pairs))
        if start not in dist or dist[start] > 6:
            continue
        good = {p for p in pairs[1:] if rng.randrange(2)}
        sources = []
        for a,b,c,d in combinations(range(n), 4):
            sources.extend([(a,b,c,d), (a,c,b,d), (a,d,b,c)])
        def at_end(x):
            return (len(set(x)) == 4
                    and tuple(sorted(x[:2])) not in good
                    and tuple(sorted(x[2:])) not in good)
        def choices(p):
            return [i for i, col in enumerate(acts) if dist.get(col[p]) == dist[p] - 1]
        @lru_cache(None)
        def contribution(p, x):
            if len(set(x)) < 4:
                return Fraction()
            if p == 0:
                return Fraction(at_end(x))
            opts = choices(p)
            return sum(contribution(acts[i][p], tuple(rows[i][u] for u in x)) for i in opts) / len(opts)
        z = sum(contribution(start, x) for x in sources)
        def enumerate_words(p, label, prob):
            if p == 0:
                yield prob, sum(at_end(tuple(label[u] for u in x)) for x in sources)
            else:
                opts = choices(p)
                for i in opts:
                    yield from enumerate_words(acts[i][p], [rows[i][u] for u in label], prob / len(opts))
        law = list(enumerate_words(start, list(range(n)), Fraction(1)))
        assert z == sum(prob * value for prob, value in law)
        tested += 1
        if z < 1:
            p = start
            current = sources
            while p != 0:
                alternatives = []
                for i in choices(p):
                    nx = [tuple(rows[i][u] for u in x) for x in current]
                    target = acts[i][p]
                    alternatives.append((sum(contribution(target, x) for x in nx), i, nx))
                value, i, current = min(alternatives, key=lambda item: item[0])
                assert value < 1
                p = acts[i][p]
            assert not any(at_end(x) for x in current)
            successful += 1
            strict += any(v > 0 for _, v in law)
    assert strict > 0
    return tested, successful, strict



def random_audit():
    rng = Random(773)
    detected = 0
    for n in range(3, 8):
        for _ in range(50):
            rows = [tuple(rng.randrange(n) for x in range(n)) for _ in range(2)]
            chosen = {p for p in combinations(range(n), 2) if rng.randrange(4)}
            good = lambda x, y: tuple(sorted((x,y))) in chosen
            pairs, G, d, incl = language_test(rows, good)
            exact, _ = safety_bfs(rows, good)
            for p in range(1, len(pairs)):
                if all(incl(p,q) for q in range(1, len(pairs))):
                    assert d.get(p) == exact
                    detected += 1
    return detected


if __name__ == "__main__":
    for m in range(4, 10):
        print("position count", m, "distinct bad languages, entry, full reset", chain_core(m, m))
        nonclosed(m)
    print("General-table witness certificates checked by full subset search:", random_audit())
    print("Matching DP comparisons, accepted certificates, accepted with a failing alternative:", matching_audit())
    rng = Random(627)
    for r in (9, 15, 21, 31, 43):
        print("Slow three-letter table size and exact opposite-pair cost:", r, slow_observation(r, rng))
