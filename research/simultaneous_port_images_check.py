"""Raw image graph, two distinct notions of image extension, and explicit witnesses."""
from collections import deque
pop = getattr(int, 'bit_count', lambda n: bin(n).count('1'))


def table(p, exits):
    a = [(i + 1) % p + t * p for t in (0, 1) for i in range(p)]
    f = [i + p if i in exits else i for i in range(p)] + [exits.get(i, i) for i in range(p)]
    return a, f


def image(source, word, rows):
    for ch in word:
        source = {rows[ch == "f"][x] for x in source}
    return source


def mask(states):
    return sum(1 << i for i in states)


def points(x):
    while x:
        low = x & -x
        yield low.bit_length() - 1
        x ^= low


def block_table(row):
    groups = []
    for i in range(0, len(row), 8):
        g = [0]
        for dest in row[i:i + 8]:
            g.extend([m | (1 << dest) for m in g])
        groups.append(g)
    return groups


def move(state, groups):
    result = 0
    for g in groups:
        result |= g[state & 255]
        state >>= 8
    return result


def graph(rows):
    full = (1 << len(rows[0])) - 1
    queue = deque([full])
    parents = {full: None}
    edges = {}
    tables = list(map(block_table, rows))
    while queue:
        s = queue.popleft()
        edges[s] = [move(s, tbl) for tbl in tables]
        for letter, nxt in zip("af", edges[s]):
            if nxt not in parents:
                parents[nxt] = s, letter
                queue.append(nxt)
    return edges, parents


def path(parents, end):
    rev = []
    while parents[end] is not None:
        end, ch = parents[end]
        rev.append(ch)
    return end, "".join(reversed(rev))


def distances(edges, roots, min_rank=0):
    origins = dict.fromkeys(roots)
    dist = dict.fromkeys(origins, 0)
    queue = deque(origins)
    while queue:
        s = queue.popleft()
        for ch, nxt in zip("af", edges[s]):
            if nxt not in origins and pop(nxt) >= min_rank:
                queue.append(nxt)
                dist[nxt] = dist[s] + 1
                origins[nxt] = s, ch
    return dist, origins


def frame(p, exits, t=0):
    return {(i + t) % p + (p if i in exits else 0) for i in range(p)}


def raw_certificate(rows, path_from_full, end, parents):
    source, word = path(parents, end)
    full, prefix = path(path_from_full, source)
    S = set(points(source))
    E = set(points(end))
    assert image(set(points(full)), prefix, rows) == S and image(S, word, rows) == E
    return prefix, tuple(sorted(S)), word, tuple(sorted(E))


def audit_small(p, exits):
    rows = table(p, exits)
    edges, paths = graph(rows)
    full = (1 << (2 * p)) - 1
    expected = {full}
    for t in range(p):
        F = mask(frame(p, exits, t))
        s = F
        while s:
            expected.add(s)
            s = (s - 1) & F
    assert set(edges) == expected
    max_into = max_onto = 0
    for rank in range(1, p + 1):
        dist, parents = distances(edges, (x for x in edges if pop(x) > rank))
        for s in edges:
            if pop(s) != rank:
                continue
            end = s
            z = s
            while z:
                if z in dist and dist[z] < dist[end]:
                    end = z
                z = (z - 1) & s
            max_into = max(max_into, dist[end])
            max_onto = max(max_onto, dist[s])
            for terminal in {s, end}:
                prefix, source, word, last = raw_certificate(rows, paths, terminal, parents)
                assert len(source) > rank and mask(last) & s == mask(last)
                if terminal == s:
                    assert mask(last) == s
    assert max_onto <= 3 * p
    return len(edges) - 1, max_into, max_onto


def dense(h):
    p = 2 * h + 1
    exits = dict.fromkeys(range(h), h)
    rows = table(p, exits)
    F = frame(p, exits)
    y = (h + 2) * h % p
    target = {q for q in F if q % p != y}
    start = frame(p, exits, h - 1)
    word = "f" + ("a" * h + "f") * (h - 1)
    assert image(start, word, rows) == target and len(word) == h * h
    if h % 2:
        assert image(F, "f", rows) < target
    full = set(range(2 * p))
    assert image(full, "ff" + "a" * (h + 1) + "ff", rows) == {h}
    assert image(full, "f" + "a" * (h - 1), rows) == start

    # A path to rank p-1 cannot traverse lower rank. The proof characterizes
    # all larger reachable sources as Q and the p frames. BFS here uses the
    # raw rows, with no frame or hole quotienting during the search.
    if h <= 11:
        tbl = list(map(block_table, rows))
        roots = [mask(full)] + [mask(frame(p, exits, j)) for j in range(p)]
        parents = dict.fromkeys(roots)
        queue = deque(roots)
        goal = mask(target)
        while goal not in parents and queue:
            s = queue.popleft()
            for ch, col in zip("af", tbl):
                nxt = move(s, col)
                if nxt not in parents and pop(nxt) >= p - 1:
                    parents[nxt] = s, ch
                    queue.append(nxt)
        root, opt = path(parents, goal)
        assert len(opt) == h * h and image(set(points(root)), opt, rows) == target
    return h * h, h + 5


if __name__ == "__main__":
    for p, exits in [(7, {0: 3, 2: 3}), (8, {0: 2, 1: 4}), (9, {0: 3, 1: 3, 2: 3})]:
        print("p, ports, number of proper images, max into, max onto:",
              p, len(exits), *audit_small(p, exits))
    for h in (3, 4, 5, 6, 7, 9, 11, 31, 51):
        print("p, h, onto, reset construction:", 2 * h + 1, h, *dense(h))
