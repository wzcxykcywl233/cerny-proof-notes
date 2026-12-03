"""Build the quotient partitions from raw tables and replay every selected word."""
from collections import Counter, deque


def model(m):
    r = 1 << m
    core = tuple(range(r))
    shadows = []
    for j in range(m):
        head = j
        for low in range(1 << j):
            shadows.append((j, head ^ (1 << j) ^ low, head))
    c = core + tuple(x for _, x, _ in shadows)
    raw = [c]
    perms = [tuple(i ^ (1 << j) for i in core) for j in range(m)]
    for h in perms:
        raw.append(tuple(h[i] for i in c))
    for j in range(m):
        prep = {x: r + k for k, (g, x, _) in enumerate(shadows) if g == j}
        raw.append(tuple(prep.get(i, i) for i in c))
    raw.append(core + tuple(y for _, _, y in shadows))
    base = [core] + perms + [core] * (m + 1)
    return r, c, raw, base, tuple(range(1, m + 1))


def moved(states, word, raw):
    for b in word:
        states = tuple(raw[b][x] for x in states)
    return states


def connected(labels, edges):
    adjacency = [set() for _ in range(labels)]
    for a, b in edges:
        adjacency[a].add(b)
        adjacency[b].add(a)
    block = [-1] * labels
    index = 0
    for x in range(labels):
        if block[x] != -1:
            continue
        stack = [x]
        block[x] = index
        while stack:
            for y in adjacency[stack.pop()]:
                if block[y] == -1:
                    block[y] = index
                    stack.append(y)
        index += 1
    return block


def build(r, c, raw, base, cheap):
    for a in raw:
        for b, p in zip(raw, base):
            arcs = {(p[c[x]], c[b[x]]) for x in a if p[c[x]] != c[b[x]]}
            assert len({x for x, _ in arcs}) <= 1 or len({y for _, y in arcs}) <= 1
    core = tuple(range(r))
    part = core
    levels = []
    while max(part) > 0:
        q = max(part) + 1
        representatives = [part.index(i) for i in range(q)]
        queue = deque((i, ()) for i in core)
        seen = set(core)
        witness = None
        while queue and witness is None:
            x, u = queue.popleft()
            for b, row in enumerate(raw):
                if part[base[b][c[x]]] != part[c[row[x]]]:
                    witness = u + (b, 0)
                    break
            if witness is None:
                for b, row in enumerate(raw):
                    y = row[x]
                    if y not in seen:
                        seen.add(y)
                        queue.append((y, u + (b,)))
        assert witness and len(witness) <= len(c) - r + 2
        out = Counter(part[x] for x in moved(core, witness, raw))
        gain = [out[i] - part.count(i) for i in range(q)]
        pos = [i for i, v in enumerate(gain) if v > 0]
        neg = [i for i, v in enumerate(gain) if v < 0]
        assert pos and neg and min(len(pos), len(neg)) == 1
        first = (neg[0], pos[0])
        middle = deque([first])
        paths = {first: ()}
        while middle:
            i, j = middle.popleft()
            for a in cheap:
                edge = (part[raw[a][representatives[i]]], part[raw[a][representatives[j]]])
                if edge not in paths:
                    paths[edge] = paths[(i, j)] + (a,)
                    middle.append(edge)
        comp = connected(q, paths)
        short = {edge: witness + w for edge, w in paths.items() if len(w) <= 2 * q - 2}
        levels.append((part, short))
        updated = tuple(comp[i] for i in part)
        assert len(set(updated)) * 2 <= q
        part = updated
    return levels


def step(current, core, raw, levels):
    for part, choices in levels:
        inside = {part[i] for i in current}
        if not all((i in current) == (part[i] in inside) for i in core):
            continue
        for (a, b), word in choices.items():
            if a not in inside and b in inside:
                image = moved(core, word, raw)
                larger = {i for i in core if image[i] in current}
                assert len(larger) > len(current)
                return word, larger
    raise AssertionError("unpaid proper subset")


if __name__ == "__main__":
    for m in range(2, 8):
        r, labels, raw, base, cheap = model(m)
        levels = build(r, labels, raw, base, cheap)
        core = tuple(range(r))
        if r <= 8:
            for mask in range(1, (1 << r) - 1):
                step({i for i in core if mask >> i & 1}, core, raw, levels)
        chosen = []
        current = {0}
        while len(current) < r:
            word, current = step(current, core, raw, levels)
            chosen.append(word)
        full = (0,) + tuple(a for w in reversed(chosen) for a in w)
        assert len(set(moved(tuple(range(len(labels))), full, raw))) == 1
        assert len(full) <= 1 + (r - 1) * (len(labels) - r + 2 + 2 * r - 2)
        print("N", len(labels), "r", r, "levels", len(levels), "segments", len(chosen), "raw length", len(full))
