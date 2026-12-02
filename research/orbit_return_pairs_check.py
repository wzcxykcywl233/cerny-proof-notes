"""Construct short returns or a permutation quotient and check pair distances."""
from collections import deque
from itertools import combinations
from random import Random


def trajectory(x, word, rows):
    for a in word:
        x = rows[a][x]
    return x


def routes(start, rows, alphabet, allowed):
    paths = {start: ()}
    todo = deque([start])
    while todo:
        x = todo.popleft()
        for a in alphabet:
            y = rows[a][x]
            if y in allowed and y not in paths:
                paths[y] = paths[x] + (a,)
                todo.append(y)
    return paths


def returns_to(block, rows, alphabet):
    n = len(rows[0])
    reverse = [[] for _ in range(n)]
    for a in alphabet:
        for x, y in enumerate(rows[a]):
            reverse[y].append((x, a))
    tails = {x: () for x in block}
    todo = deque(tails)
    while todo:
        y = todo.popleft()
        for x, a in reverse[y]:
            if x not in tails:
                tails[x] = (a,) + tails[y]
                todo.append(x)
    return tails


def coherent_return(block, rows, allowed, start, vacancy, tails):
    outside = set(range(len(rows[0]))) - block
    paths = routes(start, rows, allowed, outside)
    shadow = {i: trajectory(vacancy, path, rows) for i, path in paths.items()}
    for i, path in paths.items():
        for a in allowed:
            j = rows[a][i]
            actual = rows[a][shadow[i]]
            if j in block:
                if actual != j:
                    return path + (a,), None
            elif actual != shadow[j]:
                for prefix in (path + (a,), paths[j]):
                    word = prefix + tails[j]
                    if trajectory(start, word, rows) != trajectory(vacancy, word, rows):
                        return word, None
                raise AssertionError("two distinct shadows became equal")
    return None, shadow


def classify(block, rows):
    n = len(rows[0])
    allowed = []
    exits = []
    for a, row in enumerate(rows):
        values = {row[x] for x in block}
        if len(values) < len(block):
            return (a,), None
        if values == block:
            allowed.append(a)
        else:
            assert len(values - block) == len(block - values) == 1
            exits.append((a, next(iter(values - block)), next(iter(block - values))))
    tails = returns_to(block, rows, allowed)
    assert len(tails) == n
    glued = {x: x for x in block}
    for a, start, vacancy in exits:
        v, local = coherent_return(block, rows, allowed, start, vacancy, tails)
        if v is not None:
            w = (a,) + v
            end = {trajectory(x, w, rows) for x in block}
            assert end <= block and len(end) == len(block) - 1
            assert len(w) <= 1 + 2 * (n - len(block))
            return w, None
        for i, x in local.items():
            assert i not in glued or glued[i] == x
            glued[i] = x
    assert len(glued) == n
    for a, row in enumerate(rows):
        for i in range(n):
            expected = row[glued[i]] if a in allowed else glued[i]
            assert glued[row[i]] == expected
    return None, glued


def pair_distances(rows):
    n = len(rows[0])
    reverse = {pair: [] for pair in combinations(range(n), 2)}
    reverse[()] = []
    for pair in combinations(range(n), 2):
        for row in rows:
            x, y = sorted(row[i] for i in pair)
            reverse[() if x == y else (x, y)].append(pair)
    dist = {(): 0}
    todo = deque([()])
    while todo:
        target = todo.popleft()
        for pair in reverse[target]:
            if pair not in dist:
                dist[pair] = dist[target] + 1
                todo.append(pair)
    return dist


def random_table(sizes, rng, coherent=False):
    n = sum(sizes)
    blocks = []
    k = 0
    for size in sizes:
        blocks.append(list(range(k, k + size)))
        k += size
    rows = []
    for i, block in enumerate(blocks):
        for j in range(1, len(block)):
            low = j - 1 if coherent else rng.randrange(j)
            row = list(range(n))
            for l, other in enumerate(blocks):
                if l == i or coherent:
                    u, v = other[low], other[j]
                    row[u], row[v] = v, u
                else:
                    image = list(other)
                    rng.shuffle(image)
                    for u, v in zip(other, image):
                        row[u] = v
            rows.append(tuple(row))
    for i, block in enumerate(blocks):
        other = blocks[(i + 1) % len(blocks)]
        x = rng.choice(block)
        y = other[block.index(x)] if coherent else rng.choice(other)
        row = list(range(n))
        row[x] = y
        rows.append(tuple(row))
    return blocks, rows


def test_table(blocks, rows):
    n = len(rows[0])
    dist = pair_distances(rows)
    sync = len(dist) == 1 + n * (n - 1) // 2
    obstructed = False
    for block in map(set, blocks):
        if len(block) > 1:
            w, quotient = classify(block, rows)
            if quotient is not None:
                assert not sync
                obstructed = True
            else:
                assert len({trajectory(x, w, rows) for x in block}) < len(block)
    if not sync:
        assert obstructed
        return False
    owner = {x: i for i, b in enumerate(blocks) for x in b}
    for x, y in combinations(range(n), 2):
        s, t = owner[x], owner[y]
        b = max(len(blocks[s]), len(blocks[t]))
        limit = 2*n - 3 if s == t else (n - 1 if b == 1 else 2*n - 3 + n - b)
        assert dist[x, y] <= limit
    return True


def reset_length(rows):
    full = frozenset(range(len(rows[0])))
    queue = deque([(full, 0)])
    seen = {full}
    while queue:
        s, length = queue.popleft()
        if len(s) == 1:
            return length
        for row in rows:
            t = frozenset(row[x] for x in s)
            if t not in seen:
                seen.add(t)
                queue.append((t, length + 1))
    return None


def check_lift(rng):
    totals = [0, 0]
    for n in range(2, 8):
        for _ in range(20):
            rows = [tuple(rng.randrange(n) for x in range(n)) for a in range(2)]
            lifted = [tuple(2 * row[x] + t for x in range(n) for t in (0, 1))
                      for row in rows]
            lifted += [tuple(i ^ 1 for i in range(2 * n)), tuple(i - i % 2 for i in range(2 * n))]
            threshold = reset_length(rows)
            assert reset_length(lifted) == (None if threshold is None else threshold + 1)
            totals[threshold is not None] += 1
    return totals


def singular_family(m):
    # Core 0..m-1, outside m..2m-1. The first row is the exit.
    n = 2 * m
    e = list(range(n))
    e[0] = m
    for i in range(m, n):
        e[i] = m + ((i - m + 1) % m)
    rows = [e]
    for i in range(m - 1):
        s = list(range(m)) + [1] * m
        s[i], s[i + 1] = s[i + 1], s[i]
        rows.append(s)
    assert all(len(set(row)) < n for row in rows)
    block = set(range(m))
    w, obstruction = classify(block, rows)
    assert w and obstruction is None
    dist = pair_distances(rows)
    assert len(dist) == 1 + n * (n - 1) // 2
    threshold = reset_length(rows)
    assert threshold == m * (m + 1) // 2 - 1
    if m in (3, 4):
        from serial_prefix_menu_check import degree_two_menu
        menu = degree_two_menu(rows)
        assert all((a,) in {w for w, _ in menu} for a in (0, 2))
        current = set(range(1, m))
        used = 2
        for i in range(2, m):
            winners = [w for w, f in menu if len(w) == i + 1 and f[i] == f[1]]
            assert winners
            for word in winners:
                image = current.copy()
                for step, a in enumerate(word, 1):
                    image = {rows[a][x] for x in image}
                    assert len(image) == len(current) - (step == len(word))
                assert image == current - {i}
            used += len(winners[0])
            current.remove(i)
        assert used == threshold and current == {1}
    return threshold


if __name__ == "__main__":
    rng = Random(3102)
    totals = {True: 0, False: 0}
    for sizes in ([2, 2], [2, 3], [3, 3, 3], [2, 1, 3, 2], [2, 3, 1, 4, 2], [1, 1, 1]):
        for trial in range(30):
            coherent = trial % 3 == 0 and len(set(sizes)) == 1
            result = test_table(*random_table(sizes, rng, coherent))
            totals[result] += 1
    print("verified random simple-gate tables (sync, nonsync):", totals[True], totals[False])
    print("all-singular family reset thresholds:", [singular_family(m) for m in range(3, 10)])
    print("tag lifts (nonsync, sync):", check_lift(rng))
