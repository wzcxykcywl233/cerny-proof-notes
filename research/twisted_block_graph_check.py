"""Raw-row return tests, pair BFS and rank-one graph. Standard library only."""
from collections import deque
from itertools import combinations, product
from random import Random


def block_table(sizes, arcs, gates, permutations):
    offsets = [0]
    for size in sizes:
        offsets.append(offsets[-1] + size)
    blocks = [tuple(range(lo, hi)) for lo, hi in zip(offsets, offsets[1:])]
    n = offsets[-1]
    rows = list(permutations)
    for (i, j), (x, y, twist) in zip(arcs, gates):
        line = list(twist)
        line[blocks[i][x]] = twist[blocks[j][y]]
        rows.append(tuple(line))
    return blocks, tuple(rows)


def edge_rows(sizes, rng=None):
    n = sum(sizes)
    rows = []
    for i, size in enumerate(sizes):
        for j in range(size - 1):
            row = []
            offset = 0
            for l, count in enumerate(sizes):
                part = list(range(offset, offset + count))
                if i == l or rng is None:
                    part[j], part[j + 1] = part[j + 1], part[j]
                else:
                    rng.shuffle(part)
                row.extend(part)
                offset += count
            assert len(row) == n
            if tuple(row) not in rows:
                rows.append(tuple(row))
    return tuple(rows)


def pure_distances(rows):
    n = len(rows[0])
    reverse = {p: [] for p in combinations(range(n), 2)}
    reverse[()] = []
    for p in combinations(range(n), 2):
        for row in rows:
            i, j = sorted(row[x] for x in p)
            reverse[(i, j) if i != j else ()].append(p)
    dist = {(): 0}
    q = deque([()])
    while q:
        s = q.popleft()
        for t in reverse[s]:
            if t not in dist:
                dist[t] = dist[s] + 1
                q.append(t)
    return dist


def classify(block, rows):
    """Independent pair search; on failure unite all predicted vacancies."""
    B = set(block)
    n = len(rows[0])
    allowed, gates = [], []
    for a, row in enumerate(rows):
        image = {row[x] for x in B}
        if image == B:
            allowed.append(a)
        else:
            z, = image - B
            h, = B - image
            gates.append((a, z, h))
    seen_shadows = {x: x for x in B}
    for a, z, h in gates:
        visited = {(z, h)}
        todo = deque([(z, h, ())])
        local = {}
        while todo:
            i, j, word = todo.popleft()
            if i in B:
                if i != j:
                    assert len(word) <= 2 * (n - len(B))
                    ends = B
                    for letter in (a,) + word:
                        ends = {rows[letter][x] for x in ends}
                    assert ends <= B and len(ends) == len(B) - 1
                    return (a,) + word, None
                continue
            local.setdefault(i, set()).add(j)
            for letter in allowed:
                row = rows[letter]
                pair = (row[i], row[j])
                if pair not in visited:
                    visited.add(pair)
                    todo.append((*pair, word + (letter,)))
        for i, values in local.items():
            value, = values
            assert seen_shadows.get(i, value) == value
            seen_shadows[i] = value
    assert len(seen_shadows) == n
    return None, seen_shadows


def verify(blocks, rows):
    n = len(rows[0])
    dist = pure_distances(rows)
    sync = len(dist) == 1 + n * (n - 1) // 2
    failures = []
    for block in blocks:
        if len(block) == 1:
            continue
        w, numbering = classify(block, rows)
        if numbering is not None:
            assert all({numbering[x] for x in other} == set(block) and
                       len(other) == len(block) for other in blocks)
            failures.append((block, numbering))
    if sync:
        assert len(failures) <= 1
        assert max(dist.values()) <= 3 * n
    else:
        assert len(failures) == len(blocks)
        B, labels = failures[0]
        for row in rows:
            effective = {x: labels[row[x]] for x in B}
            assert set(effective.values()) == set(B)
            assert all(labels[row[x]] == effective[labels[x]] for x in range(n))
    return sync, len(failures)


def defect_graph(rows):
    n = len(rows[0])
    full = set(range(n))
    start = set()
    for row in rows:
        if len(set(row)) == n - 1:
            missing, = full - set(row)
            dup = next(y for y in row if row.count(y) == 2)
            start.add((missing, dup))
    found = set(start)
    todo = deque(start)
    while todo:
        hole, dup = todo.popleft()
        positions = [x for x in full if x != hole] + [dup]
        for row in rows:
            new = [row[x] for x in positions]
            residue = set(new)
            if len(residue) != n - 1:
                continue
            miss, = full - residue
            double = next(y for y in new if new.count(y) == 2)
            if (miss, double) not in found:
                found.add((miss, double))
                todo.append((miss, double))
    return found


def subset_bfs(rows):
    n = len(rows[0])
    full = (1 << n) - 1
    actions = []
    for row in rows:
        t = [0] * (full + 1)
        for s in range(1, full+1):
            bit = s & -s
            t[s] = t[s ^ bit] | (1 << row[bit.bit_length()-1])
        actions.append(t)
    seen = {full: 0}
    queue = deque([full])
    while queue:
        s = queue.popleft()
        for t in actions:
            end = t[s]
            if end not in seen:
                seen[end] = seen[s] + 1
                queue.append(end)
    return seen


def check_complete(rows):
    """Compute both sides independently for modest state counts."""
    n = len(rows[0])
    edges = defect_graph(rows)
    reach = [{i} for i in range(n)]
    for x, y in edges:
        reach[x].add(y)
    for mid in range(n):
        for back in reach:
            if mid in back:
                back.update(reach[mid])
    strong = all(len(s) == n for s in reach)
    assert (len(subset_bfs(rows)) == (1 << n) - 1) == strong
    return strong


def example(k, size):
    sizes = [size] * k
    n = sum(sizes)
    arcs = [(i, (i + 1) % k) for i in range(k)]
    twist = list(range(n))
    twist[1], twist[2] = twist[2], twist[1]
    gates = [(0, 0, tuple(twist) if i == 0 else tuple(range(n))) for i in range(k)]
    blocks, rows = block_table(sizes, arcs, gates, edge_rows(sizes))
    assert verify(blocks, rows)[0]
    edges = defect_graph(rows)
    assert all(x % size == y % size for x, y in edges)
    assert all((i * size + z, ((i+1) % k) * size + z) in edges
               for i in range(k) for z in range(size))
    subset = subset_bfs(rows)
    for z in range(size):
        excluded = sum(1 << (i * size + z) for i in range(k))
        assert ((1 << n) - 1) ^ excluded not in subset
    threshold = min(subset[1 << i] for i in range(n) if 1 << i in subset)
    assert threshold >= size * (size-1) // 2
    print("columns:", k, size, "all defect-one edges:", len(edges),
          "reachable subsets:", len(subset), "reset:", threshold)


def varied():
    rng = Random(3215)
    totals = [0, 0]
    for sizes in ([3, 3, 3], [3, 4, 2], [2, 2, 2, 2, 2], [4, 3, 2, 3], [1, 4, 1, 2]):
        k = len(sizes)
        for rep in range(20):
            arcs = [(i, (i+1)%k) for i in range(k)] + [(0, 2), (1, 0), (0, 2)]
            aligned = len(set(sizes)) == 1 and rep % 4 == 0
            perms = edge_rows(sizes, None if aligned else rng)
            gates = []
            for i, j in arcs:
                twist = []
                offset = 0
                common = list(range(sizes[0]))
                rng.shuffle(common)
                for size in sizes:
                    labels = list(range(size))
                    if aligned:
                        labels = common
                    else:
                        rng.shuffle(labels)
                    twist.extend(offset + v for v in labels)
                    offset += size
                source = rng.randrange(sizes[i])
                target = source if aligned else rng.randrange(sizes[j])
                gates.append((source, target, tuple(twist)))
            blocks, rows = block_table(sizes, arcs, gates, perms)
            ok, _ = verify(blocks, rows)
            totals[ok] += 1
            if rep < 4 and sum(sizes) <= 12:
                complete = check_complete(rows)
                if len(set(sizes)) > 1:
                    assert complete
    print("varied multigraphs (nonsync,sync):", totals)


def two_point_census():
    # Diagonal simultaneous transposition; arbitrary source, target and twist at each gate.
    k = 3
    sizes = [2] * k
    perms = edge_rows(sizes)
    choices = []
    for i in range(k):
        choices_i = []
        j = (i + 1) % k
        for x, y, moves in product(range(2), range(2), product(range(2), repeat=k)):
            sigma = tuple(2 * b + (s ^ moves[b]) for b in range(k) for s in range(2))
            row = list(sigma)
            row[2 * i + x] = sigma[2 * j + y]
            choices_i.append((tuple(row), (len(set(moves)) == 1), x ^ y))
        choices.append(choices_i)
    totals = [0, 0]
    for options in product(*choices):
        rows = perms + tuple(t[0] for t in options)
        dist = pure_distances(rows)
        sync = len(dist) == 16
        quotient = all(t[1] for t in options) and sum(t[2] for t in options) % 2 == 0
        assert sync != quotient
        if sum(totals) % 257 == 0:
            assert check_complete(rows) == sync
        if sync:
            assert max(dist.values()) <= 18
        totals[sync] += 1
    assert totals == [256, 32512]
    print("all two-point three-block rings with diagonal swap (nonsync,sync):", totals)


if __name__ == "__main__":
    varied()
    for k, n in ((3, 3), (4, 3), (3, 4)):
        example(k, n)
    two_point_census()
