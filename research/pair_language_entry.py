import itertools
from collections import deque
from random import Random


def pair_dfa(rows):
    n = len(rows[0])
    pairs = list(itertools.combinations(range(n), 2))
    ids = {p: i + 1 for i, p in enumerate(pairs)}
    table = [[0] * len(rows)]
    for x, y in pairs:
        table.append([ids.get(tuple(sorted((f[x], f[y]))), 0) for f in rows])
    return ids, table


def forced_edges(table, starts):
    # Shortest distinguishing word makes the first pair collapse and the second survive.
    # A reverse search in the pair-of-pairs graph factors the predecessors by input letter.
    total = len(table)
    alphabet = len(table[0])
    back = [[[] for _ in range(total)] for _ in range(alphabet)]
    for p, row in enumerate(table):
        for a, nxt in enumerate(row):
            back[a][nxt].append(p)
    fail = {(0, e) for e in range(1, total)}
    todo = deque(fail)
    while todo:
        u, v = todo.popleft()
        for before in back:
            for p in before[u]:
                for e in before[v]:
                    if (p, e) not in fail:
                        fail.add((p, e))
                        todo.append((p, e))
    return {e for e in range(1, total) if any((p, e) not in fail for p in starts)}, fail


def direct_distinction(table, p, e):
    todo = deque([(p, e)])
    seen = set(todo)
    while todo:
        a, b = todo.popleft()
        if a == 0 and b != 0:
            return True
        for nxt in zip(table[a], table[b]):
            if nxt not in seen:
                todo.append(nxt)
                seen.add(nxt)
    return False


def roots(n, edges):
    parent = list(range(n))
    def find(x):
        while parent[x] != x:
            x = parent[x]
        return x
    for u, v in edges:
        parent[find(u)] = find(v)
    return [find(x) for x in range(n)]


def set_word(rows, start):
    start = frozenset(start)
    todo = deque([(start, ())])
    seen = {start}
    while todo:
        state, word = todo.popleft()
        if len(state) == 1:
            return word
        for a, row in enumerate(rows):
            nxt = frozenset(row[x] for x in state)
            if nxt not in seen:
                seen.add(nxt)
                todo.append((nxt, word + (a,)))
    raise ValueError("unsynchronizable")


def check(m, randomized, rng):
    first = list(range(1, m)) + [0]
    second = list(range(m - 1)) + [0]
    base = [first, second]
    if randomized:
        base.append([rng.randrange(m) for _ in range(m)])
    n = m + m*m
    def cell(x, y):
        return m + m*x + y
    bg = [f + [cell(f[x], f[y]) for x in range(m) for y in range(m)] for f in base]
    ids, table = pair_dfa(bg)
    witness = [ids[p] for p in itertools.combinations(range(m), 2)]
    edges, fail = forced_edges(table, witness)
    comp = roots(n, (p for p, i in ids.items() if i in edges))
    assert len(set(comp)) == 2 and set(comp[:m]).isdisjoint(comp[m:])
    if m == 2:
        for p, e in itertools.product(range(len(table)), repeat=2):
            assert ((p, e) in fail) == direct_distinction(table, p, e)
    entry = set_word(base, range(m))
    alive = set(range(n))
    aux = set(range(m))
    for a in entry:
        alive = {bg[a][x] for x in alive}
        aux = {base[a][x] for x in aux}
        assert alive == aux | {cell(x, y) for x in aux for y in aux}
    assert len(alive) == 2 and len(entry) <= (m-1) * m * (m-1) // 2
    gate = [cell(i, i) for i in range(m)]
    gate += [cell(i, i) if i == j else i for i in range(m) for j in range(m)]
    assert len({gate[x] for x in alive}) == 1
    print("states", n, "background letters", len(bg), "entry", len(entry),
          "components forced by witness", len(set(comp)))


def check_joint_premises():
    rows = ((3, 2, 1, 2), (0, 1, 0, 2))
    ids, table = pair_dfa(rows)
    p, q = ids[0, 1], ids[2, 3]
    def forced(premises, test):
        origin = tuple(premises) + (test,)
        seen = {origin}
        todo = deque(seen)
        while todo:
            points = todo.popleft()
            if not any(points[:-1]) and points[-1]:
                return False
            for a in range(len(rows)):
                nxt = tuple(table[x][a] for x in points)
                if nxt not in seen:
                    seen.add(nxt)
                    todo.append(nxt)
        return True

    identity = tuple(range(4))
    semigroup = {identity}
    todo = deque([identity])
    while todo:
        f = todo.popleft()
        for row in rows:
            g = tuple(row[x] for x in f)
            if g not in semigroup:
                semigroup.add(g)
                todo.append(g)
    assert len(semigroup) == 67
    assert all({g[i] for g in semigroup} == set(range(4)) for i in range(4))
    assert any(len(set(g)) == 1 for g in semigroup)
    kernels = [{ids[x, y] for x, y in ids if g[x] == g[y]} for g in semigroup]
    for premises, expected in [((p,), {p}), ((q,), {q}), ((p, q), set(ids.values()))]:
        product_answer = {e for e in ids.values() if forced(premises, e)}
        explicit_answer = set.intersection(*(K for K in kernels if set(premises) <= K))
        assert expected == product_answer == explicit_answer
    print("Joint implications verified on", len(semigroup), "reachable transformations")


def check_cerny(n):
    identity = tuple(range(n))
    rows = (tuple(range(1, n)) + (0,), tuple(range(n-1)) + (0,))
    semigroup = {identity}
    todo = deque([identity])
    pairs = list(itertools.combinations(range(n), 2))
    all_edges = (1 << len(pairs)) - 1
    kernel_ranks = {}
    while todo:
        f = todo.popleft()
        edges = sum(1 << i for i, (x, y) in enumerate(pairs) if f[x] == f[y])
        kernel_ranks[edges] = len(set(f))
        for a in rows:
            g = tuple(a[x] for x in f)
            if g not in semigroup:
                semigroup.add(g)
                todo.append(g)
    results = []
    for s in range(1, n//2 + 1):
        best_rank = best_components = n
        for selected in itertools.combinations(range(len(pairs)), s):
            premises = sum(1 << e for e in selected)
            intersection = all_edges
            max_rank = 1
            for edges, rank in kernel_ranks.items():
                if edges & premises == premises:
                    intersection &= edges
                    max_rank = max(max_rank, rank)
            components = roots(n, (pair for i, pair in enumerate(pairs) if intersection & (1 << i)))
            best_rank = min(best_rank, max_rank)
            best_components = min(best_components, len(set(components)))
        assert best_rank == (n + 2*s - 1) // (2*s)
        assert best_components == n - 2*s + 1
        results.append((best_rank, best_components))
    print("Cerny", n, "all true transformations", len(semigroup),
          "min worst ranks and fixed-kernel components", results)


def check_stopped_prefixes():
    rows = ((2, 4, 3, 5, 0, 2), (3, 5, 5, 1, 0, 2))
    ids, table = pair_dfa(rows)
    distance = {0: 0}
    for _ in range(len(table)):
        for p, moves in enumerate(table):
            candidates = [1 + distance[q] for q in moves if q in distance]
            if p and candidates:
                distance[p] = min(candidates + ([distance[p]] if p in distance else []))
    assert len(distance) == len(table)
    start = ids[4, 5]
    assert distance[start] == 4
    def thin(s):
        return len({x // 2 for x in s}) == len(s)
    assert all(not thin(set(f)) for f in rows)
    assert all(any(f[i]//2 != f[i+1]//2 for i in (0, 2, 4)) for f in rows)
    frontier = [(start, set(range(6)), "")]
    ends = {}
    while frontier:
        p, active, word = frontier.pop()
        if not p:
            ends[word] = active
            continue
        for a, q in enumerate(table[p]):
            if distance[q] + 1 == distance[p]:
                frontier.append((q, {rows[a][x] for x in active}, word + str(a)))
    assert ends == {"1111": {2, 5}, "0111": {1, 2, 5}}
    assert all(thin(s) for s in ends.values())
    assert any(not thin({f[x] for x in s}) for s in ends.values() for f in rows)
    for u, v in itertools.combinations(range(6), 2):
        for i in (0, 2, 4):
            todo = deque([(start, u, v)])
            seen = set(todo)
            while todo:
                p, x, y = todo.popleft()
                if not p:
                    assert {x, y} != {i, i+1}
                    continue
                for a, q in enumerate(table[p]):
                    if distance[q] + 1 != distance[p]:
                        continue
                    nxt = (q, rows[a][x], rows[a][y])
                    if nxt not in seen:
                        todo.append(nxt)
                        seen.add(nxt)
    print("Direct thin entry", sorted(ends), "from both letters splitting blocks")


if __name__ == "__main__":
    check_stopped_prefixes()
    for n in range(3, 8):
        check_cerny(n)
    check_joint_premises()
    rng = Random(29)
    for m in (2, 3, 4):
        for randomized in (False, True):
            check(m, randomized, rng)
