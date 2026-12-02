"""Verify sink-pair quotient routes against the original, unweighted actions."""
from collections import deque
from itertools import combinations
from random import Random


def image(letters, states, word):
    for a in word:
        states = {letters[a][x] for x in states}
    return states


def search(start, next_states, goal):
    start = frozenset(start)
    todo = deque([start])
    paths = {start: ()}
    while todo:
        node = todo.popleft()
        if goal(node):
            return paths[node]
        for a, other in next_states(node):
            other = frozenset(other)
            if other not in paths:
                paths[other] = paths[node] + (a,)
                todo.append(other)
    return None


def route(letters, audit):
    n = len(letters[0])
    if n == 1:
        return (), 0
    pairs = list(combinations(range(n), 2))
    def steps(s):
        return [(a, {row[x] for x in s}) for a, row in enumerate(letters)]

    def closure(s):
        seen = {s}
        todo = [s]
        while todo:
            x = todo.pop()
            for _, t in steps(x):
                y = tuple(sorted(t))
                if len(y) == 2 and y not in seen:
                    todo.append(y)
                    seen.add(y)
        return seen
    # A smallest forward closure is a sink SCC of the non-diagonal pair graph.
    edges = min(map(closure, pairs), key=lambda s: (len(s), sorted(s)))
    forest = []
    block = list(range(n))
    for x, y in sorted(edges):
        if block[x] != block[y]:
            old, new = block[y], block[x]
            block = [new if i == old else i for i in block]
            forest.append((x, y))
    roots = sorted(set(block))
    projection = [roots.index(i) for i in block]
    reduced = [[projection[row[i]] for i in roots] for row in letters]
    for a, row in enumerate(letters):
        assert all(reduced[a][projection[i]] == projection[row[i]] for i in range(n))
    prefix, earlier_bound = route(reduced, audit)
    active = image(letters, set(range(n)), prefix)
    block_id, = {projection[i] for i in active}
    marked = [p for p in forest if projection[p[0]] == block_id]
    local = ()
    for p in marked:
        assert tuple(sorted(p)) in edges
    distances = {p: search(p, steps, lambda z: len(z) == 1) for p in edges}
    diameter = max(len(word) for word in distances.values())
    bound = sum(min(diameter, len(edges)-j+1) for j in range(1, len(marked)+1))
    while len(active) > 1:
        live = {tuple(sorted(image(letters, set(p), local))) for p in marked}
        live = {p for p in live if len(p) == 2}
        assert live and live <= edges
        word = min((distances[p] for p in live), key=len)
        assert len(word) <= min(diameter, len(edges)-len(live)+1)
        local += word
        active = image(letters, active, word)
    assert len(local) <= bound
    assert len(image(letters, set(range(n)), prefix + local)) == 1
    audit.append((n, len(roots), len(edges), diameter))
    return prefix + local, earlier_bound + bound


def examples():
    rng = Random(24)
    checked = 0
    deepest = 0
    for n in range(3, 10):
        for _ in range(70):
            letters = [rng.sample(range(n), n),
                       [rng.randrange(n) for _ in range(n)]]
            shortest = search(range(n), lambda s: [
                (a, {row[x] for x in s}) for a, row in enumerate(letters)
            ], lambda z: len(z) == 1)
            if shortest is not None:
                audit = []
                word, bound = route(letters, audit)
                assert len(shortest) <= len(word) <= bound
                deepest = max(deepest, len(audit))
                checked += 1
    print('synchronizing samples', checked, 'maximum quotient layers', deepest)
    for s in range(2, 7):
        letters = []
        for side in (0, s):
            for k in range(s-1):
                row = list(range(2*s))
                row[side+k], row[side+k+1] = row[side+k+1], row[side+k]
                letters.append(row)
        letters.append([0]*(s+1)+list(range(s+1, 2*s)))
        nxt = lambda states: [(a, {row[x] for x in states}) for a, row in enumerate(letters)]
        shortest = search(range(2*s), nxt, lambda z: len(z) == 1)
        assert len(shortest) == s*(s+1)//2
        for a in range(s):
            for b in range(s, 2*s):
                assert len(search((a, b), nxt, lambda z: len(z) == 1)) == b-s+1
        print('dense bipartite orbit', s, 'edges', s*s, 'reset', len(shortest))


def tagged_cycles():
    for n in range(3, 9):
        full = set(range(2*n))
        letters = [
            [2*((x//2+1) % n)+x%2 for x in range(2*n)],
            [x^1 if x//2 == 0 else x for x in range(2*n)],
            [0 if x == 2*(n-1) else 2*(x//2) for x in range(2*n)],
        ]
        def steps(s):
            return [(a, {row[x] for x in s}) for a, row in enumerate(letters)]
        shortest = search(full, steps, lambda z: len(z) == 1)
        assert len(shortest) == 1+(n-1)**2
        actual = []
        for x in full:
            star = {q for q in full if q == x or q//2 != x//2}
            actual.append(len(search(star, steps, lambda z: len(z) == 1)))
        assert min(actual) == (n-1)**2
        # The ordered orbit includes both orientations of every cross-block pair.
        seen, todo = {(0, 2)}, [(0, 2)]
        while todo:
            x, y = todo.pop()
            for row in letters:
                p = (row[x], row[y])
                if p[0] != p[1] and p not in seen:
                    assert p[0]//2 != p[1]//2
                    seen.add(p)
                    todo.append(p)
        assert len(seen) == 4*n*(n-1)
        if n >= 5:
            classes = collision_languages(letters)
            cross = {tuple(sorted(edge)) for edge in seen}
            assert len({classes[p] for p in cross}) == len(cross)
        print("tagged cycle", n, "reset", len(shortest), "minimum star", min(actual))


def collision_languages(letters):
    n = len(letters[0])
    pairs = list(combinations(range(n), 2))
    def step(p, row):
        if p is None or row[p[0]] == row[p[1]]:
            return None
        return tuple(sorted((row[p[0]], row[p[1]])))
    nodes = [None]+pairs
    classes = {p: int(p is not None) for p in nodes}
    while True:
        labels = {}
        refined = {}
        for p in nodes:
            signature = (classes[p], tuple(classes[step(p, row)] for row in letters))
            refined[p] = labels.setdefault(signature, len(labels))
        if len(labels) == len(set(classes.values())):
            return refined
        classes = refined


def block_witnesses():
    for g, k in ((3, 2), (4, 3), (6, 4)):
        n = k*g+1
        for all_permutations in (False, True):
            letters = []
            for j in range(k):
                cycle = list(range(n))
                for a in range(g):
                    cycle[j*g+a] = j*g+(a+1) % g
                letters.append(cycle)
                if all_permutations:
                    switch = list(range(n))
                    switch[j*g], switch[j*g+1] = switch[j*g+1], switch[j*g]
                    letters.append(switch)
            for j in range(k-1):
                switch = list(range(n))
                for a in range(g):
                    x, y = j*g+a, (j+1)*g+a
                    switch[x], switch[y] = switch[y], switch[x]
                letters.append(switch)
            erase = list(range(n))
            erase[:g] = [n-1]*g
            letters.append(erase)
            classes = collision_languages(letters)
            distinct = set()
            steps = lambda s: [(a, {row[x] for x in s}) for a, row in enumerate(letters)]
            for j in range(k):
                block = range(j*g,(j+1)*g)
                labels = {classes[p] for p in combinations(block,2)}
                assert len(labels) == 1 and labels.isdisjoint(distinct)
                distinct.update(labels)
                assert len(search(block, steps, lambda s: len(s) == 1)) == j+1
            pair = (0,1)
            seen, todo = {pair}, [pair]
            while todo:
                x, y = todo.pop()
                for row in letters:
                    q = row[x], row[y]
                    if q[0] != q[1] and q not in seen:
                        seen.add(q)
                        todo.append(q)
            assert len(seen) == (k*g*(g-1) if all_permutations else k*g)
            print('collision-language witness', g, 'blocks', k, 'classes', len(distinct),
                  'ordered arcs', len(seen), 'all permutations', all_permutations)


def check_all_merged_pairs():
    rng = Random(1837)
    stages = 0
    for n in range(3, 10):
        for _ in range(16):
            maps = [rng.sample(range(n), n), [rng.randrange(n) for _ in range(n)]]
            active = set(range(n))
            while len(active) >= 2:
                def steps(states):
                    return [(i, {row[x] for x in states}) for i, row in enumerate(maps)]
                word = search(active, steps, lambda states: len(states) < len(active))
                if word is None:
                    break
                used = set()
                previous = active
                for i, letter in enumerate(word):
                    suffix = word[i:]
                    merged = {pair for pair in combinations(sorted(active), 2)
                              if len(image(maps, set(pair), suffix)) == 1}
                    if i == 0:
                        number = len(merged)
                    assert len(merged) == number and not merged.intersection(used)
                    used.update(merged)
                    active = {maps[letter][x] for x in active}
                assert len(active) < len(previous) and len(word)*number <= n*(n-1)//2
                stages += 1
    print('all simultaneous merged pairs checked at', stages, 'greedy stages')


if __name__ == '__main__':
    examples()
    tagged_cycles()
    block_witnesses()
    check_all_merged_pairs()
