"""Exact lower bounds from inconsistent parity equations on the surviving pairs.

Run with two integers for an inclusive range of p. By default check p=3,...,32.
No external dependencies. Each accepted upper bound is replayed on the original DFA.
"""
from collections import deque
import sys


def dzyga_automaton(p):
    n = 3 * p
    a, b = list(range(n)), list(range(n))
    for lo, hi, row in ((1, 2*p-1, a), (2*p+2, n-1, a),
                        (0, 2*p, b), (2*p+1, n-1, b)):
        for x in range(lo, hi, 2):
            row[x], row[x+1] = x+1, x
    a[2*p-1:2*p+2] = [2*p, 2*p+1, 3]
    b[2*p] = 2
    return a, b


def twice_phase(x, p):
    if x <= 2*p:
        return x if x % 2 == 0 else -x-1
    offset = x - 2*p
    return offset+2 if offset % 2 else 2*p-offset+1


def sheet_labels(maps, p):
    period = 2 * (p+2)
    result = []
    for letter, row in enumerate(maps):
        labels = []
        for x, y in enumerate(row):
            error = -int(letter == 0 and x in (2*p, 2*p+1))
            carry = -twice_phase(x, p) - 2*letter + error - twice_phase(y, p)
            assert carry % period == 0
            labels.append((carry // period) % 2)
        result.append(labels)
    return result


def signed_pair_distances(maps, signs):
    n = len(maps[0])
    def index(x, y, bit):
        if x > y:
            x, y = y, x
        return y*(y+1) + 2*x + bit

    size = n*(n+1)
    reverse = [[] for _ in range(size)]
    for y in range(n):
        for x in range(y+1):
            source = index(x, y, 0)
            for row, label in zip(maps, signs):
                target = index(row[x], row[y], label[x] ^ label[y])
                reverse[target].append(source)
                reverse[target ^ 1].append(source ^ 1)
    unreachable = size + 1
    distance = [unreachable] * size
    goals = deque(index(x, x, 1) for x in range(n))
    for q in goals:
        distance[q] = 0
    while goals:
        target = goals.popleft()
        for source in reverse[target]:
            if distance[source] == unreachable:
                distance[source] = distance[target]+1
                goals.append(source)
    return sorted(((distance[index(x, y, b)], x, y, b) for y in range(n)
                   for x in range(y) for b in (0, 1)), reverse=True)


def lower_bound(states, edges):
    # Kruskal scan with potentials in Z/2. An infinite distance has a finite
    # sentinel above every finite distance. An all-infinite conflict cannot
    # occur for a synchronizing table, because its reset word assigns colors.
    parent = {}
    def root(x):
        path = []
        bit = 0
        while x in parent:
            path.append((x, bit))
            x, step = parent[x]
            bit ^= step
        for y, old in path:
            parent[y] = x, bit ^ old
        return x, bit

    for distance, x, y, required in edges:
        if x not in states or y not in states:
            continue
        rx, bx = root(x)
        ry, by = root(y)
        if rx != ry:
            parent[rx] = ry, bx ^ by ^ required
        elif bx ^ by != required:
            return distance
    return 0


def known_upper_word(p):
    c, u = 'ba', 'ab'
    middle = ''.join('a' + c*j for j in range(2*p-2, p-1, -1))
    return c*p + u*(p-1) + 'aaaa' + c*(p-2) + middle + u*p


def certify(p):
    maps = dzyga_automaton(p)
    upper_word = known_upper_word(p)
    full = frozenset(range(3*p))
    state = full
    for letter in upper_word:
        row = maps[0 if letter == 'a' else 1]
        state = frozenset(row[x] for x in state)
    upper = len(upper_word)
    assert len(state) == 1 and upper == 3*p*p+4*p-1

    edges = signed_pair_distances(maps, sheet_labels(maps, p))
    initial = lower_bound(full, edges)
    seen = {full}
    layer = [full]
    depth = 0
    while layer:
        following = []
        for states in layer:
            if len(states) == 1 and depth < upper:
                raise AssertionError(('shorter reset', p, depth))
            if depth + lower_bound(states, edges) >= upper:
                continue
            for row in maps:
                image = frozenset(row[x] for x in states)
                if image not in seen:
                    seen.add(image)
                    following.append(image)
        layer = following
        depth += 1
    assert upper >= 2*p*p-2*p+1
    return initial, upper, len(seen), depth-1


def verify_small_tables():
    from itertools import combinations, product

    n = 3
    tables = list(product(range(n), repeat=n))
    masks = [frozenset(x for x in range(n) if mask >> x & 1)
             for mask in range(1, 1 << n)]
    checked = 0
    for a, b in combinations(tables, 2):
        actions = a, b
        signs = [[(x+y+j) % 2 for x, y in enumerate(row)]
                 for j, row in enumerate(actions)]
        edges = signed_pair_distances(actions, signs)
        inverse = {s: [] for s in masks}
        for s in masks:
            for row in actions:
                image = frozenset(row[x] for x in s)
                inverse[image].append(s)
        todo = deque(s for s in masks if len(s) == 1)
        distances = dict.fromkeys(todo, 0)
        while todo:
            t = todo.popleft()
            for s in inverse[t]:
                if s not in distances:
                    distances[s] = distances[t]+1
                    todo.append(s)
        for s, distance in distances.items():
            assert lower_bound(s, edges) <= distance
            checked += 1
    print(f'independent three-state subset checks={checked}')


if __name__ == '__main__':
    if sys.argv[1:] == ['--self-check']:
        verify_small_tables()
        sys.exit(0)
    bounds = list(map(int, sys.argv[1:])) or [3, 32]
    if len(bounds) != 2 or not 3 <= bounds[0] <= bounds[1]:
        raise SystemExit('Use two integers 3 <= first <= last.')
    for p in range(bounds[0], bounds[1]+1):
        h, value, states, depth = certify(p)
        print(f'p={p} n={3*p} static={h} exact={value} subsets={states} depth={depth}', flush=True)
