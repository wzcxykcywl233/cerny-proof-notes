"""Independent finite Hankel tables, exact weighted routes, and lift checks."""
from collections import deque
from fractions import Fraction
from heapq import heappop, heappush
from itertools import count
from random import Random


def cycle_table(n):
    return (tuple((i + 1) % n for i in range(n)),
            tuple(0 if i == n - 1 else i for i in range(n)))


def canonical(labels):
    ids = {}
    return tuple(ids.setdefault(v, len(ids)) for v in labels)


def orbit(start, letters, update):
    seen = {start}
    queue = deque([start])
    while queue:
        current = queue.popleft()
        for letter in letters:
            image = update(current, letter)
            if image not in seen:
                seen.add(image)
                queue.append(image)
    return list(seen)


def image(mask, f):
    value = 0
    for i, dest in enumerate(f):
        if mask & (1 << i):
            value |= 1 << dest
    return value


def finite_hankel_rank(letters):
    n = len(letters[0])
    rows = orbit((1 << n) - 1, letters, image)
    columns = orbit(tuple(range(n)), letters,
                    lambda part, f: canonical(tuple(part[i] for i in f)))
    # A minor of this rank mod 1009 also has nonzero determinant over Q.
    prime = 1009
    pivots = {}
    for mask in rows:
        support = [i for i in range(n) if mask >> i & 1]
        v = [int(len({part[i] for i in support}) == 1) for part in columns]
        for i in range(len(v)):
            if not v[i]:
                continue
            if i not in pivots:
                inv = pow(v[i], -1, prime)
                pivots[i] = [(x * inv) % prime for x in v]
                break
            multiple = v[i]
            v = [(x - multiple * y) % prime for x, y in zip(v, pivots[i])]
    return len(pivots), len(rows), len(columns)


def shortest_subset(letters, prices):
    n = len(letters[0])
    full = (1 << n) - 1
    queue = [(0, full)]
    dist = {full: 0}
    while queue:
        price, mask = heappop(queue)
        if dist[mask] != price:
            continue
        if mask & (mask - 1) == 0:
            return price
        for letter, step in zip(letters, prices):
            dest = image(mask, letter)
            total = price + step
            if total < dist.get(dest, float("inf")):
                dist[dest] = total
                heappush(queue, (total, dest))
    return None


def independent(v, pivots):
    v = [Fraction(x) for x in v]
    for i in range(len(v)):
        if not v[i]:
            continue
        if i not in pivots:
            divisor = v[i]
            pivots[i] = [x / divisor for x in v]
            return True
        factor = v[i]
        v = [x - factor * y for x, y in zip(v, pivots[i])]
    return False


def priced_basis(n, prices):
    letters = cycle_table(n)
    edges = [(i, j) for i in range(n) for j in range(n) if i != j]
    index = {edge: i for i, edge in enumerate(edges)}
    pair_maps = [[index.get((f[i], f[j])) for i, j in edges] for f in letters]
    initial = tuple(int(j == (i + 1) % n) for i, j in edges) + (1,)
    ids = count()
    queue = [(0, next(ids), initial, ())]
    pivots = {}
    while queue:
        price, _, row, word = heappop(queue)
        if not independent(row, pivots):
            continue
        winding = sum(value * ((j - i) % n) for value, (i, j) in zip(row, edges))
        if winding == 0:
            actual = (1 << n) - 1
            for a in word:
                actual = image(actual, letters[a])
            assert actual & (actual - 1) == 0
            return price
        assert winding == n
        for a, transition in enumerate(pair_maps):
            dest = [0] * len(row)
            dest[-1] = row[-1]
            for i, j in enumerate(transition):
                if j is not None:
                    dest[j] += row[i]
            heappush(queue, (price + prices[a], next(ids), tuple(dest), word + (a,)))


def sparse_add(v, pivots):
    row = dict(v)
    while row:
        index = min(row)
        factor = row[index]
        if index not in pivots:
            pivots[index] = {i: Fraction(x, factor) for i, x in row.items()}
            return True
        for i, x in pivots[index].items():
            updated = row.get(i, 0) - factor * x
            if updated:
                row[i] = updated
            else:
                row.pop(i, None)
    return False


def certificate_exists(letters):
    n = len(letters[0])
    edges = [(i,j) for i in range(n) for j in range(n) if i != j]
    indices = {e: i for i,e in enumerate(edges)}
    width = len(edges)
    queues = deque((q, tuple(range(n))) for q in edges)
    local = {q: {} for q in edges}
    joint = {}
    vectors = {}
    seen = set()
    while queues:
        q, f = queues.popleft()
        if (q, f) in seen:
            continue
        seen.add((q, f))
        if f not in vectors:
            v = {width**2: 1}
            for i, (a,b) in enumerate(edges):
                if f[a] != f[b]:
                    v[i * width + indices[f[a], f[b]]] = 1
            vectors[f] = v
        if not sparse_add(vectors[f], local[q]):
            continue
        sparse_add(vectors[f], joint)
        for letter in letters:
            dest = (letter[q[0]], letter[q[1]])
            if dest[0] != dest[1]:
                queues.append((dest, tuple(letter[i] for i in f)))
    return sparse_add({width**2: 1}, joint)


def lift_checks(b, t):
    alpha = tuple((i + 1) % t for i in range(t))
    beta = (1, 0) + tuple(range(2, t))
    gamma = (0, 0) + tuple(range(2, t))
    lift = [tuple(((x + stride) % b) * t + clones[y] for x in range(b) for y in range(t))
            for stride, clones in ((6, alpha), (10, beta), (15, gamma))]
    lift.append(tuple((0 if x == b - 1 else x) * t for x in range(b) for y in range(t)))
    base = [tuple((x + stride) % b for x in range(b)) for stride in (6, 10, 15)]
    base.append(tuple(0 if x == b-1 else x for x in range(b)))
    rng = Random(385)
    for _ in range(300):
        row = list(range(b*t))
        core = tuple(range(b))
        for _ in range(rng.randrange(100)):
            a = rng.randrange(4)
            row = [lift[a][v] for v in row]
            core = tuple(base[a][v] for v in core)
        winding = sum((core[(i+1) % b] - core[i]) % b for i in range(b))
        assert (len(set(row)) == 1) == (len(set(core)) == 1) == (winding == 0)
        if winding:
            assert winding == b
    clone_orbit = orbit(1, (alpha, beta, gamma),
                        lambda s, f: sum(1 << i for i, j in enumerate(f) if s >> j & 1))
    assert len(clone_orbit) == 2**t


if __name__ == '__main__':
    for n in range(2, 9):
        letters = cycle_table(n)
        rank, rows, cols = finite_hankel_rank(letters)
        assert rank == (n - 1)**2 + 1
        for prices in ((1, 1), (2, 3), (5, 1)):
            assert priced_basis(n, prices) == shortest_subset(letters, prices)
        print('cycle', n, 'rank', rank, 'rows', rows, 'kernels', cols)
    for n in (3, 4, 5, 6):
        rot, gate = cycle_table(n)
        swap = (1, 0) + tuple(range(2, n))
        rank, rows, cols = finite_hankel_rank((rot, gate, swap))
        assert rank == 2**n - n
        print('full', n, 'rank', rank, 'rows', rows, 'kernels', cols)
    for n in (3,4):
        rot, gate = cycle_table(n)
        swap = (1, 0) + tuple(range(2,n))
        assert certificate_exists((rot, gate))
        assert not certificate_exists((rot, gate, swap))
        print('checked general rational linear system', n)
    lift_checks(30, 7)
    print('checked 300 lifted words; all 128 traces on seven clones')
