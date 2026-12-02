"""Check raw pair distances, all subset frontiers and actual GF(2) menu segments."""
from collections import deque
from itertools import combinations, product
from random import Random
from pathlib import Path
import sys

if len(sys.argv) > 1:
    sys.path.insert(0, str(Path(sys.argv[1])))
from serial_prefix_menu_check import degree_two_menu, image, size


def swap(n, i):
    p = list(range(n))
    p[i], p[i+1] = p[i+1], p[i]
    return p


def gate(n, source, target):
    row = list(range(n))
    row[source] = target
    return row


def combine(left, right):
    return tuple(left) + tuple(len(left) + x for x in right)


def pair_distances(rows):
    n = len(rows[0])
    states = [1 << x for x in range(n)]
    states += [(1 << x) | (1 << y) for x, y in combinations(range(n), 2)]
    pred = {s: [] for s in states}
    for s in states:
        for a in rows:
            pred[image(s, a)].append(s)
    d = {1 << x: 0 for x in range(n)}
    todo = deque(d)
    while todo:
        t = todo.popleft()
        for s in pred[t]:
            if s not in d:
                d[s] = 1 + d[t]
                todo.append(s)
    return d


def equivalent(a, perms, xa, yb, xb, ya):
    # Determine the unique possible equivariant map constrained by F(ya)=xb.
    f = {ya: xb}
    todo = deque([ya])
    while todo:
        i = todo.popleft()
        for t in perms:
            j, value = t[i], t[f[i]]
            if j not in f:
                f[j] = value
                todo.append(j)
            elif f[j] != value:
                return False
    assert len(f) == a
    return f[xa] == yb


def check_instance(a, b, perms, ports, test_menu=False):
    n = a + b
    xa, yb, xb, ya = ports
    rows = perms + [gate(n, xa, yb), gate(n, xb, ya)]
    d = pair_distances(rows)
    sync = len(d) == n * (n + 1) // 2
    assert sync != equivalent(a, perms, xa, yb, xb, ya)
    if not sync:
        return 0
    for x, y in combinations(range(n), 2):
        limit = 2*n - 3 + (min(a,b) if x < a <= y else 0)
        assert d[(1 << x) | (1 << y)] <= limit
    if test_menu:
        menu = degree_two_menu(rows)
        for s in range(1, 1 << n):
            k = size(s)
            if k == 1:
                continue
            c = min(v for pair, v in d.items() if size(pair) == 2 and pair & s == pair)
            wins = [(w, f) for w, f in menu if len(w) == c and size(image(s,f)) < k]
            assert wins
            for w, _ in wins:
                t = s
                for i, letter in enumerate(w, 1):
                    t = image(t, rows[letter])
                    assert size(t) == k - (i == len(w))
    return 1


def mixed_cases():
    total = synchronizing = 0
    for side_a, side_b in product(([0, 1], [1, 0]), repeat=2):
        perms = [combine([1, 0], side_b), combine(side_a, [1, 0])]
        for xa, yb, xb, ya in product(range(2), repeat=4):
            total += 1
            synchronizing += check_instance(2, 2, perms, (xa,2+yb,2+xb,ya), test_menu=True)
    rng = Random(1729)
    for a, b in [(2,3),(3,3),(4,5),(8,9),(11,7)]:
        for _ in range(24):
            perms = [combine(swap(a,i), rng.sample(range(b),b)) for i in range(a-1)]
            perms += [combine(rng.sample(range(a),a), swap(b,j)) for j in range(b-1)]
            ports = rng.randrange(a), a+rng.randrange(b), a+rng.randrange(b), rng.randrange(a)
            total += 1
            synchronizing += check_instance(a,b,perms,ports)
    print(f"Raw coupled tables: {total}, synchronizing: {synchronizing}")


def diagonal(n, menu=False):
    rows = [combine(swap(n,i),swap(n,i)) for i in range(n-1)]
    f, g = n-1, n
    rows += [gate(2*n,0,n), gate(2*n,n+1,0)]
    full = (1 << (2*n)) - 1
    todo = deque([full])
    distances = {full: 0}
    rank_frontier = {}
    # Subset images by removing the least bit, to keep the BFS independent of the formula.
    transitions = []
    for row in rows:
        targets = [0] * (full+1)
        for s in range(1,full+1):
            bit = s & -s
            targets[s] = targets[s ^ bit] | (1 << row[bit.bit_length()-1])
        transitions.append(targets)
    while todo:
        s = todo.popleft()
        rank_frontier.setdefault(2*n-size(s), distances[s])
        for targets in transitions:
            t = targets[s]
            if t not in distances:
                distances[t] = 1 + distances[s]
                todo.append(t)
    for e in range(2*n):
        j = e//2
        answer = e + j*(j+1)//2 - (e > 0 and e % 2 == 0)
        assert rank_frontier[e] == answer
    actual = [[f]]
    for i in range(1,n):
        actual.extend([list(range(i-1,-1,-1)) + [g], [f]])
    if menu:
        for order in [tuple(range(n+1)),tuple(reversed(range(n+1)))]:
            represented = {tuple(order[i] for i in w) for w, _ in degree_two_menu([rows[i] for i in order])}
            assert all(tuple(w) in represented for w in actual)
    s, spent = full, 0
    for w in actual:
        old = size(s)
        for i, letter in enumerate(w,1):
            s = transitions[letter][s]
            assert size(s) == old - (i == len(w))
        spent += len(w)
        e = 2*n-size(s)
        assert spent == rank_frontier[e] + (e % 2 == 0)
    assert size(s) == 1 and spent == rank_frontier[2*n-1]
    # Keep all candidate words with the earliest possible cut at each required rank.
    if n >= 3:
        states, cost = {full}, 0
        for e in range(1,6):
            while cost < rank_frontier[e]:
                cost += 1
                states = {t[s] for s in states for t in transitions
                          if 2*n - size(t[s]) == e - (cost < rank_frontier[e])}
            assert bool(states) == (e < 5)
    print(f"two {n}-paths: reachable images {len(distances)}, optimum {spent}, checked menu={menu}")


def twist(row, perm):
    return [perm[y] for y in row]


def check_twists(a, b, columns, args, pf, pg):
    xa, yb, xb, ya = args
    n = a+b
    rows = columns + [twist(gate(n,xa,yb),pf), twist(gate(n,xb,ya),pg)]
    dist = pair_distances(rows)
    sync = len(dist) == n*(n+1)//2
    assert sync != equivalent(a,columns+[pf,pg],xa,yb,xb,ya)
    if sync:
        assert max(dist.values()) <= 4*n - 7
    return int(sync)


def twisted_cases():
    total = hits = 0
    parts = ([0,1],[1,0])
    offsets = [combine(x,y) for x,y in product(parts, repeat=2)]
    clean = [combine([1,0],[1,0])]
    for xa, yb, xb, ya in product(range(2), repeat=4):
        for pf, pg in product(offsets,repeat=2):
            total += 1
            hits += check_twists(2,2,clean,(xa,2+yb,2+xb,ya),pf,pg)
    rng = Random(2718)
    for a,b in [(3,3),(3,4),(5,5),(7,5)]:
        for _ in range(36):
            if a == b:
                columns = [combine(swap(a,i),swap(b,i)) for i in range(a-1)]
            else:
                columns = [combine(swap(a,i),rng.sample(range(b),b)) for i in range(a-1)]
                columns += [combine(rng.sample(range(a),a),swap(b,i)) for i in range(b-1)]
            ports = rng.randrange(a),a+rng.randrange(b),a+rng.randrange(b),rng.randrange(a)
            pf,pg = (combine(rng.sample(range(a),a),rng.sample(range(b),b)) for _ in range(2))
            hits += check_twists(a,b,columns,ports,pf,pg)
            total += 1
    # Diagonal permutations with arbitrary non-unitary added rows.
    for n in range(2,10):
        clean = [combine(swap(n,j),swap(n,j)) for j in range(n-1)]
        for _ in range(12):
            rows = clean + [[rng.randrange(2*n) for _ in range(2*n)] for _ in range(2)]
            d = pair_distances(rows)
            if len(d) == n*(2*n+1):
                assert max(d.values()) <= 4*(4*n-5)
    print(f"Raw twisted tables: {total}, synchronizing: {hits}; extra diagonal tests: 96")


if __name__ == "__main__":
    mixed_cases()
    twisted_cases()
    for n in range(2,9):
        diagonal(n, menu=n <= 4)

