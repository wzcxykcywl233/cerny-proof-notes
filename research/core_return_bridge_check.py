"""Real-word column-space construction, checked against the raw tuple automaton."""
from collections import deque
from itertools import combinations, product
from math import gcd
from random import Random


def add_column(pivots, values, prime):
    """Exact integer elimination, keeping the original column for word extensions."""
    v = [x % prime for x in values] if prime else list(values)
    for i in range(len(v)):
        if not v[i]:
            continue
        if i not in pivots:
            pivots[i] = tuple(v)
            return True
        p = pivots[i]
        a, b = p[i], v[i]
        v = [a*x - b*y for x,y in zip(v, p)]
        if prime:
            v = [x % prime for x in v]
            continue
        g = 0
        for x in v:
            g = gcd(g, x)
        if g > 1:
            v = [x//g for x in v]
    return False


def transversals(classes, all_choices):
    T = tuple(L[0] for L in classes)
    if not all_choices:
        return [T]
    return [T] + [T[:i] + (x,) + T[i+1:] for i,L in enumerate(classes) for x in L[1:]]


def run(S, w, rows):
    for a in w:
        S = tuple(rows[a][x] for x in S)
    return S


def bridge(rows, classes, e, cuts, prime):
    r, n = len(rows[0]), len(classes)
    color = {x:i for i,L in enumerate(classes) for x in L}
    observed = tuple(color[x] for x in e)
    pivots, queue = {}, deque()
    def discover(word, source_col):
        # (v,-1) mod span((1,...,1),-n): subtract v_last times
        # the invariant generator, then omit the resulting zero coordinate.
        last = source_col[-1]
        coset = [x-last for x in source_col[:-1]] + [n*last-1]
        if add_column(pivots, coset, prime):
            queue.append((word, source_col))
    for j in range(n):
        discover((), tuple(int(val == j) for val in observed))
    while queue:
        w, column = queue.popleft()
        for T in cuts:
            value = sum(column[x] for x in T) - 1
            if (value % prime if prime else value):
                endpoints = tuple(e[x] for x in run(T, w, rows))
                pair = next((p,q) for p,q in combinations(range(n),2)
                            if color[endpoints[p]] == color[endpoints[q]])
                assert color[T[pair[0]]] != color[T[pair[1]]]
                return w, T, pair
        for a, row in enumerate(rows):
            discover((a,) + w, tuple(column[y] for y in row))
    return None


def tuple_bfs(rows, e, cuts, classes):
    color = {x:i for i,L in enumerate(classes) for x in L}
    distance = dict.fromkeys(cuts, 0)
    queue = deque(distance)
    while queue:
        T = queue.popleft()
        if len({color[e[x]] for x in T}) < len(T):
            return distance[T]
        for row in rows:
            S = tuple(row[x] for x in T)
            if S not in distance:
                distance[S] = 1 + distance[T]
                queue.append(S)


def verify(rows, classes, e):
    r, n = len(rows[0]), len(classes)
    d = r - sum(map(len, classes))
    lengths = []
    for vary in (False, True):
        cuts = product(*classes) if vary else transversals(classes, False)
        opt = tuple_bfs(rows, e, cuts, classes)
        for prime in (0, 2, 3, 5):
            result = bridge(rows, classes, e, transversals(classes, vary), prime)
            if result is None:
                assert opt is None
            else:
                assert len(result[0]) == opt and opt <= (d+1 if vary else r-n+1)
        lengths.append(opt)
    return lengths


def verify_choices(rows, classes, e, cuts):
    """Check the row-rank estimate for an arbitrary family of admissible cuts."""
    r, n = len(rows[0]), len(classes)
    opt = tuple_bfs(rows, e, cuts, classes)
    for prime in (0, 2, 3, 5):
        pivots = {}
        for T in cuts:
            add_column(pivots, [int(x in T) for x in range(r)] + [1], prime)
        result = bridge(rows, classes, e, cuts, prime)
        if result is None:
            assert opt is None
        else:
            assert len(result[0]) == opt
            assert opt <= r - n - len(pivots) + 2
    return opt


def delay(k, n, d):
    """All raw rows singular. Compression first changes an observed label at d+1."""
    c, r = k*n, k*n+d
    classes = [tuple(i*n+j for i in range(k)) for j in range(n)]
    rows = []
    for j in range(n-1):
        row = list(range(c)) + [1 if j == 0 else 0]*d
        for i in range(k):
            x = i*n+j
            row[x], row[x+1] = row[x+1], row[x]
        rows.append(tuple(row))
    for i in range(k):
        row = list(range(c)) + [0]*d
        row[i*n] = ((i+1)%k)*n
        rows.append(tuple(row))
    exit_row = list(range(r))
    exit_row[0] = c
    shift = list(range(c)) + list(range(c+1, r)) + [1]
    e = tuple(list(range(c)) + [0]*d)
    rows += [tuple(exit_row), tuple(shift), e]
    assert all(len(set(row)) < r for row in rows)
    # Strong connectivity and synchronization are tested independently on the raw table.
    for start in range(r):
        visited, todo = {start}, deque([start])
        while todo:
            x = todo.popleft()
            for row in rows:
                y = row[x]
                if y not in visited:
                    visited.add(y)
                    todo.append(y)
        assert len(visited) == r
    reverse = {p: [] for p in combinations(range(r), 2)}
    reverse[()] = []
    for p,q in combinations(range(r), 2):
        for row in rows:
            key = () if row[p]==row[q] else tuple(sorted((row[p],row[q])))
            reverse[key].append((p,q))
    done, todo = {()}, deque([()])
    while todo:
        p = todo.popleft()
        for q in reverse[p]:
            if q not in done:
                done.add(q)
                todo.append(q)
    assert len(done) == len(reverse)
    assert verify(rows, classes, e) == [d+1, d+1]
    # The particular transverse includes distinguished state 0. The macro really merges it with 1.
    T = tuple(L[0] for L in classes)
    word = (len(rows)-3,) + (len(rows)-2,)*d
    endpoints = tuple(e[x] for x in run(T, word, rows))
    assert endpoints[0] == endpoints[1] == 1
    return len(rows)


def simultaneous_extremes(k, n, d):
    """Fixed T has delay r-n+1, free T has delay d+1 on the same raw table."""
    c, r = k*n, k*n+d
    classes = [tuple(range(j, c, n)) for j in range(n)]
    # The shift sends the colour n-1 of a transient to colour 0.
    h = tuple((x+1)%c for x in range(c)) + (0,)*d
    rows = [h]
    for j in range(n-1):
        row = list(range(c)) + [n-2 if j == n-2 else n-1]*d
        for i in range(k):
            x = i*n+j
            row[x], row[x+1] = row[x+1], row[x]
        rows.append(tuple(row))
    for L in classes:
        for x, y in combinations(L, 2):
            row = list(range(c)) + [n-1]*d
            row[y] = x
            rows.append(tuple(row))
    f = tuple(list(range(c-1)) + [c] + list(range(c,r)))
    z = tuple(list(range(c)) + list(range(c+1,r)) + [0])
    e = tuple(list(range(c)) + [n-1]*d)
    rows += [f,z,e]
    assert all(len(set(row)) < r for row in rows)
    assert verify(rows, classes, e) == [r-n+1, d+1]
    for M in range(n, c+1):
        prefix_classes = [tuple(x for x in L if x < M) for L in classes]
        cuts = list(product(*prefix_classes))
        assert verify_choices(rows, classes, e, cuts) == r-M+1
    word = (0,)*(c-n) + (len(rows)-3,) + (len(rows)-2,)*d
    T = tuple(range(n))
    image = tuple(e[x] for x in run(T, word, rows))
    assert image == tuple(range(c-n,c-1)) + (0,)
    for M in range(n, c+1):
        cuts = list(product(*(tuple(x for x in L if x < M) for L in classes)))
        assert tuple_bfs(rows, e, cuts, classes) == r-M+1
        verify_choices(rows, classes, e, cuts)
    return r-n+1, d+1


def different_cuts(k):
    # d=0: unrestricted transverse needs one letter; a transverse fixed at
    # block zero needs k. Only the last block has a label-changing collision.
    r = 2*k
    classes = [tuple(2*i+t for i in range(k)) for t in range(2)]
    rows = [tuple(x ^ 1 for x in range(r)),
            tuple(((x//2+1) % k)*2+x%2 for x in range(r))]
    for i in range(k):
        row = list(range(r))
        row[2*i] = 2*((i+1) % k)
        rows.append(tuple(row))
    row = list(range(r))
    row[-2] = r-1
    rows.append(tuple(row))
    e = tuple(range(r))
    assert verify(rows, classes, e) == [k, 1]


def verify_local_colours(rows):
    """Compare every actual subset with its graph of reachable short pair images."""
    r = len(rows[0])
    points = tuple(range(r))

    def can_colour(edges, k):
        adjacent = {x: set() for x in points}
        for x, y in edges:
            adjacent[x].add(y)
            adjacent[y].add(x)
        order = sorted(points, key=lambda x: -len(adjacent[x]))
        chosen = {}

        def visit(i, used):
            if i == r:
                return True
            x = order[i]
            blocked = {chosen[y] for y in adjacent[x] if y in chosen}
            for c in range(min(used+1, k)):
                if c not in blocked:
                    chosen[x] = c
                    if visit(i+1, max(used, c+1)):
                        return True
                    del chosen[x]
            return False
        return visit(0, 0)

    collisions = obstructions = 0
    for k in range(2, r+1):
        for subset in combinations(points, k):
            seen = set(combinations(subset, 2))
            frontier = seen.copy()
            for _ in range(r-k+1):
                following = {tuple(sorted((row[x], row[y])))
                             for x, y in frontier for row in rows}
                frontier = following - seen
                seen |= frontier
            if any(x == y for x,y in seen):
                collisions += 1
            else:
                assert not can_colour(seen, k)
                obstructions += 1
    return collisions, obstructions


if __name__ == '__main__':
    rng = Random(1206)
    count = 0
    for r in range(5,10):
        for j in range(30):
            n = rng.randrange(2,4)
            c = rng.randrange(n,r)
            classes = [tuple(range(t,c,n)) for t in range(n)]
            e = tuple(rng.randrange(c) for x in range(r))
            rows = [tuple(rng.randrange(r) for x in range(r)) for a in range(2)] + [e]
            verify(rows, classes, e)
            full_cuts = list(product(*classes))
            cuts = rng.sample(full_cuts, rng.randrange(1, len(full_cuts) + 1))
            verify_choices(rows, classes, e, cuts)
            count += 1
    print("Raw tuple BFS vs word bases over Q, F2, F3, F5, including arbitrary cut families:", count)
    for k in (2, 3, 8):
        different_cuts(k)
    print("Fixed-cut/varying-cut separation:", [(k,1) for k in (2,3,8)])
    for k,n,d in ((2,2,1),(4,2,5),(3,3,4),(4,3,1)):
        print("Both bounds on the same strong singular table:", (k,n,d),
              simultaneous_extremes(k,n,d))
    for k,n,d in ((1,3,7),(2,2,1),(2,3,3),(2,3,9),(3,3,12)):
        print("delay class, k/n/d, shortest prefix, prefix then reentry cost:",
              (k,n,d), d+1,d+2, "raw rows:", delay(k,n,d))
    for r in (5, 6, 7, 8):
        rows = [tuple((i+1)%r for i in range(r)), tuple([0] + list(range(1,r-1)) + [0])]
        print("local colour graphs, Cerny", r, "collision / chromatic obstruction", verify_local_colours(rows))
