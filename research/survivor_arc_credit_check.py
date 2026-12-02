"""Verify the survivor arc potential, reachable sparse sets, and genuine first-drop distances."""
from collections import deque
from itertools import combinations, permutations
from random import Random

PORTS = (0, 4, 8)
GATES = [(i, j, e) for i, j in permutations(PORTS, 2) for e in (2, 3)]


def rows(n):
    return [tuple((x + 1 + (x == i) + e * (x == j)) % n for x in range(n))
            for i, j, e in GATES]


def points(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length() - 1
        mask -= bit


def size(mask):
    return bin(mask).count("1")


def image(row, mask):
    out = 0
    for x in points(mask):
        out |= 1 << row[x]
    return out


def rotate(n, mask, distance):
    distance %= n
    return ((mask << distance) | (mask >> (n - distance))) & ((1 << n) - 1)


def cover(n, s):
    p = list(points(s))
    if len(p) == 1:
        return 0, p[0]
    gaps = [((y - x) % n, x) for x, y in zip(p, p[1:] + p[:1])]
    g, right = max(gaps)
    return n - g, right



def phase_credit(n, s):
    p = list(points(s))
    if len(p) == 1:
        return 0, p[0], p[0]
    choices = []
    for right, left in zip(p, p[1:] + p[:1]):
        w = n - ((left - right) % n)
        wait = min((e - left) % n for e in PORTS)
        choices.append(((n - 8) * w + wait, left, right))
    return min(choices)


def phase_route_step(n, maps, s):
    credit, left, right = phase_credit(n, s)
    candidates = [a for a,(i,j,e) in enumerate(GATES)
                  if i!=right and (right-j)%n>=e and (left not in PORTS or i==left)]
    for a in candidates:
        new = image(maps[a],s)
        assert phase_credit(n, new)[0] < credit
    return image(maps[candidates[0]], s)


def first_drop(n, maps, s):
    width, right = cover(n, s)
    k = size(s)
    assert k > 1
    t = 0
    while size(s) == k:
        span = max((right - x) % n for x in points(s))
        left = (right - span) % n
        chosen = [a for a, (i, j, e) in enumerate(GATES)
                  if i != right and (right - j) % n >= e]
        if left in PORTS:
            chosen = [a for a in chosen if GATES[a][0] == left]
        a = chosen[t % len(chosen)]
        s = image(maps[a], s)
        right = (right + 1) % n
        assert (s >> right) & 1
        assert max((right - x) % n for x in points(s)) <= span
        t += 1
        assert t <= n * width + n
    assert t <= n * (1 + width - cover(n, s)[0])
    return s, t


def sparse_target(n, maps, target):
    s = (1 << n) - 1
    marked = target
    total = 0
    while s != marked or total % n:
        mark = list(points(marked))
        free = [p for p in PORTS if all((x-p) % n >= 3 for x in mark)]
        assert len(free) >= 2
        live = [p for p in PORTS if (s & ~marked) >> p & 1]
        i = live[0] if live else free[0]
        j = next(p for p in free if p != i)
        e = 2 + (total % 2)
        s = image(maps[GATES.index((i, j, e))], s)
        marked = rotate(n, marked, 1)
        assert marked & s == marked
        total += 1
        assert total <= n ** 3 + n
    assert s == target
    return total


def pair_bfs(n, maps):
    where = {(x,y):i for i,(x,y) in enumerate(combinations(range(n), 2))}
    diag = len(where)
    reverse = [[] for _ in range(diag + 1)]
    for (x,y), i in where.items():
        dest = set()
        for f in maps:
            a, b = sorted((f[x], f[y]))
            dest.add(diag if a == b else where[a,b])
        for j in dest:
            reverse[j].append(i)
    dist = [None] * (diag + 1)
    dist[diag] = 0
    queue = deque([diag])
    while queue:
        z = queue.popleft()
        for i in reverse[z]:
            if dist[i] is None:
                dist[i] = 1 + dist[z]
                queue.append(i)
    assert all(d is not None for d in dist)
    return {p:dist[i] for p,i in where.items()}



def moving_gate(n, s, chosen):
    i, j, e = chosen
    t = s & ~((1 << i) | (1 << j))
    if s & (1 << i):
        t |= 1 << ((i + 1) % n)
    if s & (1 << j):
        t |= 1 << ((j + e) % n)
    return t


def credit_geometric(n):
    L = 40
    b = (n // (2 * L)).bit_length() - 1
    P = [(2 ** j - 1) * L for j in range(b+1)]
    marked = sum(1 << x for x in P)
    s = (1 << n) - 1
    bounds = P + [n]
    intervals = [((1 << q) - (1 << (p + 1)), q) for p,q in zip(bounds,bounds[1:])]
    forbidden = { (p-j)%n for p in P for j in range(3) }
    phase = 0
    old = None
    while s != marked:
        actives = []
        work = 0
        for mask,q in intervals:
            part = mask & s
            if part:
                l = (part & -part).bit_length()-1
                work += q-l
                wait = min((a-phase-l)%n for a in PORTS)
                actives.append((wait, l))
        wait, left = min(actives)
        energy = (n-8)*work+wait
        assert old is None or old > energy
        old = energy
        ports = [(x-phase)%n for x in PORTS]
        free = [p for p in ports if p not in forbidden]
        i = left if left in ports else free[0]
        j = next(x for x in free if x!=i)
        s = moving_gate(n,s,(i,j,2))
        assert marked & s == marked
        phase += 1
        assert phase <= n*n
    prefix = phase
    delays = []
    for l, r in zip(P,P[1:]):
        begin = phase
        protected = [p for p in P if p >= r]
        forbidden = {(p-u)%n for p in protected for u in range(3)}
        expected = s ^ (1 << l)
        x = l
        while x != r:
            ports = [(a-phase)%n for a in PORTS]
            free = [p for p in ports if p not in forbidden]
            i = x if x in ports else free[0]
            j = next(p for p in free if p != i)
            s = moving_gate(n,s,(i,j,3))
            x += int(i==x)
            assert s == expected | (1 << x)
            phase += 1
        assert n*(r-l) <= 72*(phase-begin) <= 72*(n-8)*(r-l)
        delays.append(phase-begin)
    assert size(s)==1
    print("One actual route, prefix and consecutive geometric first-drop times", n, prefix, delays)


def main():
    for n in (160,320,640):
        credit_geometric(n)
    counts = []
    for n in (12, 13, 14):
        maps = rows(n)
        assert all(len(set(m)) == n - 2 for m in maps)
        full = (1 << n) - 1
        seen = {full}
        queue = deque([full])
        while queue:
            s = queue.popleft()
            if size(s) > 1:
                first_drop(n, maps, s)
                phase_route_step(n, maps, s)
            for f in maps:
                t = image(f, s)
                if t not in seen:
                    seen.add(t)
                    queue.append(t)
        counts.append(len(seen))
    print("Complete sets of reachable images, each nontrivial first-drop verified:", counts)
    rng = Random(29)
    for n in (48, 72, 96, 120, 160, 192):
        maps = rows(n)
        d = pair_bfs(n, maps)
        for k in range(2, 1+n//12):
            ps = [j*n//k for j in range(k)]
            mask = sum(1 << i for i in ps)
            sparse_target(n, maps, mask)
            delay = min(d[p] for p in combinations(ps,2))
            assert 36 * delay >= n * (n//k-18)
            if 40*k <= n:
                assert 72*k*delay >= n*n
        assert all(any({x for x in range(n) if f[x] == f[0]} == {0, t} for f in maps)
                   for t in (1,2,3))
        for _ in range(25):
            k = rng.randrange(2, min(n, 24))
            mask = sum(1 << x for x in rng.sample(range(n), k))
            while size(mask) > 1:
                mask, _ = first_drop(n, maps, mask)
        print("Sparse reachable configurations and exact antipodal distance", n, d[0,n//2])


if __name__ == "__main__":
    main()

