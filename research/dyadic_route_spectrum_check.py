"""Independent raw-table checks for dyadic_route_spectrum.md; Python standard library."""
from collections import defaultdict, deque
from itertools import combinations, product
from random import Random


def rows(m):
    Q = range(2 * m)
    def row(f):
        return tuple(2 * (i % m) + s for i, s in (f(x // 2, x % 2) for x in Q))
    return (
        row(lambda i, s: (i + 1, 0)),
        row(lambda i, s: (i + 1, 1)),
        row(lambda i, s: (i + 1, s if i else 0)),
        row(lambda i, s: (i + int(i == 0 and s == 0), 0)),
        row(lambda i, s: (i + int(i == 0 and s == 1), 0)),
        row(lambda i, s: (i, int(i == 0))),
    )


def pair_distances(table):
    rev = defaultdict(list)
    pending = deque()
    n = len(table[0])
    dist = {(i, i): 0 for i in range(n)}
    pending.extend(dist)
    for pair in combinations(range(n), 2):
        for f in table:
            rev[tuple(sorted(f[x] for x in pair))].append(pair)
    while pending:
        target = pending.popleft()
        for pair in rev[target]:
            if pair not in dist:
                dist[pair] = dist[target] + 1
                pending.append(pair)
    return dist


def distance(S, dist):
    return min(dist[p] for p in combinations(sorted(S), 2))


def gaps(phases, m):
    order = sorted(phases)
    return [(x, (order[(k + 1) % len(order)] - x) % m) for k, x in enumerate(order)]


def model(S, m):
    phase_gaps = gaps((x // 2 for x in S), m)
    return min((m * (g-1) + (-i) % m + 1, i, g) for i, g in phase_gaps)


def drop(S, table, src, gap, m):
    """Replay a chosen collision; verify no intermediate loss in the actual rows."""
    S = set(S)
    size = len(S)
    cost = 0
    rotations = 0
    for push in range(gap):
        wait = (-src) % m if push == 0 else m-1
        for _ in range(wait):
            S = {table[0][x] for x in S}
            assert len(S) == size
        rotations += wait
        tag, = [x % 2 for x in S if x // 2 == 0]
        S = {table[3 + tag][x] for x in S}
        assert len(S) == size - (push == gap - 1)
        cost += wait + 1
    return S, cost, rotations


def optimal_phase_ends(S, table, dist):
    """Enumerate the shortest-word DAG directly, recording all endpoints."""
    level = {frozenset(S)}
    size = len(S)
    for k in range(distance(S, dist), 0, -1):
        next_level = set()
        for T in level:
            for f in table:
                U = frozenset(f[i] for i in T)
                if (k == 1 and len(U) < size) or (k > 1 and len(U) == size and distance(U, dist) == k - 1):
                    next_level.add(U)
        level = next_level
    return {frozenset(x // 2 for x in T) for T in level}


def greedy_check(m, table, dist):
    a = m.bit_length() - 1
    S = set(table[0])
    lengths = []
    while len(S) > 1:
        expected, src, gap = model(S, m)
        assert distance(S, dist) == expected
        S, cost, _ = drop(S, table, src, gap, m)
        assert cost == expected
        lengths.append(cost)
    tier_formula = []
    for u in range(a):
        d = 2 ** u
        tier_formula.extend([m*(d-1)+d] + [m*(d-1)+3*d]*(m//(2*d)-1))
    assert lengths == tier_formula
    assert sum(lengths) == ((a-2)*m*m+(3*a-2)*m)//2+2
    tails = [sum(v > (2 ** j)*2*m for v in lengths) for j in range(a)]
    assert tails == [max((m//(2 ** (j+2)))-1, 0) for j in range(a)]
    return sum(lengths), tails


def spectrum_check(m, table, dist, counts):
    target_gaps = [1]
    for j, count in enumerate(counts):
        target_gaps += [2 ** (j+1)+1] * count
    anchor_list = [0]
    for g in target_gaps:
        anchor_list.append(anchor_list[-1] + g)
    assert anchor_list[-1] <= m // 2
    anchor_set = set(anchor_list)
    S = set(table[0])
    lengths = [1]
    frame = 0
    for src in range(m):
        if src not in anchor_set:
            S, cost, rot = drop(S, table, (src+frame)%m, 1, m)
            assert cost <= m
            lengths.append(cost)
            frame = (frame+rot)%m
    assert {(x//2-frame)%m for x in S} == anchor_set
    for k, g in enumerate(target_gaps):
        lower = distance(S, dist)
        src = (anchor_list[k]+frame)%m
        S, cost, rot = drop(S, table, src, g, m)
        assert m*(g-1) < lower <= cost <= m*g
        if k:
            assert cost == m*g
        frame = (frame+rot)%m
        lengths.append(cost)
        assert {(x//2-frame)%m for x in S} == set(anchor_list[k+1:])
    for j in range(len(counts)+1):
        assert sum(v > (2**j)*2*m for v in lengths) == sum(counts[j:])
    assert sum(lengths) <= 1 + m*m + m*m//2
    return sum(lengths)


def check(m):
    table = rows(m)
    assert max(len(set(f)) for f in table) < 2*m
    dist = pair_distances(table)
    assert len(dist) == 2*m*(2*m+1)//2
    rng = Random(m)
    allsmall = product((-1, 0, 1), repeat=m) if m <= 8 else (
        [rng.randrange(-1, 2) for _ in range(m)] for _ in range(72))
    checks = 0
    for tags in allsmall:
        S = {2*i+t for i, t in enumerate(tags) if t >= 0}
        if len(S) < 2:
            continue
        expected, src, g = model(S, m)
        assert expected == distance(S, dist)
        if m == 4 or (m == 8 and checks % 149 == 0):
            T, _, _ = drop(S, table, src, g, m)
            assert optimal_phase_ends(S, table, dist) == {frozenset(x//2 for x in T)}
        checks += 1
    total, tails = greedy_check(m, table, dist)
    S = set(table[0])
    good = [1]
    S, c, _ = drop(S, table, 0, 1, m)
    good.append(c)
    while len(S) > 1:
        S, c, _ = drop(S, table, 1, 1, m)
        good.append(c)
    assert sum(good) == 2+m*(m-2)
    assert max(good) <= m
    counts = [int(m >= 8), int(m >= 32), int(m >= 64), int(m >= 128)]
    designed = spectrum_check(m, table, dist, counts)
    return checks, total, tails, sum(good), designed


def quaternion_check(m):
    """Check two distinct continuations of the same genuine quaternion prefix."""
    ring, r = 2*m, 4*m
    step = m//2-1
    def mul(x, y):
        i, e = x % ring, x // ring
        j, f = y % ring, y // ring
        return (i + (-j if e else j) + m*e*f) % ring + ring*(e^f)
    common = [1, ring, ring, ring]
    table = [[mul(t, x) for x in range(r)] for t in common]
    table[2][0] = mul(ring, step)
    table[3][0] = mul(ring, mul(step, ring))
    dist = pair_distances(table)
    reverse = defaultdict(list)
    for letter, row in enumerate(table[:2]):
        for x, y in enumerate(row):
            reverse[y].append((x, letter))
    align = {0: ()}
    queue = deque([0])
    while queue:
        y = queue.popleft()
        for x, letter in reverse[y]:
            if x not in align:
                align[x] = (letter,) + align[y]
                queue.append(x)
    diameter = max(map(len, align.values()))
    live, frame = set(range(r)), 0
    def push(ref, gate, should_drop):
        nonlocal live, frame
        old = len(live)
        physical = mul(frame, ref)
        assert physical in live
        control = align[physical]
        for a in control:
            live = {table[a][x] for x in live}
            frame = mul(common[a], frame)
            assert len(live) == old
        assert mul(frame, ref) == 0
        live = {table[gate][x] for x in live}
        frame = mul(common[gate], frame)
        assert len(live) == old-int(should_drop)
        return len(control)+1
    for x in range(ring, r):
        assert push(x, 3, True) <= r
    for i in range(m, ring):
        assert push(i*step % ring, 2, True) <= r
    entrance, entrance_frame = live.copy(), frame
    assert entrance == {mul(frame, i*step % ring) for i in range(m)}
    for i in range(m-1):
        assert push(i*step % ring, 2, True) <= r
    assert len(live) == 1
    live, frame = entrance, entrance_frame
    stages = []
    d = 1
    while d <= m//2:
        for k in range(d-1, m, 2*d):
            if k+d >= m:
                break
            shortest = distance(live, dist)
            cost = sum(push(i*step % ring, 2, i == k+d-1) for i in range(k, k+d))
            assert d+step*((d+1)//2-1) <= shortest <= cost <= (diameter+1)*d
            stages.append(cost)
        d *= 2
    assert len(live) == 1 and len(stages) == m-1
    tails = [sum(v > r*(2**j) for v in stages) for j in range(m.bit_length())]
    for j, value in enumerate(tails):
        assert value <= m//(2**(j+1))
        if 2**(j+7) <= m//2:
            assert value >= m//(2**(j+8))
    return tails


if __name__ == '__main__':
    for size in (4, 8, 16, 32, 64, 128):
        checks, total, tails, good, designed = check(size)
        print(f'm={size} pair-distance cases={checks} greedy from thin={total} '
              f'M={tails} short-route total={good} prescribed-route total={designed}')
    for m in (16, 64):
        print(f'quaternion r={4*m} matched-route tails={quaternion_check(m)}')
