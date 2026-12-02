"""Check the two-cycle weighted bound on complete small tables and replay raw words."""
from collections import deque
from fractions import Fraction
from itertools import product
from math import gcd


def rotation(p, q):
    return tuple((i + 1) % p for i in range(p)) + tuple(p + (i + 1) % q for i in range(q))


def linear_rank(rows):
    basis = {}
    for row in rows:
        v = list(map(Fraction, row))
        for pivot in sorted(basis):
            c = v[pivot]
            if c:
                v = [x - c * y for x, y in zip(v, basis[pivot])]
        pivot = next((i for i, x in enumerate(v) if x), None)
        if pivot is not None:
            basis[pivot] = [x / v[pivot] for x in v]
    return len(basis)


def bit_positions(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length() - 1
        mask ^= bit


def pull(row, mask):
    return sum(1 << i for i, dest in enumerate(row) if mask & (1 << dest))


def weighted_certificate(p, q, gate):
    k = sum(y >= p for y in gate[:p])
    l = sum(y < p for y in gate[p:])
    assert k and l
    A, B = l // gcd(k, l), k // gcd(k, l)
    weights = (A,) * p + (B,) * q
    rot = rotation(p, q)
    g = gcd(p, q)
    L = p + q - g - 1
    time_weights = [sum(0 <= t - j * g < p for j in range(q // g)) for t in range(L + 1)]
    assert min(time_weights) > 0
    dev = [-w for w in weights]
    for i, y in enumerate(gate):
        dev[y] += weights[i]
    rows = []
    for _ in time_weights:
        rows.append(dev)
        shifted = [0] * len(rot)
        for i, y in enumerate(rot):
            shifted[y] = dev[i]
        dev = shifted
    assert all(sum(w * row[i] for w, row in zip(time_weights, rows)) == 0
               for i in range(p + q))
    dim = linear_rank(rows)
    D = (p + 1) * (q + 1) - max(0, p + 1 - B) * max(0, q + 1 - A)
    levels = {A * i + B * j for i in range(p + 1) for j in range(q + 1)}
    assert len(levels) == D
    return weights, D, L, dim


def finite_check(p, q, gate, trace=False):
    r = p + q
    full = (1 << r) - 1
    maps = (rotation(p, q), gate)
    parents = {full: 0}
    queue = deque([full])
    shortest = None
    while queue:
        s = queue.popleft()
        if s & (s - 1) == 0:
            shortest = parents[s]
            break
        for row in maps:
            nxt = 0
            for i in bit_positions(s):
                nxt |= 1 << row[i]
            if nxt not in parents:
                parents[nxt] = parents[s] + 1
                queue.append(nxt)
    if shortest is None:
        return False
    weights, D, L, dim = weighted_certificate(p, q, gate)
    E = r - dim + L
    assert dim >= 1
    mass = [sum(weights[i] for i in bit_positions(s)) for s in range(full + 1)]
    pulls = [[pull(row, s) for s in range(full + 1)] for row in maps]

    def expand(start):
        queue = deque([(start, "")])
        seen = {start}
        while queue:
            s, suffix = queue.popleft()
            if mass[s] > mass[start]:
                return s, suffix
            if len(suffix) == E:
                continue
            for j, letter in enumerate("af"):
                nxt = pulls[j][s]
                if nxt not in seen:
                    queue.append((nxt, letter + suffix))
                    seen.add(nxt)
        raise AssertionError(("no expansion by the proved cutoff", start, E))

    expansions = {s: expand(s) for s in range(1, full)}
    s, word, pieces = 1, "", []
    while s != full:
        s, prefix = expansions[s]
        word = prefix + word
        pieces.append((len(prefix), mass[s]))
    assert len(pieces) <= D - 2 and shortest <= len(word) <= E * (D - 2)
    active = set(range(r))
    for ch in word:
        row = maps["af".index(ch)]
        active = {row[i] for i in active}
    assert active == {0}
    if trace:
        return weights, D, L, dim, E, shortest, word, pieces
    return True


def check_slow_family(m, h):
    # For h >= 2 both colliding phases lie in Y; for h = 1 only phase 1 does.
    forced = {1} if h == 1 else set(range(h))
    swaps = set(i for i in range(m) if i not in forced)
    swaps = set(sorted(swaps)[:h])
    rot = rotation(m, m)
    gate = []
    for i in range(2 * m):
        phase, upper = i % m, i >= m
        out_phase = 1 if phase == 0 else phase
        out_upper = False if phase in forced else upper ^ (phase in swaps)
        gate.append(out_phase + m * int(out_upper))
    assert sum(x >= m for x in gate[:m]) == h
    assert sum(x < m for x in gate[m:]) == 2 * h
    active = set(range(2 * m))
    for _ in range(m - 2):
        active = {gate[x] for x in active}
        # Replay the whole rotation block as one modular shift.
        active = {x // m * m + (x % m - 1) % m for x in active}
    active = {gate[x] for x in active}
    assert {x % m for x in active} == {1}
    if h >= 2:
        assert active == {1}
    assert {gate[x] for x in active} == {1}
    if m <= 6:
        assert rot == tuple((x // m) * m + (x + 1) % m for x in range(2 * m))
        result = finite_check(m, m, gate, trace=True)
        assert (m - 1) ** 2 <= result[5] <= (m - 1) ** 2 + int(h == 1)


def main():
    p, q = 2, 3
    crossing = synced = 0
    for gate in product(range(p + q), repeat=p + q):
        if any(y >= p for y in gate[:p]) and any(y < p for y in gate[p:]):
            crossing += 1
            synced += finite_check(p, q, gate)
    print(f"2+3 states: {crossing} strongly connected gates, {synced} synchronizing, "
          f"{synced * ((1 << (p + q)) - 2)} proper nonempty targets checked")
    g = (2, 6, 1, 1, 4, 6, 7, 2)
    print("3+5 handoff table (weights, D, L, d, E, rt, root-0 word, (cost,mass) stages):",
          finite_check(3, 5, g, trace=True))
    for m in (4, 5, 6, 24, 75, 120):
        for h in sorted({1, 2, m // 3, m // 2}):
            check_slow_family(m, h)
    print("Slow quotient lifts checked through 240 states.")


if __name__ == "__main__":
    main()
