"""Replay priced evacuations, search the full subset graph for entry into one block."""
from collections import deque
from random import Random

from core_return_bridge_check import bridge


def make(k, n, widths, rng=None):
    r = k*n
    rows = []
    for j in range(n-1):
        swap = list(range(n))
        swap[j], swap[j+1] = j+1, j
        rows.append(tuple(i*n+swap[x] for i in range(k) for x in range(n)))
    exits = []
    for i, width in enumerate(widths):
        E = set(range(width)) if rng is None else set(rng.sample(range(n), width))
        exits.append(E)
        twist = [list(range(n)) for _ in range(k)]
        if rng is not None:
            for p in twist:
                rng.shuffle(p)
        elif i == 0:
            twist[2][0], twist[2][1] = 1, 0
        row = []
        for block in range(k):
            for x in range(n):
                dest = (block+1)%k if block == i and x in E else block
                row.append(dest*n+twist[dest][x])
        rows.append(tuple(row))
    if rng is not None:
        # Guarantees synchronization while the priced entrance uses only the chosen subtable.
        extra = list(range(r))
        extra[1] = 0
        rows.append(tuple(extra))
    return rows, exits


def apply(S, word, rows):
    for a in word:
        S = {rows[a][x] for x in S}
    return S


def pair_word(S, T, rows, pure):
    pair = tuple(sorted(S))
    goal = tuple(sorted(T))
    paths = {pair: ()}
    queue = deque([pair])
    while queue:
        p = queue.popleft()
        if p == goal:
            return paths[p]
        for a in pure:
            q = tuple(sorted(rows[a][x] for x in p))
            if q not in paths:
                paths[q] = paths[p]+(a,)
                queue.append(q)
    raise AssertionError("missing pure transport")


def audit(k, n, widths, rng=None):
    rows, exits = make(k, n, widths, rng)
    r = k*n
    Q = set(range(r))
    B = set(range((k-1)*n, r))
    S = Q.copy()
    word = []
    cap = 0
    for i in range(k-1):
        D = set(range(i*n, (i+1)*n))
        E = exits[i]
        dist = {x: min(abs(x-y) for y in E) for x in range(n)}
        cap += 1+n-len(E)+sum(dist.values())
        gate = n-1+i
        while S & D:
            source = min((x%n for x in S & D), key=dist.get)
            end = min(E, key=lambda y: abs(source-y))
            path = list(range(source, end)) if end >= source else list(range(source-1, end-1, -1))
            step = path+[gate]
            S = apply(S, step, rows)
            word.extend(step)
        assert len(word) <= cap
    assert S == B and apply(Q, word, rows) == B
    endmap = tuple(next(iter(apply({x}, word, rows))) for x in range(r))
    order = tuple(sorted(B))
    split = [(x,) for x in order]
    u, _, ij = bridge(rows, split, endmap, [order], 0)
    assert len(u) <= r-n+1
    witness = tuple(order[i] for i in ij)
    begin = len(word)
    while len(S)>1:
        p = sorted(S)[:2]
        steer = pair_word(p, witness, rows, range(n-1))
        assert len(steer) <= 2*(n-2)
        operation = steer+u+tuple(word[:begin])
        shrunk = apply(S, operation, rows)
        assert shrunk <= B and len(shrunk) < len(S)
        word.extend(operation)
        S = shrunk
    assert apply(Q, word, rows) == S
    assert len(word) <= cap + (n-1)*(2*(n-2)+r-n+1+cap)
    return cap, begin, len(word)


def shortest_entry(k, n):
    rows, _ = make(k, n, [n//2]*k)
    full = (1<<(k*n))-1
    targets = [((1<<n)-1)<<(i*n) for i in range(k)]
    moves = [[1<<x for x in row] for row in rows]
    seen = {full}
    queue = deque([(full, 0)])
    while queue:
        mask, cost = queue.popleft()
        if any(mask & ~block == 0 for block in targets):
            return cost
        for row in moves:
            remaining, new = mask, 0
            while remaining:
                bit = remaining & -remaining
                new |= row[bit.bit_length()-1]
                remaining ^= bit
            if new not in seen:
                seen.add(new)
                queue.append((new, cost+1))
    raise AssertionError("full set never enters one block")


if __name__ == '__main__':
    rng = Random(33019)
    count = 0
    for k,n in [(3,4),(5,5),(4,7),(7,4)]:
        for _ in range(8):
            widths = [rng.randint(1,n) for _ in range(k)]
            audit(k,n,widths,rng)
            count += 1
    print("Arbitrary-width tables, whole-word replay:", count)
    for k,n in [(3,4),(4,4),(3,6)]:
        optimum = shortest_entry(k,n)
        lower = (n//2)*(n//2+1)//2
        cap, entry, reset = audit(k,n,[n//2]*k)
        assert lower <= optimum <= entry <= cap
        print("Half-width table", (k,n), "bound / shortest any-block / replayed entry / reset",
              (lower, optimum, entry, reset))
