"""Independent BFS of real reachable subsets, plus raw-letter replay of optimal prefixes."""
from collections import deque
from random import Random


def rows(m, bits):
    n = 2 * m - 1
    rotate = list(range(1, m)) + [0] + list(range(m + 1, n)) + [m]
    gate = list(range(m - 1)) + [n - 1] + [j + e for j, e in enumerate(bits)] + [m - 1]
    return (rotate, gate)


def go(mask, row):
    out = 0
    while mask:
        bit = mask & -mask
        out |= 1 << row[bit.bit_length() - 1]
        mask ^= bit
    return out


def bitsize(mask):
    return bin(mask).count("1")


def full_search(table):
    n = len(table[0])
    start = (1 << n) - 1
    dist = {start: 0}
    rank_first = {n: 0}
    predecessors = {start: []}
    queue = deque([start])
    while queue:
        mask = queue.popleft()
        for row in table:
            out = go(mask, row)
            if out not in dist:
                dist[out] = dist[mask] + 1
                queue.append(out)
                rank_first.setdefault(bitsize(out), dist[out])
            predecessors.setdefault(out, []).append(mask)
    thresholds = [min(dist for rank, dist in rank_first.items() if rank <= k)
                  for k in range(1, n + 1)]
    return thresholds, predecessors


def subset_compressions(m, predecessors):
    lower = (1 << m) - 1
    comparisons = 0
    for k in range(1, m):
        dist = {x: 0 for x in predecessors if bitsize(x) <= k}
        q = deque(dist)
        while q:
            x = q.popleft()
            for p in predecessors[x]:
                if p not in dist:
                    dist[p] = dist[x] + 1
                    q.append(p)
        for s in range(1, lower + 1):
            a = [j for j in range(m) if (s >> j) & 1]
            d = len(a) - k
            if d <= 0:
                continue
            gaps = sorted([v - u for u, v in zip(a, a[1:])] + [a[0] + m - a[-1]])
            needed = sum(gaps[:d])
            assert (m // 2 + 2) * needed <= dist[s] <= (2*m + 1) * needed
            comparisons += 1
    return comparisons


def replay(m):
    c = m // 2
    t = rows(m, [int(j >= c) for j in range(m - 2)])
    s = (1 << (2*m - 1)) - 1
    for a in (1, 0, 1):
        s = go(s, t[a])
    assert bitsize(s) == m
    total = 3
    for d in range(1, c + 1):
        turns = c + 1 + int(m % 2 == 1 and d % 2 == 0 and d < c)
        total += turns + 1
        for _ in range(turns):
            s = go(s, t[0])
            assert bitsize(s) == m - d + 1
        s = go(s, t[1])
        assert bitsize(s) == m - d
    assert total == 3 + (c + 2) * c + (m % 2) * ((c - 1) // 2)
    return total


def main():
    rng = Random(1129)
    ncomparisons = 0
    for m in range(8, 13):
        c = m // 2
        for trial in range(3):
            bits = [0 if j < c else (rng.randrange(2) if trial else 1) for j in range(m - 2)]
            prefix, reverse = full_search(rows(m, bits))
            assert prefix[m] == 1 and prefix[m - 1] == 3
            for d in range(1, m):
                val = prefix[m - d - 1]
                assert 3 + (c + 2) * d <= val <= 4 + (2*m + 1) * d
                if m % 2 == 0 and bits[c] and d <= c:
                    assert val == 3 + (c + 2) * d
                if m % 2 == 1 and bits[c] and bits[c + 1] and d <= c:
                    assert val == 3 + (c + 2) * d + (d - 1) // 2
            if m <= 10:
                ncomparisons += subset_compressions(m, reverse)
            if not trial:
                print("m",m,"reachable real subsets",len(reverse),
                      "minimum lengths to ranks m down to ceil(m/2)",prefix[(m-1)//2:m][::-1])
    print("Independent batch-distance comparisons:", ncomparisons)
    for m in (16, 17, 32, 33, 64, 65, 128, 129):
        print("m", m, "optimal raw prefix to rank",m - m//2,"steps",replay(m))


if __name__ == "__main__":
    main()
