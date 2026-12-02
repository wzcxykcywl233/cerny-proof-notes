"""Verify the raw slow-tail results; optionally export all target-specific certificates."""
from argparse import ArgumentParser
from collections import deque
from fractions import Fraction
from heapq import heappop, heappush
from itertools import product
from math import gcd
from pathlib import Path
import gzip
import json


def table(m, b):
    k, p = len(b), m * len(b)
    a = tuple((i // p) * p + (i + 1) % p for i in range(2 * p))
    f = tuple((i if i % m else i + p) for i in range(p)) + tuple(
        i if i % m else 1 + m * b[(i // m - 1) % k] for i in range(p))
    return a, f


def action(row):
    groups = []
    for start in range(0, len(row), 8):
        chunk = [0]
        for dest in row[start:start + 8]:
            chunk += [mask | 1 << dest for mask in chunk]
        groups.append(chunk)

    def move(mask):
        result = 0
        for group in groups:
            result |= group[mask & 255]
            mask >>= 8
        return result
    return move


def graph(rows):
    moves = tuple(map(action, rows))
    initial = (1 << len(rows[0])) - 1
    nodes, index, trace, edges = [initial], {initial: 0}, [None], []
    for origin, mask in enumerate(nodes):
        pair = []
        for letter, move in zip("af", moves):
            dest = move(mask)
            if dest not in index:
                index[dest] = len(nodes)
                nodes.append(dest)
                trace.append((origin, letter))
            pair.append(index[dest])
        edges.append(pair)
    return nodes, index, edges, trace


def bfs(edges, roots):
    distances = [-1] * len(edges)
    parents = [None] * len(edges)
    queue = deque(roots)
    for i in queue:
        distances[i] = 0
    while queue:
        current = queue.popleft()
        for c, j in zip("af", edges[current]):
            if distances[j] < 0:
                distances[j] = distances[current] + 1
                parents[j] = (current, c)
                queue.append(j)
    return distances, parents


def trace(i, parents):
    path = []
    while parents[i] is not None:
        i, c = parents[i]
        path.append(c)
    return i, "".join(reversed(path))


def pop(mask):
    return bin(mask).count("1")


def follow(mask, word, rows):
    current = {i for i in range(len(rows[0])) if mask >> i & 1}
    for c in word:
        current = {rows[c == "f"][i] for i in current}
    return sum(1 << i for i in current)


def inner_cost(m, b, costs):
    k = len(b)
    moves = (action([(i + 1) % k for i in range(k)]), action(b))
    full = (1 << k) - 1
    ds, heap = {full: 0}, [(0, full)]
    while heap:
        d, current = heappop(heap)
        if d != ds[current]:
            continue
        if pop(current) == 1:
            return d
        for move, cost in zip(moves, costs):
            child = move(current)
            if child not in ds or d + cost < ds[child]:
                ds[child] = d + cost
                heappush(heap, (d + cost, child))
    return None


def general_bounds(m, b):
    nodes, _, edges, _ = graph(table(m, b))
    ds, _ = bfs(edges, [0])
    rt = min((ds[i] for i, mask in enumerate(nodes) if pop(mask) == 1), default=None)
    V = inner_cost(m, b, (m, m + 1))
    k = len(b)
    if len(set(b)) == 2:
        u, v = sorted(set(b))
        d = next((d for d in range(k) if b[(u+d) % k] == b[(v+d) % k]), None)
        assert rt == (None if d is None else m * (m-1) + m*d + 2*(m+1))
    if b[0] != 0 and tuple(b[1:]) == tuple(range(1, k)):
        s = b[0]
        expected = m*(m-1) + m*(k-2)*(k-s) + (m+1)*(k-1)
        assert rt == (expected if gcd(k, s) == 1 else None)
    if rt is None or V is None:
        assert rt == V
        return False
    rho = inner_cost(m, b, (1, 0))
    beta = inner_cost(m, b, (0, 1))
    assert m * (m - 1) + m * rho + (m + 1) * beta <= rt <= m * (m - 1) + V
    if m == 2:
        assert rt == 2 + V
    if m == 3 and b == (0, 0, 3, 2):
        assert rt == 26 and V == 21
    return True


def verify(m, k, all_targets=False):
    p = m * k
    rows = table(m, (1, *range(1, k)))
    nodes, ids, edges, path_from_Q = graph(rows)
    full = nodes[0]
    ranks = list(map(pop, nodes))
    all_dist, _ = bfs(edges, [0])
    rt = min(all_dist[i] for i, mask in enumerate(nodes) if ranks[i] == 1)
    assert rt == m * (m - 1) + m * (k - 1) ** 2 + k - 1
    G = "a" * (m - 1) + "ff"
    W = "ff" + G * (m - 2) + G + ("a" * (m * (k - 1)) + G) * (k - 2)
    assert len(W) == rt and pop(follow(full, W, rows)) == 1
    record = {"m": m, "k": k, "states": 2 * p, "rt": rt, "reset_word": W}

    def certificate(target, end, parents):
        source, word = trace(end, parents)
        root, prefix = trace(source, path_from_Q)
        assert root == 0 and follow(full, prefix, rows) == nodes[source]
        assert follow(nodes[source], word, rows) == nodes[end]
        assert ranks[source] > ranks[target] and nodes[end] & ~nodes[target] == 0
        return {"source_mask": nodes[source], "source_rank": ranks[source], "source_word": prefix,
                "word": word, "length": len(word), "end_mask": nodes[end], "end_rank": ranks[end]}

    if m >= 3:
        target = sum(1 << i for i in range(p) if i % m not in (0, m - 1) and i != 1)
        target |= sum(1 << (p + i) for i in range(m - 1, p, m))
        i = ids[target]
        rank = ranks[i]
        ds, parents = bfs(edges, (j for j, r in enumerate(ranks) if r > rank))
        relevant = [j for j, mask in enumerate(nodes) if mask & ~target == 0 and ds[j] >= 0]
        curve = []
        for b in range(rank + 1):
            end = min((j for j in relevant if ranks[j] >= rank - b),
                      key=lambda j: (ds[j], -ranks[j], j))
            predicted = p + 2 if b < k - 1 else m + 3 if b == k - 1 else 5 if m == 3 else 4
            assert ds[end] == predicted
            curve.append(certificate(i, end, parents))
        record["target_mask"] = target
        record["omission_curve"] = curve
        x = 2 if m == 3 else m - 2
        for omit, absent, word in ((0, 1, "faf" + "a" * (p - 1)),
                                   (k - 1, m - 1, "faaf" + "a" * (m - 1)),
                                   (k, x, "faaff" if m == 3 else "faff")):
            start = follow(full, "ff" + "a" * absent + "f", rows)
            end = follow(start, word, rows)
            assert pop(start) > rank and end & ~target == 0
            assert rank - pop(end) == omit and len(word) == curve[omit]["length"]

    if all_targets:
        proper_ids = range(1, len(nodes))
        targets = {i: {"rank": ranks[i], "target_mask": nodes[i]} for i in proper_ids}
        contained = [[] for _ in nodes]
        for i in proper_ids:
            mask = nodes[i]
            sub = mask
            while sub:
                if sub in ids:
                    contained[i].append(ids[sub])
                sub = (sub - 1) & mask
        keys = {}
        for r in sorted(set(ranks)):
            ds, parents = bfs(edges, (i for i, v in enumerate(ranks) if v == r))
            for i in proper_ids:
                if ranks[i] >= r:
                    continue
                choices = [j for j in contained[i] if ds[j] >= 0]
                if not choices:
                    continue
                end = min(choices, key=lambda j: (ds[j], -ranks[j], j))
                fee = Fraction(ds[end], r - ranks[i])
                options = [("shortest_contained", end, (ds[end], -ranks[end])),
                           ("best_per_rank", end, (fee, ds[end]))]
                if r < ranks[0]:
                    options.append(("best_per_rank_proper_source", end, (fee, ds[end])))
                if ds[i] >= 0:
                    options.append(("shortest_onto", i, (ds[i], r)))
                for label, dest, key in options:
                    if (i, label) not in keys or key < keys[i, label]:
                        keys[i, label] = key
                        targets[i][label] = certificate(i, dest, parents)
        assert all("shortest_contained" in row and "shortest_onto" in row for row in targets.values())
        record["all_targets"] = list(targets.values())
    return record


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--export", type=Path, help="Write gzipped JSON for all targets at (3,4)")
    args = parser.parse_args()
    total = synced = 0
    for m, k in ((2, 3), (2, 4), (3, 3), (3, 4)):
        for b in product(range(k), repeat=k):
            synced += general_bounds(m, b)
            total += 1
    print(f"General tables {total}, synchronizing {synced}")
    for m, k in ((2, 5), (3, 2), (3, 3), (3, 4), (3, 5), (4, 2), (4, 3), (4, 4), (5, 3)):
        record = verify(m, k, args.export is not None and (m, k) == (3, 4))
        print(m, k, record["rt"], [w["length"] for w in record.get("omission_curve", [])[:k + 1]])
        if "all_targets" in record:
            raw = (json.dumps(record, separators=(",", ":")) + "\n").encode()
            args.export.write_bytes(gzip.compress(raw, mtime=0))
            print(f"Exported {len(record['all_targets'])} target records")
