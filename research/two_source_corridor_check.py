"""Replay all raw rows of the protected two-source family, with optional JSONL."""
from collections import deque
from heapq import heappop, heappush
from itertools import product
from random import Random
import argparse
import json


# Pair (i,j) denotes rotation^i reflection^j; D_3 realizes S_3.
I = (0, 0)
V = (0, 1)
U = (1, 0)


def group(n):
    return list(product(range(n), range(2)))


def mul(a, b, n):
    return ((a[0] + (-1 if a[1] else 1)*b[0]) % n, a[1] ^ b[1])


def inv(a, n):
    return ((a[0] if a[1] else -a[0]) % n, a[1])


def paths_K():
    paths = {I: ()}
    todo = deque([I])
    while todo:
        x = todo.popleft()
        for a in (U, inv(U, 3), V):
            y = mul(a, x, 3)
            if y not in paths:
                paths[y] = paths[x] + (a,)
                todo.append(y)
    return paths


def local_reset():
    start = frozenset(group(3))
    todo = deque([(start, ())])
    seen = {start}
    while todo:
        occupied, word = todo.popleft()
        if occupied == {I}:
            return word
        for x in group(3):
            sources = {mul(x, U, 3), mul(x, V, 3)}
            after = frozenset(x if k in sources else k for k in occupied)
            if after not in seen:
                seen.add(after)
                todo.append((after, word + (x,)))
    raise AssertionError("missing shell reset")


class Table:
    def __init__(self, t, n):
        self.t, self.n = t, n
        self.phase = list(product(group(3), group(n)))
        assert self.phase[0] == (I, I)
        self.index = {p: t+i-1 for i, p in enumerate(self.phase) if i}
        self.index[I, I] = 0
        self.states = t + len(self.phase) - 1

    def locate(self, i):
        return self.phase[max(0, i-self.t+1)]

    def step(self, x, act, arg):
        if act == "core":
            return (x+1) % self.t if x == arg else x
        if act == "swap":
            return x ^ 1 if x in (arg, arg+1) else x
        k, b = self.locate(x)
        if act == "K":
            return self.index[mul(arg, k, 3), b]
        if act == "B":
            return self.index[k, mul(arg, b, self.n)]
        if act == "fan":
            return 0 if b == I and k in (U, V) else x
        if act == "gate":
            if x < self.t:
                return self.index[(I, arg) if x == self.t-1 else (V, I)]
            if (k, b) == (I, arg):
                return self.index[V, arg]
            return x
        raise ValueError(act)

    def actions(self):
        return ([("core", x) for x in range(self.t)] +
                [("swap", x) for x in range(0, self.t, 2)] +
                [("K", x) for x in (U, inv(U, 3), V)] +
                [(act, x) for act in ("B", "gate") for x in (U, inv(U, self.n), V)] +
                [("fan", None)])


def replay(t, n, log=None):
    model = Table(t, n)
    occupied, length = set(range(model.states)), 0

    def read(act, arg=None):
        nonlocal occupied, length
        occupied = {model.step(x, act, arg) for x in occupied}
        length += 1

    read("K", V)
    path = [(i, 0) for i in range(n)] + [(i, 1) for i in reversed(range(n))]
    words = paths_K()
    for j, fiber in enumerate(path):
        if j:
            h = mul(inv(path[j-1], n), fiber, n)
            read("B", inv(h, n))
        for x in local:
            for a in words[inv(x, 3)]:
                read("K", a)
            read("fan")
            for a in words[x]:
                read("K", a)
    assert occupied == {model.index[I, b] for b in group(n)}
    entry = length
    actual_costs = {len(path): entry}
    for j in reversed(range(1, len(path))):
        h = mul(inv(path[j], n), path[j-1], n)
        start_rank = len(occupied)
        assert 0 in occupied and model.index[I,h] in occupied
        for x in range(t-1):
            read("core", x)
        read("gate", h)
        # The intended target really moves away under the same gate.
        assert {model.index[I,h], model.index[V,h]} <= occupied
        assert len(occupied) == start_rank
        read("B", inv(h, n))
        assert {0, model.index[V,I]} <= occupied and model.index[U,I] not in occupied
        read("fan")
        assert len(occupied) == start_rank-1 and 0 in occupied
        if log:
            print(json.dumps(dict(source=path[j], target=path[j-1], spare_occupied=True,
                                  rank_before=start_rank,rank_after_gate=start_rank,
                                  rank_after_fan=len(occupied),total=length)), file=log)
        actual_costs[len(occupied)] = length
    assert all(cost == entry+(t+2)*(2*n-k) for k,cost in actual_costs.items())
    return model.states, entry, length, actual_costs


def first_loss(t,n):
    # Explore all full rank configurations labelled by initial positions implicitly:
    # prior translations merely permute the B fibers; colors below record them.
    model = Table(t,n)
    for gate in [("fan",None)]+[("gate",h) for h in (U,inv(U,n),V)]:
        for current_core in range(t):
            start = [current_core]+list(range(t,model.states))
            images = {}
            for x in start:
                y = model.step(x,*gate)
                images.setdefault(y,[]).append(model.locate(x)[1])
            assert len(images) < len(start)
            for fiber in images.values():
                assert len(set(fiber)) == 1


def exact_small(t,n):
    model = Table(t,n)
    rows = [[model.step(x,*a) for x in range(model.states)] for a in model.actions()]
    # Normal closure of every distinct pair is universal on the raw table.
    for i in range(model.states):
        for j in range(i):
            parent = list(range(model.states))
            def root(x):
                while x != parent[x]:
                    x = parent[x]
                return x
            stack = [(i,j)]
            while stack:
                x,y = stack.pop()
                v,w = root(x),root(y)
                if v != w:
                    parent[v] = w
                    stack.extend((a[x],a[y]) for a in rows)
            assert len({root(x) for x in range(model.states)}) == 1


def forest_tests():
    rng = Random(3705)
    tested = 0
    for b in (2, 3, 4):
        for _ in range(25):
            identity = tuple(range(b))
            controls = []
            for _ in range(rng.randrange(3)):
                p = list(identity)
                rng.shuffle(p)
                controls.append(tuple(p))
            group = {identity}
            todo = [identity]
            while todo:
                p = todo.pop()
                for q in controls:
                    new = tuple(q[x] for x in p)
                    if new not in group:
                        group.add(new)
                        todo.append(new)
            # The two zero-gate-price internal operations change all fibers at once.
            rows = [(tuple(x ^ 1 for x in range(2*b)), 0),
                    (tuple(2*(x//2) for x in range(2*b)), 0)]
            for g in controls:
                rows.append((tuple(2*g[x//2]+x%2 for x in range(2*b)), 0))
            edges = {}
            for _ in range(rng.randint(1, 4)):
                src, dst = rng.sample(identity, 2)
                price = rng.randint(1, 9)
                table = [2*(x//2)+rng.randrange(2) for x in range(2*b)]
                table[2*src+rng.randrange(2)] = 2*dst+rng.randrange(2)
                rows.append((tuple(table), price))
                for g in group:
                    edge = (g[src], g[dst])
                    edges[edge] = min(edges.get(edge, price), price)
            full = (1 << (2*b))-1
            dist = {full: 0}
            heap = [(0, full)]
            min_rank = [float('inf')]*(b+1)
            while heap:
                cost, mask = heappop(heap)
                if dist[mask] != cost:
                    continue
                rank = bin(mask).count('1')
                for k in range(rank,b+1):
                    min_rank[k] = min(min_rank[k], cost)
                for f, price in rows:
                    y = 0
                    for x in range(2*b):
                        if (mask >> x) & 1:
                            y |= 1 << f[x]
                    val = cost+price
                    if val < dist.get(y, float('inf')):
                        dist[y] = val
                        heappush(heap, (val, y))
            opt = [float('inf')]*(b+1)
            for f in product(*[[x]+[y for y in identity if (x,y) in edges] for x in identity]):
                roots = {x for x in identity if f[x]==x}
                valid = True
                for x in identity:
                    y=x
                    for _ in identity:
                        y=f[y]
                    if y not in roots:
                        valid=False
                        break
                if valid:
                    price = sum(edges[x,y] for x,y in enumerate(f) if x!=y)
                    opt[len(roots)] = min(opt[len(roots)], price)
            assert opt[1:] == min_rank[1:]
            tested += b
    return tested


local = local_reset()
if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--trace", type=argparse.FileType("w"))
    args = parser.parse_args()
    print("K conjugated fans and their centers:", local)
    for s in (3,5,7):
        r,h,full,costs = replay(2*s**3,s*s,args.trace)
        if s == 3:
            first_loss(2*s**3, s*s)
        rank = (r+12*s*s-1)//(12*s*s)
        print("s, r, prefix to one per fiber, target rank/cost, reset:", s,r,h,rank,costs[rank],full)
    print("Fiber forest vs full raw gate-price search, target ranks:", forest_tests())
    exact_small(4,3)
    print("All pair-generated congruences on the small 39-state table are universal.")
