"""Scan short original menus and skip raw tables that are not strongly connected/synchronizing."""
from balanced_face_check import compose, compress, independent_min_rank
from itertools import product
from collections import Counter, deque
from random import Random
import sys


def coreachable(rows):
    r = len(rows[0])
    back = [set() for _ in range(r)]
    for m in rows:
        for i, j in enumerate(m):
            back[j].add(i)
    for edges in [[set(m[i] for m in rows) for i in range(r)], back]:
        todo, seen = deque([0]), {0}
        while todo:
            for v in edges[todo.popleft()]:
                if v not in seen:
                    seen.add(v)
                    todo.append(v)
        if len(seen) < r:
            return False
    return True


def raw(rows, r):
    identity = tuple(range(r))
    todo, seen = {identity}, {identity}
    for _ in range(r - 1):
        new = {compose(a, b) for a in todo for b in rows} - seen
        seen |= new
        todo = new
    return seen


def scan(r, times):
    rng = Random(63024 + r)
    maps = list(product(range(r), repeat=r)) if times == 0 else []
    samples = ((a,b) for i,a in enumerate(maps) for b in maps[i:]) if times == 0 else (
        [tuple(rng.randrange(r) for _ in range(r)) for _ in range(2)] for j in range(times))
    hist = Counter()
    witness = {}
    for A in samples:
        if not coreachable(A) or independent_min_rank(A, r) != 1:
            continue
        menu = raw(A, r)
        short = min(len(set(map_)) for map_ in menu)
        if short == 1:
            hist[('immediate-reset',)] += 1
            continue
        k,kp,h,m,price,B,_ = compress(list(menu))
        hist[short,k,kp,m] += 1
        witness.setdefault((short,k,kp,m),A)
    print('r',r,'counts',sorted(hist.items(),key=str),'extreme',max(witness,default=None),witness.get(max(witness,default=None)),flush=True)


if __name__ == '__main__':
    scan(int(sys.argv[1]),int(sys.argv[2]))
