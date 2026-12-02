"""Replay a route with an anchor chosen from the current external component."""
from collections import deque
from itertools import combinations


def find_word(start, done, next_items):
    todo = deque([start])
    parent = {start: None}
    while todo:
        x = todo.popleft()
        if done(x):
            word = []
            while parent[x] is not None:
                x, a = parent[x]
                word.append(a)
            return word[::-1]
        for a, y in next_items(x):
            if y not in parent:
                parent[y] = (x, a)
                todo.append(y)
    raise AssertionError("unreachable")


def build(k, h, compress_outside=False):
    t = 2*k
    r = t+2*h
    rng = range(r)
    partial = list(range(t))+[t+((z-t)^1) for z in range(t,r)]
    rows = []
    for x in range(0,t,2):
        f = partial[:]
        f[x],f[x+1] = f[x+1],f[x]
        rows.append(f)
    for x in range(t):
        f = partial[:]
        f[x] = (x+1)%t
        rows.append(f)
    if compress_outside:
        f = list(rng)
        for z in range(t,r):
            f[z] = t+(z%2)
        rows.append(f)
    gamma = len(rows)
    for z in range(t,r):
        anchor = (z-t)//2*2
        f = [x if x in (anchor,anchor+1) else z for x in range(t)]+list(range(t,r))
        f[z] = anchor
        rows.append(f)
    return rows,gamma


def audit(k, h, compress_outside=False):
    t = 2*k
    r = t+2*h
    rows,gamma = build(k,h,compress_outside)
    if not compress_outside:
        for i in range(k):
            failures = sum(any(rows[gamma+z-t][x]>=t for x in (2*i,2*i+1)) for z in range(t,r))
            assert failures>=2*h-2
        for z in range(t,r):
            assert [a for a,p in enumerate(rows) if p[z]<t]==[gamma+z-t]
    S = set(range(r))
    price = 0
    def read(a):
        nonlocal S, price
        S = {rows[a][x] for x in S}
        price += 1
    def park(x,i):
        target = (2*i,2*i+1)
        safe = [a for a in range(gamma) if all(rows[a][y] in target for y in target)]
        return find_word(x,target.__contains__,lambda v:((a,rows[a][v]) for a in safe))
    if compress_outside:
        # Deliberately do not mark any return component. The restricted
        # outside automaton has minimum rank two, since parity is permuted.
        read(gamma-1)
        assert len({x for x in S if x>=t}) == 2
    while len(S)>(4 if compress_outside else 2):
        rank = len(S)
        start = price
        while len(S)==rank:
            inside = sorted(x for x in S if x<t)
            if len(inside)>=3:
                tracked = inside[:3]
                for j in range(3):
                    for a in park(tracked[j],0):
                        read(a)
                        tracked = [rows[a][x] for x in tracked]
                assert len(S)<rank
            else:
                assert not compress_outside
                z = min(x for x in S if x>=t)
                block = (z-t)//2
                for j in range(len(inside)):
                    for a in park(inside[j],block):
                        read(a)
                        inside = [rows[a][x] for x in inside]
                        z = rows[a][z]
                assert z in S and (z-t)//2==block
                read(gamma+z-t)
                assert len(S)<rank or sum(x<t for x in S)>len(inside)
        assert price-start <= 3*(2*(t-2)+2*h+1)+3*(t-2)
    residual = len(S)
    while len(S)>1:
        x,y = sorted(S)[:2]
        w = find_word((x,y),lambda p:p[0]==p[1],
                      lambda p:((a,tuple(sorted((f[p[0]],f[p[1]])))) for a,f in enumerate(rows)))
        for a in w:
            read(a)
    return r,residual,price


def check_primitive(k,h):
    rows,_ = build(k,h)
    n = len(rows[0])
    for x,y in combinations(range(n),2):
        leader = list(range(n))
        def root(z):
            while leader[z]!=z:
                z = leader[z]
            return z
        todo = deque([(x,y)])
        while todo:
            u,v = todo.popleft()
            i,j = root(u),root(v)
            if i!=j:
                leader[j]=i
                todo.extend((f[u],f[v]) for f in rows)
        assert len({root(z) for z in range(n)})==1


if __name__ == "__main__":
    for args in ((3,3),(7,7),(10,5),(27,9)):
        print("states, residual rank, replayed length:",audit(*args))
    print("minimum-rank fallback:",audit(9,7,True))
    check_primitive(4,3)
    print("All 91 generating pairs of the 14-state example give universal congruence.")
