"""Two-cycle exact integer weights and direct test of short expanding windows."""
from collections import deque
from fractions import Fraction
from math import gcd
from random import Random
from cross_rank_clock import inv, cost
from cross_rank_leader import paths, Arc


def strong(table):
    n = len(table[0])
    ed = [Arc(x,y,i,0) for i,f in enumerate(table) for x,y in enumerate(f)]
    return len(paths([0],ed)) == n and len(paths([0],ed,True)) == n


def weights(table, p):
    n = len(table[0])
    flow = set()
    for b in table:
        u, v = sum(i >= p for i in b[:p]), sum(i < p for i in b[p:])
        if u or v:
            flow.add((u,v))
    def ratio(uv):
        return Fraction(uv[1], uv[0]) if uv[0] else Fraction(n+1)
    low, high = min(flow, key=ratio), max(flow, key=ratio)
    u,v = (low if ratio(low)==ratio(high)
           else (low[0]+high[0],low[1]+high[1]))
    g = gcd(u,v)
    return [v//g]*p + [u//g]*(n-p)


def verify(table, p, mu):
    n = len(mu)
    q = n-p
    W = []
    for b in table:
        cur = b
        for _ in range(n-1):
            W.append(cur)
            cur = [table[0][y] for y in cur]
    def mass(s):
        return sum(m for i,m in enumerate(mu) if s & (1 << i))
    full = (1 << n)-1
    def increase(s):
        for f in W:
            t = inv(s,f)
            if mass(t) > mass(s):
                return t
        return None
    count = 0
    for start in range(1, full):
        todo = deque([(start,0)])
        seen = {start}
        while todo:
            S, h = todo.popleft()
            if increase(S) is not None:
                assert h <= n-2
                count += 1
                break
            for f in table:
                S1 = inv(S,f)
                assert mass(S1)==mass(S)
                if S1 not in seen:
                    seen.add(S1)
                    todo.append((S1,h+1))
        else:
            raise AssertionError((table,start,mu))
    return count


def main():
    rng=Random(261129)
    for p,q in ((2,3),(3,3),(3,4),(4,5)):
        n=p+q
        a=tuple((i+1)%p for i in range(p))+tuple(p+(j+1)%q for j in range(q))
        count=subsets=0
        while count < 40:
            table=[a]+[[rng.randrange(n) for _ in range(n)] for _ in range(3)]
            if not strong(table) or cost(table,[1]*len(table)) is None:
                continue
            mu=weights(table,p)
            subsets += verify(table,p,mu)
            count += 1
        print("cycle lengths",p,q,"tables",count,"proper starting subsets",subsets)


if __name__=='__main__':
    main()
