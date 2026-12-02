"""Audit weighted first drops, their Frankl--Pin subsequences, and raw-word replay."""
from heapq import heappop, heappush
from itertools import combinations
from math import comb
from random import Random


def build(seed, parity):
    rng = Random(seed)
    charts = [(0,1,2,3,4),(1,2,3,4,5,6),(0,1,5,6)]
    n = 9
    rows = [tuple((x+1)%n for x in range(n))]
    edges = [[] for _ in charts]
    for i,T in enumerate(charts):
        for j,U in enumerate(charts):
            for _ in range(2):
                price = rng.randrange(1,3+i)
                f = [rng.randrange(n) for x in range(n)]
                for x in T:
                    pool = [y for y in U if not parity or x%2==y%2]
                    f[(x+price-1)%n] = rng.choice(pool)
                word = (0,)*(price-1)+(len(rows),)
                rows.append(tuple(f))
                edges[i].append((j,word))
    return rows,charts,edges


def run(S,w,rows):
    for a in w:
        S = frozenset(rows[a][x] for x in S)
    return S


def first_drop(i,S,rows,charts,edges):
    rank = len(S)
    root = (i,tuple(sorted(S)))
    heap = [(0,root)]
    dist = {root:0}
    parent = {}
    while heap:
        cost,key = heappop(heap)
        if cost!=dist[key]:
            continue
        j,U = key
        if len(U)<rank:
            trace = []
            while key!=root:
                key,w = parent[key]
                trace.append((key,w))
            return cost,trace[::-1],(j,U)
        for h,w in edges[j]:
            V = tuple(sorted(run(U,w,rows)))
            assert set(V)<=set(charts[h])
            nxt = (h,V)
            if cost+len(w)<dist.get(nxt,float('inf')):
                dist[nxt] = cost+len(w)
                parent[nxt] = (key,w)
                heappush(heap,(dist[nxt],nxt))
    return None


def audit(seed, parity):
    rows,charts,edges = build(seed,parity)
    L = [max(len(w) for _,w in e) for e in edges]
    minimum = 2 if parity else 1
    count = 0
    for i,T in enumerate(charts):
        for k in range(minimum+1,len(T)+1):
            for S in combinations(T,k):
                result = first_drop(i,S,rows,charts,edges)
                assert result is not None
                cost,trace,last = result
                cap = [comb(len(U)-k+2,2) if len(U)>=k else 0 for U in charts]
                assert cost<=sum(x*y for x,y in zip(L,cap))
                endword = ()
                hits = [[] for _ in charts]
                for (j,U),w in reversed(trace):
                    endword = w+endword
                    pair = next(p for p in combinations(U,2) if len(run(p,endword,rows))==1)
                    assert all(not set(P)<=set(U) for P in hits[j])
                    hits[j].append(pair)
                assert all(len(h)<=b for h,b in zip(hits,cap))
                assert len(run(S,endword,rows))<k
                count += 1
        chart,S = i,T
        paid = 0
        while len(S)>minimum:
            cost,_,(chart,S) = first_drop(chart,S,rows,charts,edges)
            paid += cost
        assert len(S)==minimum
        assert paid<=sum(L[j]*comb(len(C)-minimum+2,3) for j,C in enumerate(charts))
    return count


if __name__ == '__main__':
    count = sum(audit(seed,parity) for seed in range(6) for parity in (False,True))
    print("Audited",count,"weighted first-drop paths across three overlapping sets.")
