"""Arbitrary positive port prices. Compare interval dynamic programming with raw Dijkstra."""
from functools import lru_cache
from heapq import heappop, heappush
from itertools import product
from cycle_rank_entry_check import cuts, edges, rank_size
from math import inf


def clock_dp(n, price, rotation):
    @lru_cache(None)
    def arc(start,span):
        costs = [0]*((n-1)**2+1)
        for i in range(span):
            best = inf
            updated = []
            for u,prev in enumerate(costs):
                best = min(best, prev+price[(start+i+u)%n])
                updated.append(best)
            costs = updated
        return costs
    def optimize(x,r):
        pts = [i for i in range(n) if x>>i&1]
        best = inf
        for part in cuts(pts,r,n):
            curves = [arc(a,d) for a,d in part]
            best = min(best,min(rotation*u+sum(values) for u,values in enumerate(zip(*curves))))
        return best
    return optimize


def raw(n,prices,rotation,r):
    full = (1<<n)-1
    rev = [[] for _ in range(full+1)]
    for mask in range(1,full+1):
        rot = ((mask<<1)&full)|(mask>>(n-1))
        rev[rot].append((mask,rotation))
        for port,cost in enumerate(prices):
            if cost<inf and (mask>>port)&1:
                y = (mask^(1<<port))|(1<<((port+1)%n))
                rev[y].append((mask,cost))
    dist = [inf]*(full+1)
    queue = []
    for mask in range(1,full+1):
        if rank_size(mask)<=r:
            dist[mask] = 0
            heappush(queue,(0,mask))
    while queue:
        t,y = heappop(queue)
        if dist[y]!=t:
            continue
        for x,c in rev[y]:
            if t+c < dist[x]:
                dist[x] = t+c
                heappush(queue,(t+c,x))
    return dist


if __name__ == "__main__":
    import sys
    for n in range(2,7 if "--all" in sys.argv else 5):
        tested = 0
        for prices in product((1,5,inf), repeat=n):
            if min(prices)==inf:
                continue
            opt = clock_dp(n,prices,2)
            for r in range(1,n+1):
                dist = raw(n,prices,2,r)
                for x in range(1,1<<n):
                    if rank_size(x)>=r:
                        assert opt(x,r)==dist[x]
                        tested += 1
        print("priced ports n=%d checks=%d" % (n,tested),flush=True)
