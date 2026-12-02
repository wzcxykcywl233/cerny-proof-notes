"""Two-budget cut frontiers for a priced circle with interval folds.
Prices are original input costs. A fold (z,d) sends z,...,z+d to z+d.
The polynomial algorithm prices single trajectories and consecutive groups.
Independent subset Dijkstra is used only in the verification.
"""
import heapq
import random
from itertools import combinations
from math import inf


def trimmed(n, maximal):
    """Minimum known price for each nontrivial subinterval of a listed fold."""
    actions = {}
    for (z, span), price in maximal.items():
        assert 0 < span < n and price > 0
        for i in range(span):
            for j in range(i + 1, span + 1):
                edge = ((z + i) % n, j - i)
                actions[edge] = min(actions.get(edge, inf), price)
    return actions


def nondominated(items):
    frontier = []
    best = inf
    for pre, total in sorted(set(items)):
        if total < best:
            frontier.append((pre, total))
            best = total
    return frontier


def curve(n, start, alpha, folds):
    """For each r>=1 list nondominated (prefix, total) for a cut of rank <=r."""
    assert start and folds and alpha > 0
    assert all(folds.get(((z+i) % n, j-i), inf) <= price
               for (z, d), price in folds.items() for i in range(d) for j in range(i+1,d+1))
    k = len(start)
    bids = [set() for _ in range(k + 1)]
    for s in start:
        pos = sorted((x-s) % n for x in start)
        D = pos[-1]
        # Complete a single trajectory after the cut. A wait of n rotations
        # changes neither its position nor its currently available ports.
        after = [[inf] * n for _ in range(D + 1)]
        after[D] = [0] * n
        for j in range(D - 1, -1, -1):
            for phase in range(n):
                for skip in range(n):
                    h = (phase + skip) % n
                    for d in range(1, D-j+1):
                        price = folds.get(((s+j+h) % n, d))
                        if price is not None:
                            after[j][phase] = min(after[j][phase], alpha*skip+price+after[j+d][h])
        # before[u][v] excludes the common cost of rotations up to the cut.
        before = [[inf]*(D+1) for _ in range(D+1)]
        for z in range(D+1):
            before[z][z] = 0
        for H in range((D+1)*(n-1)+1):
            for i in range(D):
                for d in range(1, D-i+1):
                    price = folds.get(((s+i+H) % n, d))
                    if price is None:
                        continue
                    for u in range(i+1):
                        before[u][i+d] = min(before[u][i+d], before[u][i]+price)
            # least cost to collect the suffix pos[i:] in exactly g groups
            aux = [[inf]*(k+1) for _ in range(k+1)]
            aux[k][0] = 0
            for i in range(k-1,-1,-1):
                for m in range(i,k):
                    span_cost = before[pos[i]][pos[m]]
                    if span_cost < inf:
                        for g in range(k-m):
                            aux[i][g+1] = min(aux[i][g+1], span_cost+aux[m+1][g])
            for last in range(k):
                for g in range(k-last):
                    aux_price = aux[last+1][g]
                    if aux_price == inf:
                        continue
                    for j in range(pos[last], D+1):
                        pre = alpha*H + before[0][j] + aux_price
                        if pre < inf:
                            bids[g+1].add((pre, pre+after[j][H % n]))
    all_bids = set()
    result = {}
    for r in range(1,k+1):
        all_bids.update(bids[r])
        result[r] = nondominated(all_bids)
    return result


def physical(n, start, alpha, folds):
    full = (1 << n)-1
    fw = [[] for _ in range(full+1)]
    bw = [[] for _ in range(full+1)]
    rows = [([(i+1) % n for i in range(n)], alpha)]
    for (z,d),price in folds.items():
        rows.append(([(z+d) % n if (i-z) % n <= d else i for i in range(n)],price))
    for row, price in rows:
        moved = [0]*(full+1)
        for mask in range(1,full+1):
            v = mask & -mask
            nxt = moved[mask-v] | (1 << row[v.bit_length()-1])
            moved[mask] = nxt
            fw[mask].append((nxt,price))
            bw[nxt].append((mask,price))
    def dist(graph, sources):
        ds = [inf]*(full+1)
        queue = []
        for x in sources:
            ds[x]=0
            heapq.heappush(queue,(0,x))
        while queue:
            d,x = heapq.heappop(queue)
            if d != ds[x]:
                continue
            for y,p in graph[x]:
                if d+p<ds[y]:
                    ds[y]=d+p
                    heapq.heappush(queue,(d+p,y))
        return ds
    pre = dist(fw,[sum(1 << s for s in start)])
    tail = dist(bw,[1 << i for i in range(n)])
    return {r:nondominated((pre[m],pre[m]+tail[m]) for m in range(1,full+1)
                          if pre[m]<inf and bin(m).count("1")<=r) for r in range(1,len(start)+1)}


if __name__ == "__main__":
    rng = random.Random(50401)
    runs = 0
    best = (0, None)
    for n in range(3,9):
        for run in range(12):
            alpha = rng.randint(1,4)
            maximal = {(rng.randrange(n),rng.randint(1,min(4,n-1))):rng.randint(1,9)
                       for _ in range(rng.randint(1,5))}
            actions = trimmed(n,maximal)
            for start in (list(range(n)),sorted(rng.sample(range(n),rng.randint(2,n)))):
                result = curve(n,start,alpha,actions)
                other = physical(n,start,alpha,actions)
                assert result==other,(n,start,alpha,maximal,result,other)
                runs+=1
                for r,front in result.items():
                    if len(front)>best[0] and max(d for z,d in maximal)>=2:
                        best = len(front),(n,start,alpha,maximal,r,front)
    print(runs,"raw tables and start configurations agree",best)
