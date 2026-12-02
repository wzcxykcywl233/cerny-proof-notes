"""Independent power-automaton distances, and explicit interval schedules."""
from collections import deque
from heapq import heappop, heappush
from itertools import combinations


def edges(mask, n, ports):
    full = (1 << n) - 1
    yield ((mask << 1) & full) | (mask >> (n - 1)), 0
    for z in ports:
        if mask & (1 << z):
            yield (mask ^ (1 << z)) | (1 << ((z + 1) % n)), 1
        else:
            yield mask, 1


def rank_size(x):
    return bin(x).count("1")


def reverse_distances(n, ports, prices, r):
    """Multi-source Dijkstra on the original full subset graph."""
    stop = 1 << n
    incoming = [[] for _ in range(stop)]
    for x in range(1, stop):
        for y, i in edges(x,n,ports):
            incoming[y].append((x, prices[i]))
    d = [10**10] * stop
    heap = []
    for x in range(1, stop):
        if rank_size(x) <= r:
            d[x] = 0
            heappush(heap, (0,x))
    while heap:
        length, x = heappop(heap)
        if length != d[x]:
            continue
        for y, price in incoming[x]:
            if length+price < d[y]:
                d[y] = length+price
                heappush(heap, (d[y],y))
    return d


def schedule(n, ports, groups):
    finish, events = 0, []
    for s, span in groups:
        clock = 0
        for i in range(span):
            source = (s+i) % n
            while (source+clock) % n not in ports:
                clock += 1
            events.append((clock,s,i,(source+clock) % n))
            finish = max(finish,clock)
    return finish, sorted(events)


def cuts(points, count, n):
    total = len(points)
    for starts in combinations(range(total), count):
        arcs = []
        for i, first in enumerate(starts):
            last = (starts[(i+1) % count]-1) % total
            arcs.append((points[first],(points[last]-points[first]) % n))
        yield arcs


def optimum(n, ports, prices, x, r):
    pts = [i for i in range(n) if x & (1 << i)]
    best, word = float("inf"), []
    for partition in cuts(pts,r,n):
        a, ops = schedule(n,ports,partition)
        score = a*prices[0]+len(ops)*prices[1]
        if score >= best:
            continue
        best, word, prev = score, [], 0
        for clock,_,_,port in ops:
            word.extend([-1]*(clock-prev))
            word.append(port)
            prev = clock
    y = x
    for letter in word:
        if letter == -1:
            y = next(edges(y,n,ports))[0]
        elif y & (1 << letter):
            y = (y ^ (1 << letter)) | (1 << ((letter+1) % n))
    assert rank_size(y) == r
    return best


def test_general(n):
    checked = 0
    for mask in range(1,1 << n):
        ports = {i for i in range(n) if mask & (1 << i)}
        for costs in ((1,1),(2,3)):
            for r in range(1,n+1):
                d = reverse_distances(n,ports,costs,r)
                for x in range(1,1 << n):
                    if rank_size(x) >= r:
                        assert optimum(n,ports,costs,x,r) == d[x]
                        checked += 1
    print("multiport n=%d configurations/ranks/prices=%d" % (n,checked))


def closed(n,r):
    if r == n:
        return 0
    size = (n+r-1)//r
    longest = n-(size-1)*r
    return n-r+(size-2)*(n-1)+(longest-1)*size


def test_classic(n):
    full = (1<<n)-1
    outgoing = lambda x: edges(x,n,{n-1})
    q, d = deque([full]), {full:0}
    while q:
        x = q.popleft()
        for y,_ in outgoing(x):
            if y not in d:
                d[y] = d[x]+1
                q.append(y)
    tails = reverse_distances(n,{n-1},(1,1),1)
    front = [min(t for x,t in d.items() if rank_size(x)==r) for r in range(1,n+1)]
    assert front == [closed(n,r) for r in range(1,n+1)]
    count = 0
    for x,t in d.items():
        r = rank_size(x)
        if r < n and t == front[r-1]:
            expected = (n-1)**2+n-r-(n+r-1)//r+1
            assert t+tails[x] == expected
            count += 1
    print("classic n=%d all earliest endpoints=%d" % (n,count))


if __name__ == "__main__":
    import sys
    exhaustive = "--all" in sys.argv
    for n in range(2,8 if exhaustive else 6):
        test_general(n)
    for n in range(2,19 if exhaustive else 13):
        test_classic(n)
    assert closed(25,5) == 112

