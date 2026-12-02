"""Compare the entire cumulative graph at each stated depth with raw pair BFS."""
from collections import deque
from itertools import combinations


def audit(r):
    d = (r-1)//2
    rows = (tuple((x+1)%r for x in range(r)), (*range(r-1), 0))
    queue = deque([(0, d)])
    dist = {(0, d): 0}
    while queue:
        p = queue.popleft()
        for row in rows:
            q = tuple(sorted((row[p[0]],row[p[1]])))
            if q not in dist:
                dist[q] = dist[p]+1
                queue.append(q)
    assert min(cost for (x,y),cost in dist.items() if x == y) == r*d
    for j in range(d):
        bound = (j+1)*r-1
        expected = {(x,y) for x,y in combinations(range(r),2)
                    if min(y-x,r+x-y) >= d-j}
        assert {p for p,cost in dist.items() if cost <= bound} == expected
    return d


if __name__ == '__main__':
    print("Full cumulative pair graphs verified:", sum(audit(r) for r in range(5,102,2)),
          "windows for odd orders 5 through 101")
