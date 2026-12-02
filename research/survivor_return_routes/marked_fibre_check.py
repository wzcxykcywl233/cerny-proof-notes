"""Independent minimum number of return letters, with free positive permutation moves."""
from collections import deque
from itertools import product
from random import Random
from math import isqrt


def shortest(row, j, perms):
    p = len(row)
    image = set(row)
    starts = {(j, z) for z in image}
    distances = {pair: 0 for pair in starts}
    queue = deque(starts)
    while queue:
        x, y = queue.popleft()
        depth = distances[x, y]
        if x == y:
            return depth
        for perm in perms:
            pair = perm[x], perm[y]
            if distances.get(pair, p*p+1) > depth:
                distances[pair] = depth
                queue.appendleft(pair)
        pair = row[x], row[y]
        if distances.get(pair, p*p+1) > depth+1:
            distances[pair] = depth+1
            queue.append(pair)
    raise AssertionError("no partner")


def recurrence(p, missing):
    b, steps = 1, 0
    while b <= missing:
        b = (p*b+p-b-1)//(p-b)
        steps += 1
    return steps


def check(p, all_rows, count=300):
    rng = Random(p)
    points = list(range(p))
    cycle = points[1:] + points[:1]
    other = points[:]
    rng.shuffle(other)
    worst, tests = 0, 0
    rows = (product(points, repeat=p) if all_rows else
            (tuple(rng.choice(points) for _ in points) for _ in range(count)))
    for row in rows:
        image = set(row)
        m = p-len(image)
        cap = recurrence(p,m)
        assert cap <= min(m, 2*(isqrt(p-1)+1))
        for j in set(points)-image:
            for generators in ([cycle],[cycle,other]):
                value = shortest(row,j,generators)
                assert value <= cap
                worst, tests = max(worst,value), tests+1
    print("p=%d rows=%s marked tests=%d worst=%d" %
          (p,"all" if all_rows else count, tests, worst))


if __name__ == "__main__":
    import sys
    for p in range(2,7 if "--all" in sys.argv else 6):
        check(p,True)
    for p in (8,12,20):
        check(p,False)
    for k in range(1,8):
        p = 2**k
        double = [(2*i)%p for i in range(p)]
        rotate = [(i+1)%p for i in range(p)]
        assert shortest(double,1,[rotate]) == k
    print("doubling examples checked through p=128")
