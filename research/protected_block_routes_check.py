"""Check the one-protected-block theorem directly on simultaneous multi-source transitions."""
from collections import defaultdict, deque
from itertools import combinations
from random import Random

from pure_pair_quotient_check import path


def image(S, w, rows):
    for a in w:
        S = {rows[a][x] for x in S}
    return S


def example(k, n, d, singular, seed):
    rng = Random(seed)
    t = k*n
    r = t+d
    blocks = [tuple(range(i*n,(i+1)*n)) for i in range(k)]
    root = set(blocks[0])
    rows = []
    controls = defaultdict(list)
    gates = {}
    def scatter():
        f = [0]*r
        for i,B in enumerate(blocks):
            targets = blocks[(i+1)%k]
            for x in B:
                f[x] = rng.choice(targets)
        for x in range(t,r):
            f[x] = min(x+1,r-1)
        return f
    for i,D in enumerate(blocks):
        for p,P in enumerate(blocks):
            if i==p:
                continue
            for j in range(n-1):
                f = scatter()
                for B in (D,P):
                    for x in B:
                        f[x] = x
                    f[B[j]],f[B[j+1]] = B[j+1],B[j]
                controls[i,p].append(len(rows))
                rows.append(f)
            # The protected graph is a bidirected tree with cut vertices.
            others = [h for h in range(k) if h!=i and (h==(i-1)//2 or i==(h-1)//2)]
            for h in others:
                f = scatter()
                for x in P:
                    f[x] = x
                if singular:
                    f[P[-1]] = P[0]
                for z,x in enumerate(D):
                    f[x] = blocks[h if z==0 else (h+1)%k][z]
                gates[i,h,p] = len(rows)
                rows.append(f)
    for f in rows:
        assert sum(any(f[x]//n!=i for x in B) for i,B in enumerate(blocks)) >= k-2
    # The last external state never enters the core. Every particle can exit
    # through state zero and reach that absorbing state.
    f = list(range(r))
    f[0] = t
    rows.append(f)

    # Construct the actual preprocessing word. Every chosen row keeps the root.
    safe = [a for a,f in enumerate(rows) if all(f[x] in root for x in root)]
    S = set(range(t))
    A = set(range(r))
    prelen = 0
    while not S<=root:
        x = min(S-root)
        w = path(x,root.__contains__,lambda x:[(a,rows[a][x]) for a in safe])
        assert len(w)<=t-n
        before = S.copy()
        S,A = image(S,w,rows),image(A,w,rows)
        assert len(S-root)<len(before-root)
        prelen += len(w)
    assert prelen <= (t-n)**2 and len(A)<=d+n and r-1 in A

    rev = defaultdict(list)
    pairs = list(combinations(range(r),2))
    for x,y in pairs:
        for f in rows:
            rev[tuple(sorted((f[x],f[y])))].append((x,y))
    dist = {(x,x):0 for x in range(r)}
    todo = deque(dist)
    while todo:
        p = todo.popleft()
        for q in rev[p]:
            if q not in dist:
                dist[q] = dist[p]+1
                todo.append(q)
    F = d*t+d*(d-1)//2
    assert all(dist[p]<=F+32*t+2 for p in pairs)
    cutrank = len(A)
    while len(A)>1:
        x,y = sorted(A)[:2]
        w = []
        while x!=y:
            a = next(a for a,f in enumerate(rows)
                     if dist[tuple(sorted((f[x],f[y])))]==dist[x,y]-1)
            w.append(a)
            x,y = sorted((rows[a][x],rows[a][y]))
        A = image(A,w,rows)
    assert A=={r-1}

    for i,j in combinations(range(k),2):
        letters = controls[i,j]+controls[j,i]
        remaining = {(x,y) for x in blocks[i] for y in blocks[j]}
        orbits = []
        while remaining:
            pair = min(remaining)
            seen = {pair}
            queue = deque([pair])
            while queue:
                x,y = queue.popleft()
                for a in letters:
                    q = (rows[a][x],rows[a][y])
                    if q not in seen:
                        seen.add(q)
                        queue.append(q)
            assert seen <= remaining
            remaining -= seen
            orbits.append(seen)
        assert sorted(map(len,orbits))==[n,n*(n-1)]
        assert any(all(dist[p]<=14*t for p in orbit) for orbit in orbits)
    return r, cutrank, max(dist.values())


if __name__ == '__main__':
    for p in ((4,3,2,False,82),(5,4,3,False,94),(6,3,4,True,97)):
        print('states, rank after keeping one block, maximum pair distance:',example(*p))
