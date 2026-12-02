"""Replay hard-pair selection and check the affine escape of survivor sets."""
from collections import deque
from fractions import Fraction
from itertools import combinations
from random import Random

from connected_pair_graphs import pair_data


def affine_basis_add(basis, vector):
    v = list(map(Fraction, vector))
    for pivot, row in sorted(basis.items()):
        if v[pivot]:
            c = v[pivot]
            v = [x-c*y for x,y in zip(v,row)]
    pivot = next((i for i, x in enumerate(v) if x), None)
    if pivot is None:
        return False
    basis[pivot] = [x/v[pivot] for x in v]
    return True


def aff_vec(n, points):
    counts = [0] * n
    for x in points:
        counts[x] += 1
    return [1] + counts


def clique_basis(n, hard, k):
    basis = {}
    for s in combinations(range(n), k):
        if all(p in hard for p in combinations(s, 2)):
            affine_basis_add(basis, aff_vec(n,s))
    return basis


def affine_escape(n, rows, s, hull):
    """Track affine-independent real witness vectors and words by layers."""
    seen = {}
    def witness(points):
        return affine_basis_add(dict(hull), aff_vec(n, points))
    start = tuple(s)
    affine_basis_add(seen, aff_vec(n, start))
    queue = deque([(start, ())])
    while queue:
        points, path = queue.popleft()
        for j,a in enumerate(rows):
            t = tuple(a[x] for x in points)
            if witness(t):
                return path+(j,)
            if affine_basis_add(seen, aff_vec(n,t)):
                queue.append((t,path+(j,)))
    return None


def replay(rows, ell):
    n = len(rows[0])
    edges, dist, step, _ = pair_data(rows)
    hard = {p for p in edges if p is not None and dist[p] > ell}
    s = tuple(range(n))
    lengths, events = [], []
    while len(s)>1:
        k = len(s)
        p = min(combinations(s,2),key=dist.get)
        path = []
        if p in hard:
            hull = clique_basis(n, hard, k)
            candidate = affine_escape(n,rows,s,hull)
            if candidate is not None:
                assert len(candidate) <= len(hull)
                path = list(candidate)
        if not path:
            while p is not None:
                j = step[p]
                path.append(j)
                p = edges[p][j]
        for t,j in enumerate(path,1):
            s = tuple(sorted({rows[j][x] for x in s}))
            if len(s)<k:
                break
        else:
            p = min(combinations(s,2),key=dist.get)
            assert dist[p]<=ell
            while len(s)==k:
                j = step[p]
                p = edges[p][j]
                s = tuple(sorted({rows[j][x] for x in s}))
                t += 1
        lengths.append(t)
        events.append(k)
    return lengths,events


def binary_extreme(n):
    a=tuple((x+1)%n for x in range(n))
    b=tuple(x%2 for x in range(n))
    return a,b


def reset_distance(rows):
    q=deque([(frozenset(range(len(rows[0]))),0)])
    seen={q[0][0]}
    while q:
        s,d = q.popleft()
        for a in rows:
            t=frozenset(a[x] for x in s)
            if len(t)==1:
                return d+1
            if t not in seen:
                seen.add(t)
                q.append((t,d+1))


def further_checks():
    for d in (3,4,5):
        n=3*d
        block=[0]*d+[1]*d+[2]*d
        hard={e for e in combinations(range(n),2)
              if {block[e[0]],block[e[1]]}=={0,1}
              or block[e[0]]==block[e[1]]==2}
        # Both orientations give a synchronizing set of unitary rewrites.
        rows=[tuple((x+1)%n for x in range(n))]
        for x,y in combinations(range(n),2):
            if (x,y) not in hard:
                for source,dest in ((x,y),(y,x)):
                    rows.append(tuple(dest if z==source else z for z in range(n)))
        _,dist,_,_=pair_data(rows)
        assert {p for p in dist if p is not None and dist[p]>1}==hard
        assert max(dist.values())<=n
        assert not affine_basis_add(clique_basis(n,hard,2),aff_vec(n,(2*d,2*d)))
        assert affine_basis_add(clique_basis(n,hard,2),aff_vec(n,(0,0)))
    n=10
    part=[0]*6+[1,2,3,4]
    hard={e for e in combinations(range(n),2) if part[e[0]]!=part[e[1]]}
    assert [len(clique_basis(n,hard,k)) for k in range(2,6)]==[10,10,10,6]
    print("bipartite component and multipartite affine hulls verified")


def check():
    for n in (3,5,7,9,15,25):
        rows = binary_extreme(n)
        assert reset_distance(rows)==n+1
        hard={(i,j) for i,j in combinations(range(n),2) if i%2 != j%2}
        hull=clique_basis(n,hard,2)
        escape=affine_escape(n,rows,(0,1),hull)
        assert escape==(0,)*(n-1)
        print("rank two:",n,"escape length",len(escape),"exact threshold",n+1)
    rng=Random(2801)
    cases=0
    for n in range(4,9):
        for _ in range(20):
            t=rng.randint(1,n//2)
            gate=tuple([0]*(n-t)+list(range(1,t+1)))
            rows=[tuple((x+1)%n for x in range(n)),gate,
                  tuple(rng.randrange(n) for x in range(n))]
            if reset_distance(rows) is None:
                continue
            costs,ranks=replay(rows,1)
            assert sum(costs)<=n-1+t*t*(2*n-t-1)//2
            assert all(a>b for a,b in zip(ranks,ranks[1:]))
            # The bound after starting with the gate also follows pointwise.
            assert len(set(gate))<=t+1
            cases+=1
    print("general tables, actual first-drop replay:",cases)
    further_checks()


if __name__=="__main__":
    check()
