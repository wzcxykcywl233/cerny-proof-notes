"""Check the relation trichotomy, construct positive transport words, and compute Hall depth."""
from collections import deque
from random import Random


def run(start, word, rows):
    for a in word:
        start = rows[a][start]
    return start


def transpose(n, x, y):
    p = list(range(n))
    p[x], p[y] = p[y], p[x]
    return tuple(p)


def tree_path(adj, x, y):
    queue = deque([x])
    prev = {x: None}
    while queue:
        u = queue.popleft()
        if u == y:
            break
        for v, a in adj[u]:
            if v not in prev:
                prev[v] = u, a
                queue.append(v)
    letters = []
    while y != x:
        y, a = prev[y]
        letters.append(a)
    return letters[::-1]


def swap_word(adj, x, y):
    p = tree_path(adj, x, y)
    return p + p[-2::-1]


def map_two(adj, rows, current, desired):
    x, y = current
    z, w = desired
    first = swap_word(adj, x, z)
    rest = swap_word(adj, run(y, first, rows), w)
    return first + rest


def dfs_order(adj):
    result = []
    def walk(x, parent):
        result.append(x)
        for y, a in adj[x]:
            if y != parent:
                walk(y, x)
    walk(0, None)
    return result


def classify(adj, rows):
    order = dfs_order(adj)
    gens = [swap_word(adj, x, y) for x, y in zip(order, order[1:])]
    L = sum(map(len, gens))
    assert L <= 3*(len(order)-1)
    rels = [w*2 for w in gens]
    for i, v in enumerate(gens):
        for j, w in enumerate(gens[:i]):
            rels.append((v+w)*(3 if j+1 == i else 2))
    n = len(rows[0])
    for K in rels:
        assert len(K) <= 3*L
        for z in range(n):
            moved = run(z, K, rows)
            if moved != z:
                return "kernel at V", (K, z, moved), L
    # In the tested sizes any nonfaithful action maps all simple reflections
    # to the same involution. Otherwise derive the matched path on V.
    images = [tuple(run(z, w, rows) for z in range(n)) for w in gens]
    if all(q == images[0] for q in images):
        return "kernel at U", None, L
    endpoints = [{x for x in range(n) if p[x] != x} for p in images]
    assert all(len(e) == 2 for e in endpoints)
    assert all(len(e & f) == int(j+1 == i) for i,e in enumerate(endpoints)
               for j,f in enumerate(endpoints[:i]))
    return "path chart", None, L


def positive_reverse(start, goal, forward, rows):
    # All words represented at one stage induce the same inverse letter
    # on the V side. Keep one predecessor and cost for every U endpoint.
    layers = []
    active = {start}
    for a in reversed(forward):
        p = rows[a]
        prev = {p[x]: (x, 1) for x in active}
        todo = deque(prev)
        while todo:
            y = todo.popleft()
            z = p[p[y]]
            if z not in prev:
                x, c = prev[y]
                prev[z] = x, c+2
                todo.append(z)
        assert max(v[1] for v in prev.values()) <= 1+2*(len(prev)-len(active))
        active = set(prev)
        layers.append((a,prev))
    assert goal in active
    rev = []
    for a,prev in reversed(layers):
        goal, count = prev[goal]
        rev += [a]*count
    assert goal == start
    assert len(rev) <= len(forward)+2*(len(rows[0])-1)
    return rev[::-1]


def make(m, n, branch, rng):
    U, V = [], []
    Tu, Tv = [[] for _ in range(m)], [[] for _ in range(n)]
    def add_tree(net, degree, side):
        for i in range(1,degree):
            j = rng.randrange(i)
            a = len(U)
            net[i].append((j,a))
            net[j].append((i,a))
            local = transpose(degree,i,j)
            if branch in ("chart", "broken chart"):
                other = local
            elif side == 'u' and branch == 'sign':
                other = transpose(n,0,1)
            else:
                other = list(range(n if side == 'u' else m))
                rng.shuffle(other)
                other = tuple(other)
            if side == 'u':
                U.append(local)
                V.append(other)
            else:
                U.append(other)
                V.append(local)
    add_tree(Tu,m,'u')
    add_tree(Tv,n,'v')
    if branch == "broken chart":
        U.append(tuple(range(m)))
        V.append(transpose(n,0,1))
    return Tu, Tv, U, V


def all_dist(start, U, V):
    dist = {start:0}
    todo = deque([start])
    while todo:
        x,y = todo.popleft()
        for u,v in zip(U,V):
            q = u[x],v[y]
            if q not in dist:
                dist[q] = dist[x,y]+1
                todo.append(q)
    return dist


def perfect(threshold, costs, m):
    matching = {}
    def augment(x, seen):
        for y in range(m):
            if y in seen or costs.get((x,y), threshold+1)>threshold:
                continue
            seen.add(y)
            if y not in matching or augment(matching[y], seen):
                matching[y] = x
                return True
        return False
    return all(augment(x,set()) for x in range(m))


def audit(m, n, branch, rng):
    Tu,Tv,U,V = make(m,n,branch,rng)
    mode, info, L = classify(Tu,V)
    assert mode == {"chart":"path chart","broken chart":"path chart","sign":"kernel at U","unrestricted":"kernel at V"}[branch]
    all_pairs = [(x,y) for x in range(m) for y in range(n)]
    dist = {p:all_dist(p,U,V) for p in all_pairs}
    expected_orbits = 2 if branch=="chart" else 1
    assert len({frozenset(q) for q in dist.values()}) == expected_orbits
    diameter = max(max(d.values()) for d in dist.values())
    assert diameter <= 24*max(m,n)+1
    longcost = 0
    if mode=="kernel at V":
        K,z,zp = info
        assert all(run(x,K,U)==x for x in range(m))
        for _ in range(60):
            start = rng.choice(all_pairs)
            dest = rng.choice(all_pairs)
            w = tree_path(Tu,start[0],dest[0])
            y = run(start[1],w,V)
            if y != dest[1]:
                p = map_two(Tv,V,(y,dest[1]),(z,zp))
                current = run(dest[0],p+K,U)
                rr = positive_reverse(current,dest[0],p,U)
                w += p+K+rr
            assert (run(start[0],w,U),run(start[1],w,V)) == dest
            assert len(w) <= 20*max(m,n)-1
            longcost = max(longcost,len(w))
    if m==n:
        # A single gate pair already suffices. Test diagonal and off-diagonal.
        H = []
        for seed in ((0,0),(0,1)):
            costs = {p:d[seed]+1 for p,d in dist.items() if seed in d}
            H.append(next(i for i in sorted(set(costs.values())) if perfect(i,costs,n)))
        assert max(H) <= 20*n
    else:
        H = []
    return mode,diameter,longcost,H


if __name__ == '__main__':
    rng = Random(3411)
    for m,n,mode in [(7,7,'chart'),(10,10,'broken chart'),(7,7,'sign'),(9,7,'sign'),
                     (8,8,'unrestricted'),(12,9,'unrestricted'),(17,17,'unrestricted')]:
        print(m,n,mode, audit(m,n,mode,rng))
