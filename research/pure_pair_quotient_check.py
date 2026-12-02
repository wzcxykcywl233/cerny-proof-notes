"""Replay two occupied groups on a directed block graph and audit pure pair orbits."""
from collections import Counter, deque
from itertools import combinations, product
from random import Random


def path(start, goal, moves):
    todo = deque([start])
    parent = {start: None}
    while todo:
        x = todo.popleft()
        if goal(x):
            word = []
            while parent[x] is not None:
                x, a = parent[x]
                word.append(a)
            return word[::-1]
        for a,y in moves(x):
            if y not in parent:
                parent[y] = (x,a)
                todo.append(y)
    raise AssertionError('target unreachable')


def model(sizes, common, rng):
    blocks = []
    r = 0
    for n in sizes:
        blocks.append(tuple(range(r,r+n)))
        r += n
    home = {x:i for i,B in enumerate(blocks) for x in B}
    rows = []
    for i,B in enumerate(blocks[:1] if common else blocks):
        for j in range(1,len(B)):
            p = list(range(r))
            for b,C in enumerate(blocks):
                if common or b==i:
                    p[C[j-1]],p[C[j]] = C[j],C[j-1]
                else:
                    for x,y in zip(C,rng.sample(C,len(C))):
                        p[x] = y
            rows.append(p)
    pure = list(range(len(rows)))
    # Bidirected tree with cut vertices. Some gates transport their whole block.
    edges = []
    for i in range(1,len(blocks)):
        parent = (i-1)//2
        edges.extend(((parent,i),(i,parent)))
    gates = {}
    for i,j in edges:
        A,B = blocks[i],blocks[j]
        cap = min(len(A),len(B))
        width = max(1,cap//2) if not gates else rng.choice((1,cap,max(1,cap//2)))
        p = list(range(r))
        if not common:
            for C in blocks:
                for x,y in zip(C,rng.sample(C,len(C))):
                    p[x] = y
        source = A[:width] if common else rng.sample(A,width)
        dest = B[:width] if common else rng.sample(B,width)
        for x,y in zip(source,dest):
            p[x] = p[y]
        gates[i,j] = len(rows)
        rows.append(p)
    # Adding one row collapses two different labels in the distinguished first block.
    extra = list(range(r))
    extra[1] = 0
    rows.append(extra)
    return blocks, home, rows, pure, gates


def pair_orbit(p, rows, alphabet):
    todo = deque([p])
    dist = {p:0}
    while todo:
        x,y = todo.popleft()
        for a in alphabet:
            nxt = tuple(sorted((rows[a][x], rows[a][y])))
            if nxt not in dist:
                dist[nxt] = dist[x,y]+1
                todo.append(nxt)
    return dist


def audit_orbits(blocks, rows, pure):
    for U,V in combinations(blocks,2):
        remaining = set(product(U,V))
        sizes = []
        while remaining:
            source = min(remaining)
            dist = pair_orbit(source,rows,pure)
            assert set(dist) <= remaining
            assert max(dist.values()) <= 24*max(len(U),len(V))+1
            sizes.append(len(dist))
            remaining -= set(dist)
        n = len(U)
        assert sizes == [n*len(V)] or (n==len(V) and sorted(sizes)==[n,n*(n-1)])


def fork(blocks, home, rows, pure, gates, targets, two):
    i,j = next(iter(gates))
    a = gates[i,j]
    positions = [set(rows[a][x] for x in blocks[i] if home[rows[a][x]]==b) for b in (i,j)]
    assert all(positions)
    big = max(range(2),key=lambda t:len(positions[t]))
    groups = [set(sorted(g)[:2 if two and t==big else 1]) for t,g in enumerate(positions)]
    starting = [next(x for x in blocks[i] if rows[a][x]==y) for g in groups for y in g]
    assert all(len(g)==(2 if two and t==big else 1) for t,g in enumerate(groups))
    word = [a]
    flow = Counter()
    for start, target in zip((i,j),targets):
        route = path(start, lambda x:x==target,
                     lambda x: [(edge,edge[1]) for edge in gates if edge[0]==x])
        flow.update(route)
    # Remove the possibility of circulations by stopping once both targets are reached.
    limit = sum(flow[e]*len(blocks[e[0]]) for e in flow)
    assert limit <= 2*len(home)
    def move(a):
        word.append(a)
        for t,g in enumerate(groups):
            groups[t] = {rows[a][x] for x in g}
    while True:
        loc = {home[next(iter(g))]:t for t,g in enumerate(groups)}
        if set(loc) == set(targets):
            break
        u,v = next(e for e in flow if flow[e] and e[0] in loc and e[1] not in loc)
        t = loc[u]
        gate = gates[u,v]
        source = {x for x in blocks[u] if home[rows[gate][x]]==v}
        for _ in range(2):
            points = groups[t] & set(blocks[u])
            if not points:
                break
            count = min(len(points),len(source))
            pick = tuple(sorted(points)[:count])
            align = path(pick, lambda pair:set(pair)<=source,
                         lambda pair: [(b,tuple(sorted(rows[b][x] for x in pair))) for b in pure])
            for b in align:
                move(b)
            move(gate)
        assert all(home[x]==v for x in groups[t])
        flow[u,v] -= 1
    image = starting[:]
    for a in word:
        image = [rows[a][x] for x in image]
    assert set(image) == set.union(*groups)
    assert len(word) <= 1+2*limit
    if two:
        assert len(starting) == len(set(starting)) == 3
        assert sorted(map(len,groups)) in ([1,1],[1,2])
        if len(set(image)) < 3:
            assert sorted(map(len,groups)) == [1,1]  # A tracked pair already met.
    return len(word)


def test_core_exit():
    """The core controls preserve label distinctions. Globally a reset needs an excursion."""
    blocks, home, core_rows, pure, gates = model([3]*4, True, Random(3412))
    t = len(home)
    # Remove the internal extra row which would already merge two distinct labels.
    for d in (1,5,17):
        n = t+d
        stack = list(range(t,n))
        rows = [p+stack for p in core_rows[:-1]]
        enter = list(range(t))+[0]*d
        leave = list(range(n))
        leave[0] = t
        shift = list(range(t))+stack[1:]+[1]
        rows.extend((enter,leave,shift))
        # One label changes on the last outsider only. Until that first change
        # the core positions and outside labels follow a common permutation, if
        # the lifted pure rows also send outside points back into the core.
        for a,p in enumerate(core_rows[:-1]):
            rows[a][t:] = [p[0]]*d
        base_pair = (0,1)
        def pair_moves(x):
            for a,p in enumerate(rows):
                yield a,tuple(sorted(p[z] for z in x))
        # Use the exhibited excursion and a real, label-preserving core route.
        witness = [len(rows)-2]+[len(rows)-1]*d+[len(rows)-3]
        p = base_pair
        for a in witness:
            p = tuple(sorted(rows[a][z] for z in p))
        assert p[0] == p[1]
        assert len(witness)-1 == d+1
        # Verify that every same-block witness needs to reach the outside, and
        # that short-pair routing can be restarted on the actual surviving set.
        S = set(range(n))
        S = {enter[x] for x in S}
        price = 1
        while len(S)>1:
            x,y = sorted(S)[:2]
            w = path((x,y),lambda v:v[0]==v[1],pair_moves)
            rank = len(S)
            for a in w:
                S = {rows[a][z] for z in S}
            S = {enter[z] for z in S}
            price += len(w)+1
            assert len(S)<rank and max(S)<t
        core_alphabet = range(len(rows)-3)
        assert all(x!=y for x,y in pair_orbit(base_pair,rows,core_alphabet))
        assert price <= 1+(t-1)*(36*t+n+1)
        print('Core size',t,'outside states',d,'actual route length',price)


def test_absorbing_outside():
    for n in (3,4,6):
        blocks,home,controls,_,_ = model([n]*n,True,Random(3413))
        t = n*n
        r = t+n
        outside = list(range(t,r))
        core = [p+outside for p in controls[:-1]]
        outlet = list(range(r))
        outlet[0] = t
        advance = list(range(t))+outside[1:]+[r-1]
        rows = core+[outlet,advance]
        assert all(a[r-1]==r-1 for a in rows)
        inside = set(home)
        actual = set(range(r))
        def merge(pair,alphabet):
            def pairs(state):
                return [(a,tuple(sorted(p[z] for z in state))) for a,p in enumerate(alphabet)]
            return path(pair,lambda q:q[0]==q[1],pairs)
        def apply(points,word,alphabet):
            for a in word:
                points = {alphabet[a][x] for x in points}
            return points
        while len(inside)>n:
            source = next((x,y) for x,y in combinations(sorted(inside),2) if x%n==y%n)
            w = merge(source,core)
            assert len(w)<=14*t
            inside = apply(inside,w,core)
            actual = apply(actual,w,core)
        assert len(actual)<=2*n and r-1 in actual
        cut = len(actual)
        E = n*t+n*(n-1)//2
        while len(actual)>1:
            source = tuple(sorted(actual)[:2])
            w = merge(source,rows)
            assert len(w)<=E+36*t+1
            actual = apply(actual,w,rows)
        assert actual=={r-1}
        print('Non-enterable core',t,'outside',n,'post-prefix rank',cut)


if __name__ == '__main__':
    test_absorbing_outside()
    test_core_exit()
    rng = Random(3402)
    count = 0
    for sizes,common in [([3]*6,True),([4]*7,False),([3,5,4,3,2,6,4],False),([2]*6,True)]:
        blocks,home,rows,pure,gates = model(sizes,common,rng)
        audit_orbits(blocks,rows,pure)
        for targets in combinations(range(len(sizes)),2):
            fork(blocks,home,rows,pure,gates,targets,
                 two=len(set(sizes))==1 and sizes[0]>=3)
            count += 1
        # Independent distances from all pairs to the first collision.
        rev = {}
        for x,y in combinations(range(len(home)),2):
            for row in rows:
                q = tuple(sorted((row[x],row[y])))
                rev.setdefault(q,[]).append((x,y))
        dist = {(x,x):0 for x in home}
        todo = deque(dist)
        while todo:
            q = todo.popleft()
            for p in rev.get(q,()):
                if p not in dist:
                    dist[p] = dist[q]+1
                    todo.append(p)
        assert len(dist)==len(home)*(len(home)+1)//2
        print('articulation graph',sizes,'common controls',common,'maximum pair distance',max(dist.values()))
    print('Actual group transports to distinct target pairs replayed:',count)
