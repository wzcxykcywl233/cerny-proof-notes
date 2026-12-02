"""Audit one-letter returns, first real rank drops, and exact pair suffixes."""
from collections import deque
from itertools import combinations


def table(s, twist):
    k, d = s**3, s*s
    t, r = 2*k, 2*k+d
    rows = []
    for i in range(k):
        p = list(range(r))
        p[2*i], p[2*i+1] = p[2*i+1], p[2*i]
        rows.append(p)
    for x in range(t):
        p = list(range(r))
        p[x] = (x+1)%t
        if twist:
            for j in range(d):
                p[t+j] = t+(j+1)%d
        rows.append(p)
    for j in range(d):
        p = list(range(r))
        p[t+j] = 2*((j*d)%k)
        for h in range(d):
            p[2*((j*d+h)%k)] = t+j
        rows.append(p)
    return t,d,rows


def pair_routes(rows):
    r = len(rows[0])
    rev = {}
    for x,y in combinations(range(r),2):
        for a,p in enumerate(rows):
            q = tuple(sorted((p[x],p[y])))
            rev.setdefault(q,[]).append(((x,y),a))
    move = {(x,x):None for x in range(r)}
    q = deque(move)
    while q:
        target = q.popleft()
        for source, a in rev.get(target, ()):
            if source not in move:
                move[source] = a
                q.append(source)
    assert len(move)==r*(r+1)//2
    return move


def replay(s, twist):
    t,d,rows = table(s,twist)
    k, r = t//2, t+d
    def return_letter(j):
        return k+t+j
    J = []
    for i in range(k):
        J.append({t+j for j in range(d)
                  if any(rows[return_letter(j)][x]>=t for x in (2*i,2*i+1))})
    assert set(map(len,J))=={s}
    for j in range(d):
        p = rows[return_letter(j)]
        assert sum(p[x]>=t for x in range(t))==d
        assert r-len(set(p))==d-1
    root = 0
    B = {0,1}
    S = set(range(r))
    prefix = []
    def step(a):
        nonlocal S
        S = {rows[a][x] for x in S}
        prefix.append(a)
    def park(points,rank):
        # Follow the chosen initial particles through every intervening raw row.
        tracked = points[:]
        for i in range(len(tracked)):
            while tracked[i] not in B and len(S)==rank:
                a = k+tracked[i]
                step(a)
                tracked = [rows[a][x] for x in tracked]
    while len(S)>s+2:
        begin, rank = len(prefix), len(S)
        while len(S)==rank:
            cores = sorted(x for x in S if x<t)
            if not cores:
                z = min(S)
                step(return_letter(z-t))
                continue
            reserve = min(3,len(cores))
            park(cores[:reserve],rank)
            if len(S)<rank:
                break
            assert reserve<3
            if len([x for x in S if x<t])>=3:
                continue
            z = min(x for x in S if x>=t and x not in J[root])
            step(return_letter(z-t))
            assert len(S)<rank or len([x for x in S if x<t])>reserve
        assert len(prefix)-begin<=6*t+3
    cut = len(S)
    check = set(range(r))
    for a in prefix:
        check = {rows[a][x] for x in check}
    assert check==S
    tail = 0
    if s<=3:
        move = pair_routes(rows)
        while len(S)>1:
            x,y = sorted(S)[:2]
            length = 0
            while x!=y:
                a = move[x,y]
                S = {rows[a][z] for z in S}
                x,y = sorted((rows[a][x],rows[a][y]))
                length += 1
            assert length<=d*t+d*(d-1)//2+32*t+2
            tail += length
    return r,len(prefix),cut,tail if s<=3 else None


def primitive(rows):
    r = len(rows[0])
    for x,y in combinations(range(r),2):
        parent = list(range(r))
        def find(z):
            while z!=parent[z]:
                parent[z]=parent[parent[z]]
                z=parent[z]
            return z
        todo = [(x,y)]
        while todo:
            u,v = todo.pop()
            j,k = find(u),find(v)
            if j!=k:
                parent[j] = k
                todo.extend((p[u],p[v]) for p in rows)
        assert len({find(z) for z in range(r)})==1


def phase_test(s):
    k,d = s**3,s*s
    t,r,m = 2*k,2*k+d,d+1
    base = list(range(r))
    rows = []
    for x in range(t):
        p = base.copy()
        p[x]=(x+1)%t
        rows.append(p)
    for i in range(k):
        p = base.copy()
        p[2*i],p[2*i+1]=p[2*i+1],p[2*i]
        rows.append(p)
    a = [t]*t+list(range(t+1,r))+[0]
    b = base.copy()
    b[0] = t
    rows += [a,b]
    def phase(x):
        return max(0,x-t+1)
    # Reverse BFS to equality of phases, allowing both particles in the core.
    rev = {}
    ds = {}
    for x,y in combinations(range(r),2):
        if phase(x)==phase(y):
            ds[x,y]=0
        else:
            for p in rows:
                q=tuple(sorted((p[x],p[y])))
                rev.setdefault(q,[]).append((x,y))
    for x in range(r):
        ds[x,x]=0
    todo=deque(ds)
    while todo:
        q=todo.popleft()
        for p in rev.get(q,()):
            if p not in ds:
                ds[p]=1+ds[q]
                todo.append(p)
    for z in range(1,m):
        h=min(z,m-z)
        assert all(ds[x,t+z-1]>=1+m*(h-1) for x in range(t))
    S=set(a)
    for step in [b]+([a]*(m-1)+[b])*(m-2):
        S = {step[x] for x in S}
    assert len(S)==1
    if s==2:
        primitive(rows)
    return r,d,max(ds.values()),1+d*d


def trap_checks():
    for s in range(2,9):
        t,d,m = 2*s**3,s*s,s*s+1
        r=t+d
        B={0,1}
        # Build the actual rotation row and the two new core-preserving rows.
        a=[t]*t+list(range(t+1,r))+[0]
        rot=list(range(t))+[t+(j//s)*s+(j+1)%s for j in range(d)]
        gate=list(range(t))+[t+j+(j%s==0) for j in range(d)]
        J=set()
        for z in range(1,m):
            x,y,w = 0,1,t+z-1
            for _ in range(m-z):
                x,y,w=a[x],a[y],a[w]
            assert w<t
            if max(x,y)>=t:
                J.add(t+z-1)
        assert J==set(range(t,r))
        assert all(row[z] in J for row in (rot,gate) for z in J)
        S=J.copy()
        for row in [gate]+([rot]*(s-1)+[gate])*(s-2):
            S={row[x] for x in S}
        assert len(S)==s
        assert len({(z-t)//s for z in S})==s
    # Real rows can deliver the third particle into the core outside B.
    first=list(range(8))
    first[4],first[5],first[6]=5,2,7
    J={4,5,6}
    C,B={0,1,2,3},{0,1}
    assert all(first[z] in B for z in B)
    S=B|{4}
    for _ in range(2):
        S={first[z] for z in S}
    assert S<=C and len(S)==3 and S-B=={2}
    returned=list(range(8))
    returned[7]=3
    S={first[z] for z in B|{6}}
    assert 7 in S and 7 not in J
    S={returned[z] for z in S}
    assert S==B|{3}
    print('Verified outside closed sets, cluster ranks s=2..8, and both kinds of escape.')


if __name__=='__main__':
    trap_checks()
    for s in (2,3):
        print('phase tests (states, outside, max phase wait, threshold)',phase_test(s))
    for s in (2,3,4,5):
        for twist in (False,True):
            print(s,twist,replay(s,twist))
