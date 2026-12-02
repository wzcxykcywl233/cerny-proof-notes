"""Check the long positioning cost and replay the words on full physical states."""
from collections import deque
from heapq import heappop, heappush
from math import comb


def table(t,d,extra=False):
    n=t+d
    rows=[]
    for x in range(t):
        f=list(range(n))
        f[x]=(x+1)%t
        rows.append(f)
    for x in range(0,t,2):
        f=list(range(n))
        f[x],f[x+1]=x+1,x
        rows.append(f)
    perm=[list(range(1,d+1))+[0]]
    if extra:
        f=list(range(d+1))
        f[1],f[2]=2,1
        perm.append(f)
    for permrow in perm:
        rows.append([0 if permrow[0 if x<t else 1+x-t]==0 else
                     t-1+permrow[0 if x<t else 1+x-t] for x in range(n)])
    f=list(range(n))
    f[t-1]=t
    rows.append(f)
    return rows,perm


def exact(t,d,extra):
    rows,perm=table(t,d,extra)
    n=t+d
    q=deque([(tuple(range(n)),0)])
    seen=set()
    while q:
        S,i=q.popleft()
        if len(S)==1:
            break
        if S in seen:
            continue
        seen.add(S)
        for row in rows:
            q.append((tuple(sorted({row[x] for x in S})),i+1))
    base=perm+[[1]+list(range(1,d+1))]
    start=tuple(range(d+1))
    hp=[(0,start)]
    dist={start:0}
    while hp:
        val,S=heappop(hp)
        if val!=dist[S]:
            continue
        if len(S)==1:
            assert i==val
            if not extra:
                assert val==d*d+(t-1)*d
            return i
        for j,row in enumerate(base):
            T=tuple(sorted({row[x] for x in S}))
            cost=val+(t if j==len(perm) else 1)
            if cost<dist.get(T,float("inf")):
                dist[T]=cost
                heappush(hp,(cost,T))
    raise AssertionError("no reset")


def orbit_word(perms,d):
    m=d+1
    pair=(0,1)
    paths={pair:()}
    queue=deque([pair])
    while queue:
        pair=queue.popleft()
        for a,p in enumerate(perms):
            dest=p[pair[0]],p[pair[1]]
            if dest not in paths:
                paths[dest]=paths[pair]+(a,)
                queue.append(dest)
    Y={0}
    word=()
    for _ in range(d):
        u=next(w for (x,y),w in paths.items() if x not in Y and y in Y)
        for a in reversed(u):
            Y={i for i,x in enumerate(perms[a]) if x in Y}
        assert 1 in Y and 0 not in Y
        Y.add(0)
        word=(len(perms),)+u+word
    assert len(Y)==m
    return word


def replay(t,d,extra):
    rows,perms=table(t,d,extra)
    gates0=t+t//2
    if extra:
        w=orbit_word(perms,d)
    else:
        w=(1,)+((0,)*d+(1,))*(d-1)
    core_word=tuple(range(t-1))
    S=set(range(t+d))
    thin={0}|set(range(t,t+d))
    cost=0
    gates=0
    for a in w:
        segment=(gates0+a,)
        if a==len(perms):
            gates+=1
            segment=core_word+segment
        for b in segment:
            S={rows[b][x] for x in S}
            thin={rows[b][x] for x in thin}
            cost+=1
        assert sum(x<t for x in thin)<=1 and thin<=S
    assert len(S)==1 and gates==d
    if not extra:
        assert cost==d*d+(t-1)*d
    return cost


def budgets(t,d):
    """Two actual certificates from the first rotation, each with minimum rank one."""
    rows,_=table(t,d)
    a=len(rows)-2
    b=a+1
    P=tuple(range(t-1))
    O=set(range(t,t+d))
    T=O|{0}
    def run(S,w):
        for x in w:
            S={rows[x][y] for y in S}
        return S
    assert run(set(range(t+d)),(a,))==T
    assert run(T,P+(b,))<=T and run(T,(a,))==T
    bigword=t*comb(d+2,3)
    many=t*comb(d+2,3)
    for i in range(t):
        U=O|{i}
        if i<t-1:
            assert run(U,(i,))==O|{i+1}
        else:
            assert run(U,(b,))<=T
    # All U_i can get back to T via a and T moves forward to each U_i.
    assert all(run(O|{i},(a,))==T for i in range(t))
    assert bigword==many and bigword*64>=(t-1)*(d+1)**2 or d+1<16
    return bigword


def every_rank(t,d,extra):
    rows,perms=table(t,d,extra)
    base=perms+[[1]+list(range(1,d+1))]
    def frontier(full,tables):
        start=tuple(range(full))
        todo=deque([(start,0)])
        seen={start}
        cost={}
        while todo:
            S,i=todo.popleft()
            cost.setdefault(len(S),i)
            if len(S)==1:
                return cost
            for row in tables:
                T=tuple(sorted({row[x] for x in S}))
                if T not in seen:
                    seen.add(T)
                    todo.append((T,i+1))
        raise AssertionError("no singleton reached")
    physical=frontier(t+d,rows)
    small=frontier(d+1,base)
    for k in range(1,d+1):
        # A full-state raw first step may skip ranks above m, but the thin
        # subsystem forces each one below m to be reached separately.
        got=min(value for rank,value in physical.items() if rank<=k)
        assert got==small[k]+(t-1)*(d+1-k)
    return d


def primitive(t,d):
    rows,_=table(t,d)
    n=t+d
    for x in range(n):
        for y in range(x):
            parent=list(range(n))
            def root(i):
                while parent[i]!=i:
                    i=parent[i]
                return i
            todo=[(x,y)]
            while todo:
                u,v=todo.pop()
                a,b=root(u),root(v)
                if a!=b:
                    parent[b]=a
                    todo.extend((f[u],f[v]) for f in rows)
            assert len({root(i) for i in range(n)})==1


def corridor(t,d):
    """A decoded gap covers every integer layer and all tested hard phase pairs."""
    rows,_=table(t,d)
    n=t+d
    startsets={z:[(x,z) for x in range(t)] for z in range(t,n)}
    rev={}
    for x in range(n):
        for y in range(x,n):
            for f in rows:
                a,b=sorted((f[x],f[y]))
                rev.setdefault((a,b),[]).append((x,y))
    queue=deque([(x,y) for x in range(t) for y in range(x,t)]+[(x,x) for x in range(t,n)])
    dist={p:0 for p in queue}
    while queue:
        p=queue.popleft()
        for q in rev.get(p,()):
            if q not in dist:
                dist[q]=dist[p]+1
                queue.append(q)
    for z,pairs in startsets.items():
        h=min(z-t+1,d-(z-t))
        assert min(dist[p] for p in pairs)>=1+(h-1)*(d+t)
    return max(min(dist[p] for p in pairs) for pairs in startsets.values())


if __name__=="__main__":
    for t,d in ((4,3),(6,4),(8,5),(10,6)):
        primitive(t,d)
        assert every_rank(t,d,False)==every_rank(t,d,True)==d
        print("raw/base exact, circle and noncommuting:",t,d,exact(t,d,False),exact(t,d,True))
    for s in (2,3,4,5):
        t,d=2*s**3,s*s
        print("states, raw reset, noncommuting word, one-chart FP bound:",
              t+d,replay(t,d,False),replay(t,d,True),budgets(t,d))
    print("maximum over outsiders of shortest core pair equal-phase wait:",
          [corridor(t,d) for t,d in ((16,4),(20,8),(26,12))])
