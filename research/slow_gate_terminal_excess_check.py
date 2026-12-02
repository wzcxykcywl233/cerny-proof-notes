"""Verify the terminal lower bound and the cyclic phases on literal slow-gate rows."""
from collections import deque


def table(h, ell):
    m = h*ell
    a = [(x+1)%m for x in range(m)]
    a += [m+(j+1)%ell for j in range(ell)]
    b = [m]+list(range(1,m))+[0]*(ell-1)+[1]
    return a,b


def replay(S, moves, a, b):
    for j in moves:
        for _ in range(j):
            S = {a[x] for x in S}
        S = {b[x] for x in S}
    return S


def phase(ell,x):
    m = 2*ell
    if ell%2:
        return (0 if x==m else -x+2*(x%2))%ell
    s = ell+2
    if x==m:
        return (-4)%s
    u = 0 if x==0 else 4 if x%2==0 else 2 if x<=ell else 6
    return (-x-u)%s


def exact(h,ell):
    m=h*ell
    a,b=table(h,ell)
    E=(1<<(m+1))-1
    queue=deque([(E,0)])
    seen={E}
    while queue:
        S,depth=queue.popleft()
        if S & (S-1)==0:
            return depth
        points=[x for x in range(len(a)) if S>>x&1]
        for row in (a,b):
            T=sum(1<<y for y in {row[x] for x in points})
            if T not in seen:
                seen.add(T)
                queue.append((T,depth+1))
    raise AssertionError("unreachable")


def terminal(h,ell):
    a,b=table(h,ell)
    m=h*ell
    for q in range(1,h+1):
        S={m,m+2-ell,(q-1)*ell}
        assert len(S)==3
        T=replay(S,[ell-1],a,b)
        assert T=={1,q*ell-1}
        T=replay(T,[m+1-q*ell],a,b)
        assert T=={m,m+2-q*ell}
        assert replay(T,[q*ell-1],a,b)=={1}


def phases(ell):
    a,b=table(2,ell)
    m=2*ell
    s=ell if ell%2 else ell+2
    p=[phase(ell,x) for x in range(m+1)]
    assert len(set(p))==s
    def fast(x,j):
        # a^j b read directly at a post-b state.
        return b[m+j%ell] if x==m else b[(x+j)%m]
    for x in range(m+1):
        y,=replay({x},[ell-1],a,b)
        assert (p[y]-p[x])%s==1
        assert (p[(x+1)%m]-p[x])%s in (1,(-3)%s) if x!=m else True
        for j in range(m):
            shifted=m if x==m else (x+j)%m
            if j%ell!=ell-1:
                assert fast(x,j)==fast(shifted,0)
                if ell%2 and x!=m:
                    offsets=[2,-2] if j%2 else [0]
                    assert (p[fast(x,j)]-p[x]+j)%s in {z%s for z in offsets}
            elif j==m-1:
                assert fast(x,j)==fast(m if x==m else (x+ell)%m,ell-1)


def cut_audit(ell):
    from heapq import heappop, heappush
    m=2*ell
    size=1<<(m+1)
    a,b=table(2,ell)
    macro=[[next(iter(replay({x},[j],a,b))) for x in range(m+1)] for j in range(m)]
    pre=[[] for _ in range(size)]
    for S in range(1,size):
        points=[x for x in range(m+1) if (S>>x)&1]
        for j,row in enumerate(macro):
            T=sum(1<<y for y in {row[x] for x in points})
            pre[T].append((S,j+1))
    s=ell if ell%2 else ell+2
    c=2 if ell%2 else 4
    checked=0
    for v in range(1,m):
        inf=10**9
        dist=[inf]*size
        heap=[]
        for S in range(1,size):
            if bin(S).count("1")==v:
                dist[S]=0
                heappush(heap,(0,S))
        while heap:
            cost,T=heappop(heap)
            if cost!=dist[T]:
                continue
            for S,w in pre[T]:
                if cost+w<dist[S]:
                    dist[S]=cost+w
                    heappush(heap,(cost+w,S))
        for S in range(1,size):
            k=bin(S).count("1")
            if k<=v:
                continue
            occupied=sorted({phase(ell,x) for x in range(m+1) if (S>>x)&1})
            gaps=sorted(((occupied[(i+1)%len(occupied)]-y-1)%s for i,y in enumerate(occupied)),reverse=True)
            def cover(j): return s-sum(gaps[:j])
            cost=(k-v)*ell+max(0,(cover(v)-v+c*v-1)//(c*v))
            if v==1 and k>=3:
                cost=max(cost,(k-1)*ell+ell+2+max(0,(cover(2)-2+2*c-1)//(2*c)))
            assert dist[S]>=cost,(ell,S,v,dist[S],cost)
            checked+=1
    return checked


if __name__=='__main__':
    print('All post-gate subconfigurations and rank cuts tested:',sum(cut_audit(e) for e in (3,4,5)))
    count=0
    for h in range(2,11):
        for ell in range(3,34):
            terminal(h,ell)
            count+=h
    for ell in range(3,82):
        phases(ell)
    print('Exact three-particle terminal words',count,'; phase maps checked through ell=81')
    for h,ell in [(2,3),(2,4),(2,5),(2,6),(2,7),(3,3),(4,3),(3,4)]:
        m=h*ell
        bound=m*ell+(h-1)*ell+2
        if h==2:
            bound+=(ell+1)//4 if ell%2 else (ell+7)//8
        cost=exact(h,ell)
        assert cost>=bound
        print('h, ell, bound, raw exact',h,ell,bound,cost)
