"""Real-letter replay of charged tree edges, with a noncommutative moving set of block labels."""
from collections import deque
from random import Random


def make(h, m):
    t = 2*h
    def mul(x, y):
        a, i = divmod(x, h)
        b, j = divmod(y, h)
        return (a ^ b)*h + (i + (1 if not a else -1)*j) % h
    gens = (1, h)
    perms = [tuple(mul(g, x) for x in range(t)) for g in gens]
    assert any(perms[0][perms[1][x]] != perms[1][perms[0][x]] for x in range(t))
    # Genuine background words may erase every internal slot while permuting the labels.
    bg = [tuple(m*p[x] for x in range(t) for _ in range(m)) for p in perms]
    mark = tuple(m*x + (x != 0) for x in range(t) for _ in range(m))
    bg.append(mark)
    bgperm = perms + [tuple(range(t))]
    gates = []
    for sign, p in enumerate(perms):
        head = m*p[0] + sign
        table = []
        for x in range(t):
            for s in range(m):
                if (x == 0 and s == 0) or (x != 0 and s == 1):
                    table.append(head)
                else:
                    table.append(m*p[x] + (x + sign + s*s) % m)
        gates.append((tuple(table), p, head))
    parents = {0: None}
    q = deque([0])
    while q:
        v = q.popleft()
        for g in gens:
            u = mul(v, g)
            if u not in parents:
                parents[u] = v
                q.append(u)
    trees = [{mul(x,i): None if j is None else mul(x,j) for i,j in parents.items()} for x in range(t)]
    arcs = set((child,parent) for T in trees for child,parent in T.items() if parent is not None)
    return t, bg, bgperm, gates, trees, arcs, mul


def atlas(t, m, bg, gates, arcs, mul):
    # Pairs have a fixed order (child, parent). Each reverse edge is a real background step.
    steps, dist, back = {}, {}, {}
    for i,j in arcs:
        for sx in range(m):
            for sy in range(m):
                x,y=m*i+sx,m*j+sy
                for a,f in enumerate(bg):
                    nxt=f[x],f[y]
                    back.setdefault(nxt,[]).append(((x,y),a))
                for index,(g,p,z) in enumerate(gates):
                    if g[x]==g[y]==z and p[j]==z//m:
                        steps[x,y]=len(bg)+index
                        dist[x,y]=1
                        break
    q=deque(steps)
    while q:
        x,y=q.popleft()
        for prev,a in back.get((x,y),[]):
            if prev not in steps:
                steps[prev]=a
                dist[prev]=1+dist[x,y]
                q.append(prev)
    assert len(steps)==len(arcs)*m*m
    local={(i,j):max(dist[m*i+x,m*j+y] for x in range(m) for y in range(m)) for i,j in arcs}
    cost={(i,j):max(local[mul(g,i),mul(g,j)] for g in range(t)) for i,j in arcs}
    assert max(cost.values()) <= t*m*m
    return steps, cost


def prune(S, tree):
    kept=set(S)
    for x in S:
        y=tree[x]
        while y is not None and y not in kept:
            kept.add(y)
            y=tree[y]
    return {x:tree[x] for x in kept}


def best(S, trees, cost):
    if len(S)<=1:
        return 0, {}
    choices=[]
    for tree in trees:
        kept=prune(S,tree)
        total=sum(cost[i,j] for i,j in kept.items() if j is not None)
        choices.append((total,kept))
    return min(choices,key=lambda p:p[0])


def route(S, m, bg, bgp, gates, trees, steps, cost):
    fs=bg+[g for g,_,_ in gates]
    phi=lambda s: best({x//m for x in s},trees,cost)[0]
    last, steps_since_drop, gaps, blank=phi(S),0,[],0
    while len(S)>1:
        before,T=best({x//m for x in S},trees,cost)
        parents={p for p in T.values() if p is not None}
        i=next(x for x in T if x not in parents)
        j=T[i]
        x=next(u for u in S if u//m==i)
        y=next((u for u in S if u//m==j),m*j)   # certified ghost when parent absent
        blank += not any(u//m==j for u in S)
        prior=set(S)
        size_before=len(S)
        count=0
        bound=cost[i,j]
        while True:
            a=steps[x,y]
            f=fs[a]
            s2={f[u] for u in S}
            assert len({z//m for z in s2})==len(s2)
            S=s2
            x,y=f[x],f[y]
            count+=1
            if a>=len(bg):
                assert x==y
                break
            assert len(S)==size_before
        assert count<=bound and phi(S)<=before-bound
        steps_since_drop+=count
        if len(S)<len(prior):
            assert steps_since_drop<=last-phi(S)
            gaps.append(steps_since_drop)
            last=phi(S)
            steps_since_drop=0
    return len(gaps),max(gaps,default=0),blank


def many_heads(t, m, bg, bgp, trees, arcs, starts):
    # One simultaneous ancestral gate per full tree, with a distinct receiver for each parent.
    p=bgp[0]
    tables={}
    for tree in trees:
        receivers=set()
        table=[]
        for label in range(t):
            for slot in range(m):
                parent=tree[label]
                target=parent if slot==1 and parent is not None else label
                if target!=label:
                    receivers.add(p[target])
                table.append(m*p[target]+(target+1)%m)
        assert len(receivers)>=2
        tables[tuple(tree[i] for i in range(t))]=table

    # Find raw background paths carrying any potential parent to label zero.
    paths={0:()}
    queue=deque([0])
    while queue:
        v=queue.popleft()
        for a,perm in enumerate(bgp[:2]):
            u=perm.index(v)
            if u not in paths:
                paths[u]=(a,)+paths[v]
                queue.append(u)
    fee=max(map(len,paths.values()))+2
    cost=dict.fromkeys(arcs,fee)
    phi=lambda S:best({x//m for x in S},trees,cost)[0]
    total_drops,empty,max_wait,distinct_heads=0,0,0,0
    for S in starts:
        last=phi(S)
        waiting=0
        while len(S)>1:
            initial_size=len(S)
            before,H=best({x//m for x in S},trees,cost)
            tree=next(T for T in trees if all(T[i]==j for i,j in H.items()))
            i=next(v for v in H if v not in H.values())
            j=H[i]
            x=next(v for v in S if v//m==i)
            y=next((v for v in S if v//m==j),m*j)
            empty+=not any(v//m==j for v in S)
            for a in (*paths[j],2):
                f,perm=bg[a],bgp[a]
                S={f[v] for v in S}
                x,y=f[x],f[y]
                tree={perm[u]:None if v is None else perm[v] for u,v in tree.items()}
                assert len(S)==initial_size
            assert x%m==1 and y%m==0 and y//m==0 and tree[x//m]==0
            gate=tables[tuple(tree[h] for h in range(t))]
            assert gate[x]==gate[y]
            heads={gate[u]//m for u in S if gate[u]//m!=p[u//m]}
            distinct_heads=max(distinct_heads,len(heads))
            S={gate[u] for u in S}
            assert len(S)==len({s//m for s in S})
            assert phi(S)<=before-fee
            waiting+=len(paths[j])+2
            if len(S)<initial_size:
                assert waiting<=last-phi(S)
                total_drops+=1
                max_wait=max(max_wait,waiting)
                last=phi(S)
                waiting=0
    assert distinct_heads>=2
    return total_drops,empty,max_wait,distinct_heads


def main():
    rng=Random(2811)
    for h,m in [(3,3),(4,3),(6,4),(9,5)]:
        t,bg,bgp,gates,trees,arcs,mul=make(h,m)
        steps,cost=atlas(t,m,bg,gates,arcs,mul)
        full={bg[0][u] for u in range(t*m)}
        assert len(full)==t
        gaps,largest,blanks=route(full,m,bg,bgp,gates,trees,steps,cost)
        starts=[full]
        for _ in range(50):
            S={m*i+rng.randrange(m) for i in range(t) if rng.randrange(2)}
            if len(S)>1:
                starts.append(S)
                g,l,b=route(S,m,bg,bgp,gates,trees,steps,cost)
                gaps+=g;largest=max(largest,l);blanks+=b
        print("states",t*m,"label order",t,"tree-orbit size",len(trees),
              "genuine drops",gaps,"longest gap",largest,"empty-parent transfers",blanks)
        d,b,l,z=many_heads(t,m,bg,bgp,trees,arcs,starts)
        print("multi-head mode: genuine drops",d,"empty-parent transfers",b,
              "longest gap",l,"simultaneously active receiving labels",z)


if __name__=="__main__":
    main()
