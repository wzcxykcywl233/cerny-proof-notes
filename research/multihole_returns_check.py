"""Capped return-label search against exact ordered-pair searches in the raw rows."""
from collections import deque
from itertools import combinations
from random import Random


def reverse_dist(rows, r):
    rev = [[] for _ in range(r*r)]
    for x in range(r):
        for y in range(x,r):
            for a in rows:
                u,v = sorted((a[x],a[y]))
                rev[u*r+v].append(x*r+y)
    todo = deque(i*r+i for i in range(r))
    dist = {i:0 for i in todo}
    while todo:
        i=todo.popleft()
        for j in rev[i]:
            if j not in dist:
                dist[j]=dist[i]+1
                todo.append(j)
    return dist


def test(n, rows, pure, gates):
    r=len(rows[0])
    k=r//n
    full=reverse_dist(rows, r)
    sync=len(full)==r*(r+1)//2
    failed=0
    witnesses=[]
    for i,gateid in enumerate(gates):
        base=range(i*n,(i+1)*n)
        g=rows[gateid]
        outside=set(g[b] for b in base) - set(base)
        holes=set(base) - {g[b] for b in base}
        d=len(holes)
        if d==n:
            continue
        gamma=[rows[x] for x in pure+gates if x!=gateid]
        exact=reverse_dist(gamma,r)
        waits=[exact[min(z,b)*r+max(z,b)] for z in outside for b in set(base)-holes
               if min(z,b)*r+max(z,b) in exact]
        A=[{s:()} if s in base else {} for s in range(r)]
        inverses=[{a[b]:b for b in base} for a in gamma]
        # Arbitrarily retain d+1 genuine short witnesses per point.
        for _ in range((r-n)*(d+1)+1):
            add=[]
            for s in range(r):
                if s in base or len(A[s])==d+1:
                    continue
                new={}
                for x,(a,inv) in enumerate(zip(gamma,inverses)):
                    for b,w in A[a[s]].items():
                        c=inv[b]
                        if c not in A[s] and c not in new:
                            new[c]=(x,)+w
                add.extend((s,c,w) for c,w in list(new.items())[:d+1-len(A[s])])
            if not add:
                break
            for s,c,w in add:
                A[s][c]=w
        words=[(s,b,w) for s in outside for b,w in A[s].items() if b not in holes]
        assert bool(words)==bool(waits)
        if words:
            s,b,w=min(words,key=lambda e:len(e[2]))
            assert min(waits)<=len(w)<=(d+1)*(r-n)
            for letter in w:
                s,b=gamma[letter][s],gamma[letter][b]
            assert s==b
            witnesses.append(1+min(waits))
        else:
            failed+=1
            assert all(len(vals)==1 for vals in A)
            F=[next(iter(vals)) for vals in A]
            assert all(F[a[x]]==a[F[x]] for a in gamma for x in range(r))
            assert len({F[g[b]] for b in base})==n
            color_change=any(F[x]!=F[y] and F[a[x]]==F[a[y]] for a in rows
                             for x,y in combinations(range(r),2))
            assert color_change==sync
        if sync:
            assert max(full.values())<=max((d+3)*(r-n)+2*n-3, 6*r+n)
    if len(rows)==len(pure)+len(gates) and all(
            len({rows[g][b] for b in range(i*n,(i+1)*n)}-set(range(i*n,(i+1)*n)))<n
            for i,g in enumerate(gates)):
        assert sync==(failed<2)
    return sync,failed,witnesses


def dual(n,rows,pure,gates):
    r=len(rows[0])
    k=r//n
    exact=reverse_dist(rows,r)
    sync=len(exact)==r*(r+1)//2
    charts=[]
    successes=[]
    for i,gateid in enumerate(gates):
        j=(i+1)%k
        base=set(range(i*n,(i+1)*n))
        target=set(range(j*n,(j+1)*n))
        g=rows[gateid]
        residual={g[x] for x in base} & base
        occupied={g[x] for x in base} & target
        if not residual:
            return
        gamma=[rows[a] for a in pure+gates if a!=gates[j]]
        dist=reverse_dist(gamma,r)
        waits=[dist[min(x,y)*r+max(x,y)] for x in residual for y in occupied
               if min(x,y)*r+max(x,y) in dist]
        if waits:
            assert min(waits)<=(len(residual)+1)*n
            successes.append(i)
            charts.append(None)
        else:
            def expected(s):
                # Propagate an exterior point to V together with every V label.
                # Any successful return gives the associated chart label.
                for b in sorted(target):
                    if min(s,b)*r+max(s,b) in dist:
                        yield b
            chart={}
            for s in base:
                labels=list(expected(s))
                assert len(labels)==1
                chart[s]=labels[0]
            assert set(chart.values())==target
            charts.append(chart)
    if successes:
        assert sync
    else:
        colours={x:x for x in range(n)}
        for i,chart in enumerate(charts):
            for x,y in chart.items():
                if i==k-1:
                    assert colours[y]==colours[x]
                else:
                    colours[y]=colours[x]
        for a in pure+gates:
            for x in range(r):
                assert colours[rows[a][x]]==colours[rows[a][colours[x]]]
        change=any(colours[x]!=colours[y] and colours[a[x]]==colours[a[y]]
                   for a in rows for x,y in combinations(range(r),2))
        assert sync==change


def make(k,n,rng,kind,added=False):
    r=k*n
    def twist():
        a=list(range(n))
        rng.shuffle(a)
        return a
    rows=[]
    if kind=='independent':
        for b in range(k):
            for j in range(n-1):
                phases=[twist() for _ in range(k)]
                p=list(range(n))
                p[j],p[j+1]=p[j+1],p[j]
                phases[b]=p
                rows.append(tuple(i*n+phases[i][x] for i in range(k) for x in range(n)))
    else:
        for j in range(n-1):
            p=list(range(n))
            p[j],p[j+1]=p[j+1],p[j]
            rows.append(tuple(i*n+p[x] for i in range(k) for x in range(n)))
    pure=list(range(len(rows)))
    gates=[]
    for i in range(k):
        dest=(i+1)%k
        if kind in ('independent','wide'):
            d=n-1 if kind=='wide' else (min(2,n) if i==0 else rng.randint(1,n))
            src=rng.sample(range(n),d)
            dst=rng.sample(range(n),d)
            phases=[twist() for _ in range(k)]
        else:
            src=dst=list(range(min(2,n)))
            phases=[list(range(n)) for _ in range(k)]
            if kind=='one failure' and i==0:
                phases[k-1][0],phases[k-1][1]=1,0
        row=[b*n+phases[b][x] for b in range(k) for x in range(n)]
        for s,t in zip(src,dst):
            row[i*n+s]=dest*n+phases[dest][t]
        gates.append(len(rows))
        rows.append(tuple(row))
    if added:
        a=list(range(r))
        a[0]=1
        rows.append(tuple(a))
    return rows,pure,gates


def shortest_single_exit(rows, start, gate):
    after = frozenset(rows[gate][x] for x in start)
    todo = deque([(after, (gate,))])
    seen = {after}
    while todo:
        subset, word = todo.popleft()
        if len(subset) < len(start):
            return word
        for a, row in enumerate(rows):
            if a != gate:
                target = frozenset(row[x] for x in subset)
                if target not in seen:
                    seen.add(target)
                    todo.append((target, word+(a,)))
    return None


if __name__=='__main__':
    demo, _, demo_gates = make(3,3,Random(0),'one failure')
    shortest = [shortest_single_exit(demo, range(3*i,3*i+3), g)
                for i,g in enumerate(demo_gates)]
    assert [len(w) if w else None for w in shortest] == [None,5,4]
    assert shortest[-1] == (4,1,2,3)
    print('Shortest single-exit words in the nine-state table:', shortest)
    rng=Random(3307)
    count=0
    for k,n in [(3,3),(4,3),(3,4),(4,5),(5,7)]:
        for kind,added in [('common',False),('one failure',False),('common',True)]:
            machine=make(k,n,rng,kind,added)
            result=test(n,*machine)
            dual(n,*machine)
            assert result[0]==(kind=='one failure' or added)
            if kind=='one failure':
                assert result[1]==1
                print('one failing block:',k,n,'shortest successful gate-return lengths',result[2])
            count+=1
        for i in range(12):
            machine=make(k,n,rng,'independent' if i%2 else 'wide',i%2)
            test(n,*machine)
            dual(n,*machine)
            count+=1
    rows,pure,gates=make(4,2,rng,'common')
    assert len(reverse_dist(rows,8))<8*9//2
    print('families and sampled tables checked:',count,'plus full-source two-point blocks')
