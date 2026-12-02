"""Build sampled tables, test synchronization independently and replay compiled reset words."""
from collections import deque
from random import Random
from math import ceil, comb, sqrt
from itertools import product
def apply(row,S):return frozenset(row[x] for x in S)
def bfs(rows,initial):
    initial=frozenset(initial);p={initial:None};q=deque([initial])
    while q:
        S=q.popleft()
        if len(S)==1:
            w=[]
            while p[S] is not None:S,a=p[S];w.append(a)
            return w[::-1]
        for i,row in enumerate(rows):
            T=apply(row,S)
            if T not in p:p[T]=S,i;q.append(T)
def read(rows,S,w):
    for j in w:S=apply(rows[j],S)
    return frozenset(S)
def cyclecount(p):
    assert len(set(p))==len(p)
    used=set();n=0
    for x in range(len(p)):
        if x not in used:
            n+=1
            while x not in used:used.add(x);x=p[x]
    return n
def verify(spec,L,rng):
    blocks=[];cycles=[];a=[]
    for h,b in spec:
        cyc=[];tau=list(range(b));rng.shuffle(tau)
        for j in range(h):
            cyc.append(len(blocks));B=list(range(len(a),len(a)+b));blocks.append(B)
            a.extend([x+b for x in B] if j+1<h else [B[0]-(h-1)*b+v for v in tau])
        cycles.append(cyc)
    d=len(blocks);n=len(a)
    group={x:i for i,B in enumerate(blocks) for x in B}
    raw=[a];qr=[[group[a[B[0]]] for B in blocks]]
    for _ in range(4):
        targets=[rng.randrange(d) for i in range(d)]
        f=[rng.choice(blocks[targets[group[x]]]) for x in range(n)]
        raw.append(f);qr.append(targets)
    reached={0};new={0}
    while new:
        new={f[i] for f in qr for i in new}-reached;reached.update(new)
    if len(reached)<d or not all(any(i in f for f in qr[1:]) for i in range(d)):return None
    qword=bfs(qr,range(d))
    if qword is None or bfs(raw,range(n)) is None:return None
    R={};before={};after={};represent=[];gaps={}
    for cyc in cycles:
        pos=list(range(0,len(cyc),L))
        for i,st in enumerate(pos):
            stop=pos[i+1] if i+1<len(pos) else len(cyc)
            B=cyc[st];gaps[B]=stop-st;represent.append(B)
            for j in range(st,stop):
                h=cyc[j];R[h]=B;before[h]=j-st;after[h]=0 if j==st else stop-j
    # Each macro is paired with its true expansion in every possible representative block.
    states=sorted(x for i in represent for x in blocks[i]);renum={x:i for i,x in enumerate(states)}
    macros=[{i:[0]*gaps[i] for i in represent}]
    for i in range(d):
        for z,f in enumerate(qr):
            j=f[i];macros.append({R[i]:[0]*before[i]+[z]+[0]*after[j]})
    rows=[]
    for macro in macros:
        table=[];maximum=0
        for x in states:
            w=macro.get(group[x],[]);maximum=max(maximum,len(w))
            y=next(iter(read(raw,{x},w)));table.append(renum[y])
        assert maximum<=2*L-1
        rows.append(table)
    assert cyclecount(rows[0])==cyclecount(a)
    local=bfs(rows,range(len(states)));assert local is not None
    S=read(raw,range(n),qword);i=group[next(iter(S))]
    entrance=[0]*after[i];S=read(raw,S,entrance)
    cost=len(qword)+len(entrance);checked=0
    for j in local:
        i=group[next(iter(S))];assert all(group[x]==i for x in S)
        w=macros[j].get(i,[]);T=read(raw,S,w)
        assert {renum[x] for x in T}==apply(rows[j],{renum[x] for x in S})
        cost+=len(w);checked+=bool(w);S=T
    assert len(S)==1 and cost<=len(qword)+min(d-1,L-1)+(2*L-1)*len(local)
    return n,len(states),cost,checked
def costs():
    assert all((9*1733*ceil(h/2)+7*2237*ceil(h/3))*50<=49*16000*h for h in range(2,8))
    for hs in [(1,2,3),(2,3),(3,4,11)]:
        for bs in product(range(1,9),repeat=len(hs)):
            n=sum(h*b for h,b in zip(hs,bs));d=sum(hs)
            if min(hs)>1 and min(bs)>=6:
                assert min(d*(d-1)+(2*L-1)*(sum(ceil(h/L)*b for h,b in zip(hs,bs))-1)**2 for L in (2,3))<=(n-1)**2
            if min(hs)>1 and 2<=min(bs)<=5 and d>=3:
                assert d*(d-1)+(min(bs)-1)*sum(h*comb(b,2) for h,b in zip(hs,bs))<=(n-1)**2
if __name__=='__main__':
    costs();rng=Random(7519);success=[]
    for spec in [[(2,2),(3,3)],[(3,3),(4,2)],[(2,4),(3,2),(5,2)],[(1,3),(3,2)],[(2,6),(3,6)]]:
        for _ in range(35):
            for L in (2,3):
                r=verify(spec,L,rng)
                if r:success.append(r)
    print('tables checked',len(success),'largest n',max(e[0] for e in success),'min/max actual length',min(e[2] for e in success),max(e[2] for e in success))
