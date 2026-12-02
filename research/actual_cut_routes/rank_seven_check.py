import heapq
import itertools
import json

from pathlib import Path

ROOT=Path(__file__).resolve().parent
def catalogue():
    groups=json.loads((ROOT/"seven_catalogue.json").read_text())
    return [(h,tuple(tuple(r) for r in rows)) for h,rows in groups]

def canonical(mat):
    least=None
    for order in itertools.permutations(range(7)):
        indexes={v:i for i,v in enumerate(order)}
        conjugate=tuple(sorted(tuple(indexes[a[x]] for x in order) for a in mat))
        if least is None or conjugate<least:least=conjugate
    return least

def images(row):
    out=[0]
    for S in range(1,128):
        bit=S&-S;out.append(out[S^bit]|(1<<row[bit.bit_length()-1]))
    return out
def reset(steps,prices):
    ds=[float('inf')]*128;ds[127]=0;q=[(0,127)]
    while q:
        d,x=heapq.heappop(q)
        if d!=ds[x]:continue
        if bin(x).count("1")==1:return d
        for row,p in zip(steps,prices):
            y=row[x]
            if ds[y]>d+p:ds[y]=d+p;heapq.heappush(q,(d+p,y))
def capacities(steps,F):
    full=127
    candidates={}
    for L in range(1,full):
        E=0
        for i in range(7):
            b=1<<i
            if all(step[b]&~L==0 for step in F) and b&L:E|=b
        if not E:continue
        can=E
        while True:
            nxt=can
            for step in steps:nxt|=step[can]
            if nxt==can:break
            can=nxt
        if can&~L:
            candidates[L]=bin(L).count("1")-bin(E).count("1")
    dp={(0,0):0}
    for L,delta in candidates.items():
        for (mask,g),cost in list(dp.items()):
            if not L&mask:
                at=(mask|L,g+1);dp[at]=min(dp.get(at,99),cost+delta)
    return {g:min(c for (m,j),c in dp.items() if j==g) for g in range(1,8) if any(j==g for m,j in dp)}
def price(mat,n,t,forbid=False):
    k=len(mat);steps=[images(x) for x in mat]
    caps={};allowed=set(mat)|{tuple(range(7))}
    for mask in range(1<<k):
        cand=capacities(steps,[steps[i] for i in range(k) if mask>>i&1])
        caps[mask]=t+min([n-6]+[(n-7+c)//g+1 for g,c in cand.items()])
    worst=0;alive=0;ext=None
    for perm in itertools.permutations(range(k)):
        ps=[0]*k;prev=0;mask=0
        for i in perm:
            ps[i]=caps[mask];mask|=1<<i
        # The next price cannot precede earlier prices. Propagate upper bounds backwards.
        for i,j in zip(perm[-2::-1],perm[:0:-1]):ps[i]=min(ps[i],ps[j])
        if forbid and any(ps[i]+ps[j]<=t+n-6 and tuple(mat[j][a] for a in mat[i]) not in allowed for i in range(k) for j in range(k)):
            continue
        val=t+reset(steps,ps);alive+=1
        if val>worst:worst=val;ext=(perm,ps)
    return worst,alive,ext
if __name__=="__main__":
    data=catalogue()
    seen={31:set(),32:set(),36:set()}
    for h,mat in data:
        assert reset([images(row) for row in mat],[1]*len(mat))==h
        seen[h].add(canonical(mat))
    assert [len(seen[h]) for h in (31,32,36)]==[15,6,1]
    print("canonical threshold counts",[(h,len(seen[h])) for h in seen],flush=True)
    for n in range(27,33):
        values=[price(mat,n,1,True) for _,mat in data]
        assert all(alive==0 for _,alive,_ in values)
        assert 1+30*(n-5)<=(n-1)**2
        print(n,"candidate orderings remaining",sum(alive for _,alive,_ in values),flush=True)
