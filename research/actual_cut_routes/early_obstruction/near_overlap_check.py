"""Real-word replay and exact boundary tests for the neighboring-weight algorithm."""
from near_fiber_cycle_check import family, eval_from
from itertools import combinations
from collections import Counter


def route_step(c,T):
    r,k,h=c.r,c.k,c.h
    t,b=len(T),len(T & c.H)
    W=h*t+b
    counts=lambda Z:(len(Z),len(Z & c.H))
    weight=lambda Z:h*len(Z)+len(Z & c.H)
    lo=lambda z:h*z+max(0,z-(r-k))
    hi=lambda z:h*z+min(z,k)
    amb = (t>0 and W<=hi(t-1)) or (t<r and W>=lo(t+1))
    opts=c.trial(T)
    u=()
    if amb:
        ok=[i for i,Z in enumerate(opts) if weight(Z)>W]
        if not ok:
            u=c.short_witness(T,True)
            opts=c.trial(T,u)
            ok=[i for i,Z in enumerate(opts) if weight(Z)>W]
        kind="overlapping weight"
    else:
        ok=[i for i,Z in enumerate(opts) if len(Z)>t]
        if not ok and k*t==r*b:
            u=c.short_witness(T)
            opts=c.trial(T,u)
            ok=[i for i,Z in enumerate(opts) if len(Z)>t]
        if ok:
            kind="cardinal growth"
        else:
            assert k*t>r*b
            x=h+b-min(k,t-1)
            assert x>=1
            neutral=[i for i,Z in enumerate(opts) if len(Z)==t]
            i=max(neutral,key=lambda j:len(opts[j] & c.H))
            advance=len(opts[i] & c.H)-b
            assert advance>=1 and advance*c.n>=x*(k*t-r*b)
            ok=[i]
            kind="safe neutral"
    assert ok
    i=ok[0]; nxt=opts[i]
    assert weight(nxt)>W
    word=u+(0,)*i+(1,)
    assert len(word)<=2*c.n-1
    assert nxt==frozenset(x for x in c.R if eval_from(x,word,c.table) in T)
    return nxt,word,kind


def check(r,h,k,designed):
    c=family(r,h,k,designed)
    stats=Counter()
    overlap=sum(max(0,min(t,k)-h-max(0,t+1-(r-k))+1) for t in range(r))
    assert overlap==max(0,k-h+1)*max(0,r-k-h)
    if r<=10:
        for mask in range(1,2**r-1):
            T=frozenset(i for i in range(r) if mask>>i&1)
            Z,w,kind=route_step(c,T)
            stats['all: '+kind]+=1
    maximum=0
    for start in set([0,1,r//2,r-1]):
        T=frozenset([start])
        pieces=[]
        charged=set()
        while len(T)<r:
            old_weight=h*len(T)+len(T & c.H)
            T,w,kind=route_step(c,T)
            pieces.insert(0,w)
            stats['path: '+kind]+=1
            if kind=="overlapping weight":
                assert old_weight not in charged
                charged.add(old_weight)
        assert len(charged)<=overlap
        suffix=tuple(x for piece in pieces for x in piece)
        assert {eval_from(x,suffix,c.table) for x in c.R}=={start}
        maximum=max(maximum,len(suffix)+1)
    print(dict(r=r,h=h,k=k,N=c.n,overlap=overlap,longest_actual=maximum,**stats),flush=True)


if __name__=='__main__':
    for args in [(6,3,3,True),(8,3,4,True),(8,2,4,True),(10,4,5,True),
                 (16,6,8,True),(16,2,6,False),(22,8,16,False),(24,13,3,False)]:
        check(*args)
