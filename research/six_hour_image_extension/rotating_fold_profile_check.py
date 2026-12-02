"""Check original transitions, every target and the explicit rank-increasing chain."""
import argparse
from collections import deque

def card(s):
    return bin(s).count("1")

class Table:
    def __init__(self,m):
        self.m,self.n=m,2*m
        self.L=(1<<m)-1
        self.full=(1<<(2*m))-1
        self.edge=3<<(m-2)
    def a(self,s):
        return ((s<<1)&self.full)|(s>>(self.n-1))
    def b(self,s):
        return s^self.edge if card(s&self.edge)==1 else s
    def f(self,s):
        return (s&self.L)|(s>>self.m)
    def read(self,s,w):
        for c in w:
            s=getattr(self,c)(s)
        return s
    def pre(self,s,w):
        return sum(1<<i for i in range(self.n) if self.read(1<<i,w)&s)
    def distances(self,sources):
        queue=deque(sources);dist={s:0 for s in queue}
        while queue:
            u=queue.popleft()
            for v in (self.a(u),self.b(u),self.f(u)):
                if v not in dist:
                    dist[v]=1+dist[u];queue.append(v)
        return dist
    def align(self,s):
        return max(((card(s&self.read(self.L,'a'*j)),-j) for j in range(self.n)))
    def top(self,s):
        m=self.m;k,z=self.align(s);j=-z
        local=self.pre(s,'a'*j)&self.L
        holes=self.L^local
        if holes==0:
            return 'f'+'a'*j
        anchor=next(i for i in range(m) if local&(1<<i))
        order=[(anchor-i)%m for i in range(1,m+1) if holes&(1<<((anchor-i)%m))]
        R='af';D='a'*(m-1)+'bf'+R
        off=(-order[0])%m
        w='f'
        for x in order:
            t=(-x-off)%m
            w+=R*t+D;off=(off+t)%m
        w+=R*((-off)%m)+'a'*j
        assert len(w)<=1+(m+3)*(m-k)+6*m
        assert self.read(self.full,w)==s&self.read(self.L,'a'*j)
        return w
    def lower(self,s):
        k=card(s);n=self.n;u=''
        count,z=self.align(s)
        if 2*count<=k:
            for j in range(n):
                tr='a'*j+'b'+('a'*(n-j) if j else '')
                dest=self.pre(s,tr)
                count,z=self.align(dest)
                if 2*count>k:
                    u=tr;break
            else:raise AssertionError
        w='f'+'a'*(-z)+u
        pre=self.pre(s,w)
        t=0
        while card(t)<k+1:
            bit=pre&-pre;assert bit
            t|=bit;pre^=bit
        assert self.read(t,w)&~s==0 and len(w)<=4*self.m+1
        return t,w
def check(m):
    a=Table(m);d=a.distances([a.full]);by_rank={}
    for s in d:
        by_rank.setdefault(card(s),[]).append(s)
    assert len(d)==1+sum(1 for s in range(1,a.full) if card(s)<=m)
    es={};top_stats={};ts={}
    for k in range(1,m+1):
        if k<m:
            z=a.distances(by_rank[k+1])
        else:z=d
        # Subset minima. Initial infinity includes the empty image.
        arr=[z.get(s,10**6) for s in range(a.full+1)]
        for i in range(a.n):
            bit=1<<i
            for s in range(a.full+1):
                if s&bit:arr[s]=min(arr[s],arr[s^bit])
        mx=0
        for s in by_rank[k]:
            if k<m:
                t,w=a.lower(s);assert t in d
                ts[s]=t,w
                assert arr[s]<=len(w)
            else:
                w=a.top(s);g=m-a.align(s)[0]
                assert 1+m*g<=arr[s]<=len(w)
                ts[s]=a.full,w
                lo,hi=top_stats.get(g,(10**6,0))
                top_stats[g]=(min(lo,arr[s]),max(hi,arr[s]))
            mx=max(mx,arr[s])
        es[k]=mx
    for s in by_rank[1]:
        cur=s;parts=[]
        while cur!=a.full:
            t,w=ts[cur];parts.append(w);cur=t
        assert a.read(a.full,''.join(reversed(parts)))==s
    print(dict(m=m,images=len(d),rt=min(d[s] for s in by_rank[1]),rank_step_max=es,top_cost_by_g=top_stats),flush=True)
if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--max-m',type=int,default=6)
    args=parser.parse_args()
    for m in range(2,args.max_m+1):check(m)
