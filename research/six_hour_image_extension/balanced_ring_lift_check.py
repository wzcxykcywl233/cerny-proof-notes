"""Construct and replay one raw word using one arbitrarily rewritten source layer."""
from collections import deque
from itertools import permutations, product
from math import gcd
import argparse
import random


def pop(x):
    return bin(x).count('1')


def primary_table(m, s):
    rotation = tuple(i*m+(x+1)%m for i in range(s) for x in range(m))
    other = [((i+1)%s)*m+x for i in range(s) for x in range(m)]
    for x in range(m):
        target_layer = 0 if x <= 1 else 1 if x == 2 else ((x-3) % (s-1)+2) % s
        other[x] = target_layer*m + (1 if x == 0 else x)
    return rotation, tuple(other)


def subset_bfs(rows):
    n = len(rows[0]); full=(1<<n)-1
    level=deque([(full,0)]); seen={full}
    while level:
        x,d=level.popleft()
        if pop(x)==1: return d
        for row in rows:
            t=0
            for i,j in enumerate(row):
                if x>>i&1: t|=1<<j
            if t not in seen:
                seen.add(t);level.append((t,d+1))
    return None


class Route:
    def __init__(self, rows, m, s):
        self.rows=rows; self.m=m; self.s=s; self.n=m*s
        self.full=(1<<self.n)-1
        self.blocks=[((1<<m)-1)<<(i*m) for i in range(s)]

    def profile(self, x):
        return [pop(x&block) for block in self.blocks]

    def pull(self, x, c):
        return sum(1<<i for i,v in enumerate(self.rows[c]) if x>>v&1)

    def clip(self, x, profile):
        result=0
        for mask,count in zip(self.blocks,profile):
            bits=x&mask
            for _ in range(count):
                if not bits: raise AssertionError('requested more witnesses than present')
                bit=bits & -bits
                result|=bit; bits^=bit
        return result

    def options(self, x):
        out=[]
        for j in range(self.m):
            out.append((j,self.pull(x,1)))
            x=self.pull(x,0)
        return out

    def equal_exit(self, x):
        # Enumerating raw inverse subsets is independent of the proof's span bound.
        # Stop one step before a nonzero change, including a possible negative one.
        stack=deque([(x,())]); seen={x}
        while stack:
            cur,path=stack.popleft()
            for c in (0,1):
                nxt=self.pull(cur,c)
                if pop(nxt)!=pop(x):
                    assert c==1 and len(path)+1<=self.n-self.s
                    return cur,path
                if nxt not in seen:
                    seen.add(nxt);stack.append((nxt,path+(c,)))
        raise AssertionError('no exit in synchronizing subtable')

    def extend(self, x):
        counts=self.profile(x); low=min(counts)
        if len(set(counts))==1:
            y,path=self.equal_exit(x)
            j,t=next((j,t) for j,t in self.options(y) if pop(t)>pop(x))
            counts[0]+=1
            return self.clip(t,counts),path+(0,)*j+(1,)
        path=()
        for step in range(self.s):
            k=self.profile(x)
            opts=self.options(x)
            wanted=k[1:]+k[:1]
            for j,t in opts:
                if wanted[0]==low and pop(t)>pop(x):
                    wanted[0]+=1
                    return self.clip(t,wanted),path+(0,)*j+(1,)
            j,t=next((j,t) for j,t in opts if pop(t)>=pop(x))
            x=self.clip(t,wanted);path+=(0,)*j+(1,)
        raise AssertionError('no low-to-high phase')

    def verify(self, x):
        orig=x
        backward=[]
        while x!=self.full:
            old=x; profile=self.profile(old)
            x,path=self.extend(old)
            cap=self.n-self.s+self.m-1 if len(set(profile))==1 else self.n-self.m if profile[0]==max(profile) else self.n
            assert len(path)<=cap and pop(x)==pop(old)+1
            new_profile=self.profile(x)
            assert max(new_profile)-min(new_profile)<=1
            # Replay this phase on the untrimmed actual inverse set.
            r=old
            for bit in path:r=self.pull(r,bit)
            assert x&r==x
            backward.extend(path)
        cur=list(range(self.n))
        for c in reversed(backward): cur=[self.rows[c][x] for x in cur]
        assert all(orig>>y&1 for y in cur)
        return len(backward)


def qualifies(row,m,s):
    n=m*s
    for i in range(1,s):
        if set(x//m for x in row[i*m:(i+1)*m])!={(i+1)%s}:return False
        if len(set(row[i*m:(i+1)*m]))!=m:return False
    if not any(x//m==1 for x in row[:m]):return False
    return gcd(s,*(x//m-1 for x in row[:m]))==1


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--trials',type=int,default=70)
    args=p.parse_args(); rnd=random.Random(2106)
    print('s m slow_family_lower exact_reset constructed_length')
    for s,m in [(2,3),(2,4),(3,3),(3,4),(3,5),(3,6),(3,7),(4,5),(7,9),(3,15),(3,24)]:
        rows=primary_table(m,s); assert qualifies(rows[1],m,s)
        route=Route(rows,m,s)
        length=route.verify(1<<(m+1))
        canonical=route.verify(1)
        limit=(route.n-m)**2+(m-1)*(route.n-s+m-1)
        assert canonical<=limit==(route.n-1)**2-((s-2)*m*m+2*m-s)
        exact=subset_bfs(rows) if s*m<=21 else None
        assert (m-1)**2<=length<=route.n*(route.n-1)+(m-1)*(m-s-1)
        if exact is not None: assert (m-1)**2<=exact<=length
        print(s,m,(m-1)**2,exact,length,flush=True)
    count=routes=0
    for s,m in [(2,2),(3,2),(3,3),(4,3)]:
        rot,_=primary_table(m,s)
        if (s,m)==(3,2):
            configurations=product(product(range(s*m),repeat=m),product(permutations(range(m)),repeat=s-1))
        else:
            def draw():
                for _ in range(args.trials):
                    owner=[rnd.randrange(s*m) for _ in range(m)]
                    others=[rnd.sample(range(m),m) for i in range(s-1)]
                    yield owner,others
            configurations=draw()
        for owner,others in configurations:
            f=tuple(owner)+tuple(((i+1)%s)*m+x for i,b in enumerate(others,1) for x in b)
            if not qualifies(f,m,s) or subset_bfs((rot,f)) is None: continue
            r=Route((rot,f),m,s);count+=1
            for x in range(1,r.full):
                profile=r.profile(x)
                if max(profile)-min(profile)>1:continue
                if s*m>6 and r.full>200 and rnd.random()>0.025:continue
                r.verify(x);routes+=1
    print('additional synchronizing rows',count,'balanced targets replayed',routes)


if __name__=='__main__':main()
