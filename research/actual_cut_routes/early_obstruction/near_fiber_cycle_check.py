"""Construct real reset words for a physical N-cycle with h,h+1 fibers."""
from collections import Counter, deque
from fractions import Fraction
from itertools import product
from random import Random


def eval_from(q, word, table):
    for letter in word:
        q = table[letter][q]
    return q


def add_basis(row, echelon):
    row = {x: Fraction(y) for x,y in Counter(row).items()}
    while row:
        head = min(row)
        if head not in echelon:
            coeff = row[head]
            echelon[head] = {x:y/coeff for x,y in row.items()}
            return True
        c = row[head]
        for x,y in echelon[head].items():
            new = row.get(x, 0)-c*y
            if new:
                row[x] = new
            else:
                row.pop(x, None)
    return False


class Circle:
    """The supplied table has alphabet [physical rotation, entrance, ...]."""
    def __init__(self, table):
        self.table = [tuple(g) for g in table]
        self.f = self.table[1]
        self.n = len(self.f)
        assert self.table[0] == tuple((i+1) % self.n for i in range(self.n))
        freq = Counter(self.f)
        self.R = tuple(sorted(freq))
        self.r = len(freq)
        self.h = min(freq.values())
        assert set(freq.values()) == {self.h, self.h+1}
        self.H = frozenset(x for x in freq if freq[x] > self.h)
        self.k = len(self.H)
        self.M = min(self.k, self.r-self.k)
        rate = Fraction(self.r*self.M+self.k, self.n)
        d = Fraction(self.k*(self.r-self.k),self.r)
        self.limit = None
        if rate < 1:
            self.limit = 0
            while d >= 1:
                d *= rate
                self.limit += 1
        self.stats = Counter()

    def trial(self, T, u=()):
        loc = [eval_from(x,u,self.table) for x in self.R]
        # Physical a is written with actual q -> q+1 transitions.
        result = []
        for i in range(self.n):
            nxt = frozenset(x for x,y in zip(self.R,loc) if self.f[(y+i) % self.n] in T)
            result.append(nxt)
        t,b = len(T), len(T & self.H)
        D = self.k*t-self.r*b
        assert sum(t-len(x) for x in result) == D
        assert sum(len(x & self.H)-b for x in result) == self.h*D
        return result

    def short_witness(self, T, weighted=False):
        original = self.h*len(T)+len(T & self.H) if weighted else len(T)
        basis = {}
        first = tuple(self.f) if weighted else tuple(self.R)
        assert add_basis(first,basis)
        todo = deque([(first,())])
        while todo:
            loc,w = todo.popleft()
            for a,g in enumerate(self.table):
                nxt = tuple(g[x] for x in loc)
                v = w+(a,)
                if sum(self.f[x] in T for x in nxt) != original:
                    assert len(v)<=self.n-1
                    return v
                if add_basis(nxt,basis):
                    todo.append((nxt,v))
        raise AssertionError("missing physical histogram witness")

    def grow(self, T):
        T=frozenset(T)
        t=len(T)
        steps=[]
        neutrals=0
        while True:
            b=len(T & self.H)
            D=self.k*t-self.r*b
            opts=self.trial(T)
            u=()
            grew=[i for i,S in enumerate(opts) if len(S)>t]
            if not grew and D==0:
                u=self.short_witness(T)
                opts=self.trial(T,u)
                grew=[i for i,S in enumerate(opts) if len(S)>t]
                assert grew
                self.stats["affine_bridge"]+=1
            if grew:
                i=grew[0]
                inc=opts[i]
                seg=u+(0,)*i+(1,)
                steps.insert(0,seg)
                self.stats["genuine"]+=1
                break
            assert D>0
            preserving=[i for i,S in enumerate(opts) if len(S)==t]
            i=max(preserving,key=lambda j:len(opts[j] & self.H))
            nxt=opts[i]
            nb=len(nxt & self.H)
            assert nb>b and (self.k*t-self.r*nb)*self.n<=D*(self.r*self.M+self.k)
            steps.insert(0,(0,)*i+(1,))
            T=nxt
            neutrals+=1
            self.stats["neutral"]+=1
            assert neutrals<=self.limit+1
        self.stats["longest_neutral_run"]=max(self.stats["longest_neutral_run"],neutrals)
        raw=tuple(a for seg in steps for a in seg)
        return inc,raw

    def replay(self, start):
        target=frozenset({start})
        segments=[]
        while len(target)<self.r:
            previous=target
            target,raw=self.grow(target)
            assert target == frozenset(x for x in self.R if eval_from(x,raw,self.table) in previous)
            segments.insert(0,raw)
        word=(1,)+tuple(a for seg in segments for a in seg)
        assert len(word)<=1+(self.r-1)*((self.limit+2)*self.n+self.n-1)
        # f maps every physical state into R. Verifying all of R suffices to
        # certify all n physical inputs without duplicating identical traces.
        assert {eval_from(x,word[1:],self.table) for x in self.R} == {start}
        assert set(self.f) == set(self.R)
        return len(word)


def family(r,h,k,designed,seed=12):
    n=r*h+k
    rng=Random(seed)
    H=set(range(r-k,r))
    quotas=[h+int(i in H) for i in range(r)]
    f=[None]*n
    def assign(pos,j):
        assert f[pos] is None and quotas[j]>0
        f[pos]=j
        quotas[j]-=1
    if designed:
        assert r%2==0 and k==r//2 and k>=3
        # T = {0,k} has exactly one member in each k-cell of the
        # physical circle, so all r-long windows have exactly two hits.
        slots=list(range(0,n,k))
        for j,block in ((0,slots[:h]),(k,slots[h:])):
            for pos in block:
                assign(pos,j)
        # Light singleton 1 has an r-separated fiber. Every r-window hits
        # it at most once, ensuring an actual neutral stage when starting at 1.
        for j in range(h):
            assign(j*r+1,1)
    fill=[i for i,c in enumerate(quotas) for _ in range(c)]
    rng.shuffle(fill)
    for i in range(n):
        if f[i] is None:
            f[i]=fill.pop()
    rotation=tuple((i+1)%n for i in range(n))
    fold=list(range(n))
    fold[0]=1
    # The physical cycle and 0->1 fold already synchronize the complete DFA.
    return Circle([rotation,f,fold])


def main():
    for r,h,k,designed in [(6,7,3,True),(8,9,4,True),(12,20,6,True),(16,40,8,True),
                           (19,31,7,False),(25,16,3,False),(21,20,16,False)]:
        obj=family(r,h,k,designed)
        longest=0
        if designed:
            T=frozenset([0,k])
            assert all(len(S)==2 for S in obj.trial(T))
            assert len(obj.grow(T)[0])>2
            assert obj.stats["affine_bridge"]>0
            longest=max(longest,obj.replay(1))
            assert obj.stats["neutral"]>0
        for i in [0,r//2,r-1]:
            longest=max(longest,obj.replay(i))
        if r<=8:
            for mask in range(1,2**r-1):
                T=frozenset(i for i in range(r) if mask>>i&1)
                U,raw=obj.grow(T)
                assert U == frozenset(x for x in obj.R if eval_from(x,raw,obj.table) in T)
        print(dict(r=r,h=h,k=k,N=obj.n,max_reset_length=longest,
                   neutral_limit=obj.limit+1,**obj.stats),flush=True)


if __name__=='__main__':
    main()
