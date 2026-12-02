"""All-parameter affine certificates and first-hit cut profiles for the two-cycle slow gate."""
from collections import deque
from functools import lru_cache
from math import gcd
from itertools import combinations


class Form(tuple):
    """Coefficients of (ell, g, h, 1)."""
    def __add__(self, other):
        if isinstance(other, int):
            other = (0,0,0,other)
        return Form(a+b for a,b in zip(self,other))
    __radd__ = __add__
    def __neg__(self):
        return Form(-a for a in self)
    def __sub__(self,other):
        return self + (-other)
    def __rsub__(self,other):
        return (-self) + other
    def __mul__(self,n):
        return Form(n*a for a in self)
    __rmul__ = __mul__


E,G,H,Z = (Form(v) for v in ((1,0,0,0),(0,1,0,0),(0,0,1,0),(0,0,0,0)))
M = 2*E


def rows(x):
    # [lo,hi], potential value and the macro witness.
    return [
        (0,0,M+4,(E+2,0,E-1)),(1,1,M+3,(E+1,0,E-1)),
        (2,2,M,(M-1,)),(3,3,M+3,(E-2,0,1,0,E-1)),
        (4,E+1,M+4-x,(E+2-x,0,E-1)),(E+2,E+2,E,(E-1,)),
        (E+3,M-4,M+6,(0,M-x,x-E+2,0,E-1)),
        (M-3,M-3,M+5,(1,2,M-1)),(M-2,M-2,M+4,(0,2,M-1)),
        (M-1,M-1,M+5,(E+3,0,E-1)) ]


def feasible(ineq):
    """Necessary and sufficient for the parameter interval after relaxing g,h to reals."""
    def gcd_normal(v):
        v = Z+v
        scale = 0
        for x in v:
            scale = gcd(scale,abs(x))
        return Form(x//(scale or 1) for x in v)
    constraints = {gcd_normal(v) for v in ineq}
    for axis in (2,1):
        positive = [v for v in constraints if v[axis]>0]
        negative = [v for v in constraints if v[axis]<0]
        constraints = {v for v in constraints if v[axis]==0}
        for a in positive:
            for b in negative:
                constraints.add(gcd_normal((-b[axis])*a+a[axis]*b))
    lo,hi = 6,None
    for a,_,__,b in constraints:
        if a>0:
            lo=max(lo,-(b//a))
        elif a<0:
            hi=b//(-a) if hi is None else min(hi,b//(-a))
        elif b<0:
            return False
    return hi is None or lo<=hi


def certificate():
    # The variables g and h are the incoming gap and the new location of its
    # lower particle. Since j=h-g or h-g+m, all guards are affine.
    count = 0
    for g0,g1,val,_ in rows(G):
        for wrap in (0,1):
            j = H-G+wrap*M
            base = [G-g0,g1-G,H,M-1-H]
            for a,b,e in ((0,E-2,0),(E-1,E-1,1),(E,M-2,0),(M-1,M-1,1)):
                guards = base+[j-a,b-j]
                # After [j], h=0 leads back to X,e. For e=h=1 the pair is merged.
                tails = [([H,-H], Z+e, Z)]
                if e:
                    assert not feasible(guards+[H-1,1-H,val-(j+1)-1])
                # If h<e, then h=0, already treated. Otherwise we have 2 lower
                # points e and h. The next meaningful gate admits one of them to X.
                tails += [([H-e-1],H-e,(M if e else Z+1)),
                          ([H-e-1],M+e-H,M-H+1)]
                for guard2,dest,move in tails:
                    for lo,hi,fc,_ in rows(dest):
                        conditions=guards+guard2+[dest-lo,hi-dest,val-(j+1+move+fc)-1]
                        assert not feasible(conditions),(g0,g1,wrap,a,b,e,guard2,lo,hi)
                        count+=1

    # Symbolically replay the listed equality words. Track every affine branch
    # of the literal post-gate point map, with X encoded as M.
    def successors(point,j,guards):
        gs=guards+[point-M,M-point]
        for a,b,value in ((0,E-2,0),(E-1,E-1,1),(E,M-2,0),(M-1,M-1,1)):
            c=gs+[j-a,b-j]
            if feasible(c):
                yield Z+value,c
        gs=guards+[M-1-point]
        for wrap in (0,1):
            h=point+j-wrap*M
            for lo,hi,val in ((0,0,M),(1,M-1,h)):
                c=gs+[h-lo,hi-h]
                if feasible(c):
                    yield val,c
    for lo,hi,val,word in rows(G):
        guards=[G-lo,hi-G]
        curr=[(G,M,guards)]
        for j in word:
            j=Z+j
            assert not feasible(guards+[-j-1]) and not feasible(guards+[j-M])
            nxt=[]
            for x,y,c in curr:
                for p,c1 in successors(x,j,c):
                    for q,c2 in successors(y,j,c1):
                        nxt.append((p,q,c2))
            curr=nxt
        for p,q,c in curr:
            assert not feasible(c+[p-q-1]) and not feasible(c+[q-p-1])
        price=sum(word,Z)+len(word)
        assert not feasible(guards+[price-val-1]) and not feasible(guards+[val-price-1])
    return count


def pair_price(ell):
    m=2*ell
    def at(f,g):
        a,b,_,c=Z+f
        return a*ell+b*g+c
    def f(g):
        return next(at(v,g) for lo,hi,v,_ in rows(G) if at(lo,g)<=g<=at(hi,g))
    def dist(i,j):
        if i==j:return 0
        if max(i,j)==m:return f(min(i,j))
        return min((-i)%m+1+f((j-i)%m),(-j)%m+1+f((i-j)%m))
    return dist


def raw_check(ell):
    m=2*ell;n=3*ell
    rows0=[[(i+1)%m for i in range(m)]+[m+(i+1)%ell for i in range(ell)],
           [m]+list(range(1,m))+[0]*(ell-1)+[1]]
    rev={}
    for x,y in combinations(range(n),2):
        for r in rows0:
            rev.setdefault(tuple(sorted((r[x],r[y]))),[]).append((x,y))
    d={(i,i):0 for i in range(n)}
    q=deque(d)
    while q:
        p=q.popleft()
        for u in rev.get(p,()):
            if u not in d:
                d[u]=d[p]+1;q.append(u)
    price=pair_price(ell)
    for i,j in combinations(range(m+1),2):
        assert price(i,j)==d[i,j]
    return m*(m+1)//2


if __name__ == '__main__':
    print("Affine lower-bound branches:",certificate())
    print("Exact raw pair distances checked:",sum(raw_check(l) for l in range(6,51)))
