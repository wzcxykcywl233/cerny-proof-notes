"""Exact independent checks of two-circle menu identities, sign choices, and actual route."""
from collections import Counter, deque
from itertools import product
from math import gcd
from random import Random

rng = Random(25729)
totals = Counter()
def card(x):
    return bin(x).count('1')

def perm(p,q):
    return tuple((i+1)%p for i in range(p))+tuple(p+(i+1)%q for i in range(q))

def pre(row,x):
    return sum(1<<i for i,j in enumerate(row) if x&(1<<j))

def img(row,x):
    z=0
    for i,j in enumerate(row):
        if x&(1<<i):
            z |= 1<<j
    return z

def check_fixture(p,q,rows,sets,trace=False):
    n=p+q
    allmask=(1<<n)-1
    high=allmask^((1<<p)-1)
    a=perm(p,q)
    alphabet=(a,)+rows
    def profile(y): return (card(y),card(y&high))
    m=len(rows)
    ut=sum(sum(r[i]>=p for i in range(p)) for r in rows)
    vt=sum(sum(r[i]<p for i in range(p,n)) for r in rows)
    dt=ut-vt
    if dt<=0 or vt==0:
        return
    # independent uniform marginals: sum of independently uniform residues
    # (multiplicities hold the exact integer probabilities).
    weights=Counter(i+j for i in range(p) for j in range(q))
    apowers=[tuple(range(n))]
    for h in range(1,max(weights)+1):
        apowers.append(tuple(a[z] for z in apowers[-1]))
    menu=[(r,h,tuple(apowers[h][j] for j in row),w)
          for r,row in enumerate(rows) for h,w in weights.items()]
    def dnum(k,y): return y*p-(k-y)*q
    def choices(Y):
        k,y=profile(Y)
        d=dnum(k,y)
        res=[]
        EU=EJ=0
        for r,h,row,w in menu:
            T=pre(row,Y)
            kt,yt=profile(T)
            U,J=kt-k,yt-y
            EU+=w*U
            EJ+=w*J
            res.append((U,J,T,r,h,w))
        assert EU==dt*d and EJ==-vt*d
        totals['identity targets']+=1
        direct=[z for z in res if z[0]<0]
        if direct:
            totals['direct ordinary drops']+=1
        elif d>0:
            S=sum(-z[1]*z[5] for z in res if z[0]==0)
            assert S>=(vt-y*dt)*d
            totals['positive drift without direct drop']+=1
            if 2*k*dt<=vt:
                best=max(-z[1] for z in res if z[0]==0)
                assert best*m*p*q >= (vt-k*dt)*d and best>=1
                totals['qualified neutral contractions']+=1
        elif d<0:
            raise AssertionError('negative drift did not produce a smaller set')
        elif any(z[0] for z in res):
            raise AssertionError('zero mean unbalanced')
        elif any(z[1] for z in res):
            assert any(z[1]<0 for z in res)
            totals['exact equilibrium mixed']+=1
        else:
            totals['exact equilibrium blind']+=1
        return res

    for Y in sets:
        choices(Y)
    if not trace: return

    def one_level(Y):
        k,y=profile(Y)
        assert k and 2*k*dt<=vt
        start=Y
        depth=0
        while True:
            res=choices(Y)
            direct=[z for z in res if z[0]<0]
            if direct:
                z=direct[0]
                return z[2],depth+1+z[4]
            neutral=[z for z in res if z[0]==0 and z[1]<0]
            if neutral:
                z=min(neutral,key=lambda z:z[1])
                Y=z[2]
                depth+=1+z[4]
                continue
            assert dnum(*profile(Y))==0 and all(z[0]==z[1]==0 for z in res)
            wanted=profile(Y)
            queue=deque([(Y,0)]); seen={Y}
            while queue:
                X,j=queue.popleft()
                if any(profile(pre(r,X))!=wanted for r in rows):
                    Y=X
                    assert 0<j<=n-1
                    depth+=j
                    totals['actual blind escape']+=1
                    break
                for r in alphabet:
                    T=pre(r,X)
                    if T not in seen:
                        assert profile(T)==wanted
                        seen.add(T);queue.append((T,j+1))
            else:
                raise ValueError(f'target {start} unavoidably blind')
    for start in sets:
        k,_=profile(start)
        if 2*k*dt>vt: continue
        Y=start
        while Y:
            T,depth=one_level(Y)
            assert card(T)<card(Y)
            assert depth <= n+(card(Y)+3)*(n-1)
            totals['actual ordinary levels']+=1
            Y=T
        totals['actual avoidances']+=1

def strong_sync(p,q,rows):
    n=p+q
    a=perm(p,q)
    rr=(a,)+rows
    reached={0}
    for _ in range(n):
        reached|={r[i] for i in tuple(reached) for r in rr}
    if len(reached)!=n: return False
    back={0}
    for _ in range(n):
        back|={i for i in range(n) for r in rr if r[i] in back}
    if len(back)!=n: return False
    # Every unordered pair joins if the table synchronizes.
    merged={(i,i) for i in range(n)}
    for _ in range(n*n):
        old=len(merged)
        merged|={(i,j) for i in range(n) for j in range(i+1,n)
                 if any(tuple(sorted((r[i],r[j]))) in merged for r in rr)}
        if len(merged)==old: break
    return len(merged)==n*(n+1)//2

if __name__=='__main__':
    for p,q in ((2,2),(2,3)):
        n=p+q
        for row in product(range(n),repeat=n):
            check_fixture(p,q,(row,),range(1,(1<<n)-1))
    for p,q,shots in ((3,3,30),(5,5,50),(8,8,70),(9,12,60),(18,21,12)):
        n=p+q
        for case in range(shots):
            f=list(range(n));rng.shuffle(f)
            # A uniform permutation gives equal crossing counts. Move the image of
            # one low source within the low block into the high block, producing +1.
            same=[i for i in range(p) if f[i]<p]
            if not same: continue
            f[rng.choice(same)]=rng.randrange(p,n)
            rows=(tuple(f),)
            if case%4==0:
                g=list(range(n));rng.shuffle(g)
                rows+=(tuple(g),)
            sets={1<<i for i in range(n)}
            for _ in range(30):
                k=rng.randint(1,max(1,n//3))
                sets.add(sum(1<<i for i in rng.sample(range(n),k)))
            if gcd(p,q)>1:
                for _ in range(6):
                    aa=p//gcd(p,q);bb=q//gcd(p,q)
                    sets.add(sum(1<<i for i in rng.sample(range(p),aa)+rng.sample(range(p,n),bb)))
            check_fixture(p,q,rows,sets,trace=strong_sync(p,q,rows))
    print(dict(sorted(totals.items())))
