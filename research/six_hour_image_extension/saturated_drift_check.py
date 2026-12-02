"""Replay strictly decreasing weighted routes, including near-saturation bands."""
from collections import Counter, deque
from itertools import combinations
from random import Random
from profile_avoidance_whole_route_check import card,pre,img,perm,strong_sync

rng=Random(571227)
counts=Counter()

def sample_row(p,q,v):
    f=[None]*(p+q);n=p+q
    o=0;d=p
    outlo=list(range(1,p))
    outhi=list(range(p,n))+[d]
    rng.shuffle(outlo);rng.shuffle(outhi)
    vals=outlo[:v]+outhi[:q-v];rng.shuffle(vals)
    f[p:]=vals
    vals=outlo[v:]+outhi[q-v:];rng.shuffle(vals)
    f[:p]=vals
    return tuple(f)

def fixture(p,q,v):
    n=p+q; a=perm(p,q);h=q-v
    for _ in range(25):
        f=sample_row(p,q,v)
        if strong_sync(p,q,(f,)): break
    else: raise AssertionError("missing synchronizing sample")
    counts['synchronizing tables']+=1
    high=((1<<q)-1)<<p
    def prof(Y): return card(Y),card(Y&high)
    def W(Y):
        k,y=prof(Y)
        return k*v+y
    def macro(Y):
        T=Y
        for i in range(n-1):
            yield pre(f,T),'f'+'a'*i
            T=pre(a,T)
    def escaped(Y,score):
        target=score(Y)
        queue=deque([(Y,'')]);seen={Y}
        while queue:
            T,suffix=queue.popleft()
            m=list(macro(T))
            if any(score(Z)!=target for Z,_ in m):
                assert len(suffix)<=n-1
                return m,suffix
            for raw,c in ((a,'a'),(f,'f')):
                Z=pre(raw,T)
                assert score(Z)==target
                if Z not in seen:
                    seen.add(Z);queue.append((Z,c+suffix))
        raise AssertionError("no escape")
    def move(Y):
        k,y=prof(Y)
        if y<=h or y>=v:
            counts['boundary moves']+=1
            m,suffix=escaped(Y,W)
            return min(((Z,w+suffix) for Z,w in m if W(Z)<W(Y)),key=lambda z:len(z[1]))
        d=y*p-(k-y)*q
        if d==0:
            counts['equilibrium middle decisions']+=1
            m,suffix=escaped(Y,prof)
        else:
            m=list(macro(Y));suffix=''
        lower=[(Z,w+suffix) for Z,w in m if card(Z)<k]
        if lower: return min(lower,key=lambda z:len(z[1]))
        neutr=[(Z,w+suffix) for Z,w in m if card(Z)==k and prof(Z)[1]<y]
        assert neutr
        Z,w=min(neutr,key=lambda z:(prof(z[0])[1],len(z[1])))
        if d>0:
            assert (y-prof(Z)[1])*p*q >= (v-y)*d
            counts['logistic neutral contractions']+=1
        return Z,w
    # Use every singleton and many target profiles of size at most half.
    targets={1<<i for i in range(n)}
    for _ in range(90):
        k=rng.randint(1,n//2)
        targets.add(sum(1<<i for i in rng.sample(range(n),k)))
    for Y in targets:
        base=Y;k0=card(Y);seen=set();up=down=boundary=0
        while Y:
            assert prof(Y) not in seen
            seen.add(prof(Y))
            k,y=prof(Y)
            assert k<=k0+1
            Z,w=move(Y);T=Y
            for c in reversed(w):
                T=pre(a if c=='a' else f,T)
            assert T==Z and W(Z)<W(Y) and len(w)<=2*n
            k1,_=prof(Z)
            if k1>k:
                assert y>v and k1==k+1
                up+=1
            if k1<k: down+=k-k1
            if y<=h or y>=v: boundary+=1
            Y=Z
        assert down==k0+up and boundary<=2*(h+1)*(k0+2)
        counts['complete avoidance routes']+=1
        counts['strict steps replayed']+=len(seen)
        counts['true cardinality rises']+=up
    # Small-fibre prepending through the entire original reset word.
    word=''; rows=(a,f); F=tuple(range(n))
    while len(set(F))>1:
        counts['prefix rank drops']+=1
        s=min(set(F),key=F.count)
        Y=sum(1<<i for i,j in enumerate(F) if j==s)
        u=''
        while Y:
            Y,t=move(Y);u=t+u
        U=tuple(range(n))
        for c in u:
            row=a if c=='a' else f
            U=tuple(row[i] for i in U)
        F1=tuple(F[i] for i in U)
        assert s not in set(F1) and len(set(F1))<len(set(F))
        F=F1;word=u+word
    result=(1<<n)-1
    for c in word: result=img(a if c=='a' else f,result)
    assert card(result)==1
    counts['complete original reset words']+=1

if __name__=='__main__':
    for p,q,v in ((5,3,3),(9,5,4),(11,6,5),(13,8,6),(20,13,10),(25,14,13)):
        for _ in range(5): fixture(p,q,v)
    print(dict(sorted(counts.items())))
