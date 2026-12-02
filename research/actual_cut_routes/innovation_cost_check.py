"""Recover a single priced reset from real substitution families.
All linear independence tests are exact over Q, using normalized integer rows.
"""
from functools import reduce
from math import gcd
import random


def primitive(v):
    divisor=reduce(gcd,v,0)
    if divisor==0:return list(v)
    return [x//divisor for x in v]


class Basis:
    def __init__(self):
        self.rows={}

    def add(self,vec):
        v=list(vec)
        for i,p in sorted(self.rows.items()):
            if v[i]:
                a,b=v[i],p[i]
                v=primitive([b*x-a*y for x,y in zip(v,p)])
        if not any(v):return False
        i=next(i for i,x in enumerate(v) if x)
        if v[i]<0:v=[-x for x in v]
        self.rows[i]=primitive(v)
        return True


def column(row,v):
    return [v[i] for i in row]


def signed(families,prices,weights,S,base):
    k=len(weights);m=sum(weights)
    h=[m*(i in S)-sum(weights[i] for i in S) for i in range(k)]
    B=Basis();assert B.add(h)
    records=[(h,())]
    order=sorted(range(len(families)),key=lambda j:prices[j])
    labels=[]
    while True:
        found=False
        for j in order:
            for a,row in enumerate(families[j]):
                for v,w in records:
                    y=column(row,v)
                    if B.add(y):
                        labels.append((j,[a-b for a,b in zip(y,v)]))
                        seq=((j,a),)+w
                        if sum(p*q for p,q in zip(weights,y)):
                            assert len(labels)<=k-1
                            for p in set(prices):
                                if p>base:
                                    check=Basis()
                                    for jj,diff in labels:
                                        if prices[jj]>=p:assert check.add(diff)
                            return h,seq
                        records.append((y,seq));found=True;break
                if found:break
            if found:break
        assert found,"the chosen core subalphabet failed the expansion test"


def recover(families,weights,h,seq):
    # Use unnormalised positive sums for the suffix means.
    lasts=[h]
    for j,_ in reversed(seq):
        v=lasts[-1]
        lasts.append([sum(v[a[i]] for a in families[j]) for i in range(len(v))])
    target=lasts[::-1]
    mu=list(weights);out=[];positive=False
    for p,(j,a0) in enumerate(seq):
        scores=[sum(mu[i]*target[p+1][a[i]] for i in range(len(mu))) for a in families[j]]
        if positive or max(scores)>0:
            pick=max(range(len(scores)),key=scores.__getitem__);positive=True
            assert scores[pick]>0
        else:
            assert min(scores)==max(scores)==0
            pick=a0
        a=families[j][pick];out.append((j,pick))
        new=[0]*len(mu)
        for i in range(len(mu)):new[a[i]]+=mu[i]
        mu=new
    assert positive and sum(x*y for x,y in zip(mu,h))>0
    return out


def price_bound(families,prices,k,base):
    total=(k-1)*base;prev=base
    for p in sorted({v for v in prices if v>base}):
        B=Basis()
        for fam,c in zip(families,prices):
            if c>=p:
                for a in fam:
                    for i in range(k):B.add([int(a[x]==i)-int(x==i) for x in range(k)])
        total+=(p-prev)*min(k-1,len(B.rows));prev=p
    return total


def solve(families,prices,weights,base=1):
    k=len(weights)
    for fam in families:
        for t in range(k):
            assert sum(weights[x] for row in fam for x in range(k) if row[x]==t)==len(fam)*weights[t]
    L=price_bound(families,prices,k,base)
    S={max(range(k),key=weights.__getitem__)};word=[];counts=[]
    while len(S)<k:
        h,seq=signed(families,prices,weights,S,base)
        ext=recover(families,weights,h,seq)
        amt=sum(prices[j] for j,a in ext)
        assert amt<=L
        old=sum(weights[i] for i in S)
        for j,a in reversed(ext):
            row=families[j][a];S={i for i in range(k) if row[i] in S}
        assert sum(weights[i] for i in S)>old
        word=ext+word;counts.append(amt)
    X=set(range(k))
    for j,a in word:X={families[j][a][x] for x in X}
    assert len(X)==1 and sum(counts)<=(sum(weights)-max(weights))*L
    return word,counts,L


def pair_family(k,pairs):
    rows=[list(range(k)),list(range(k))]
    for a,b in pairs:
        rows[0][b]=a;rows[1][a]=b
    return rows


def physical(k,families,support,delays,word):
    # Release rows fix all states outside their phase that can be occupied.
    lanes={};last=k
    for j,(E,h) in enumerate(zip(support,delays)):
        for i in E:
            lanes[j,i]=list(range(last,last+h));last+=h
    initial=set(range(last))
    # The original one-letter retraction sends all waiting states to core 0.
    X={x if x<k else 0 for x in initial};paid=1
    for j,a in word:
        E=support[j];h=delays[j];act=families[j][a]
        if h:
            enter={i:lanes[j,i][0] for i in E}
            X={enter.get(x,x) for x in X};paid+=1
            advance={p:q for i in E for p,q in zip(lanes[j,i],lanes[j,i][1:])}
            for _ in range(h-1):
                X={advance.get(x,x) for x in X};paid+=1
            release={lanes[j,i][-1]:act[i] for i in E}
            X={release.get(x,x) for x in X}
        else:
            X={act[x] for x in X}
        paid+=1
    assert len(X)==1 and paid<=1+(k-1)*(last-1)
    return last,paid


if __name__=="__main__":
    rng=random.Random(50104);total=0;example=None
    for k in range(5,17):
        for trial in range(10):
            order=list(range(k));rng.shuffle(order)
            pairs=[[(order[i],order[(i+1)%k]),(order[(i+2)%k],order[(i+3)%k])] for i in range(k)]
            # A connected chain of optional single-pair gates guarantees synchronizability
            # in tests 1..9. Test 0 uses exclusively simultaneous two-pair gates.
            if trial:pairs += [[(order[i],order[i+1])] for i in range(k-1)]
            fams=[pair_family(k,p) for p in pairs]
            support=[{x for pair in p for x in pair} for p in pairs]
            delays=[rng.randrange(1,7) for p in pairs]
            if trial%3==1:delays[0]=0
            word,counts,L=solve(fams,[d+1 for d in delays],[1]*k)
            n,paid=physical(k,fams,support,delays,word);total+=1
            if (trial,k)==(0,12):example=(k,n,paid,L,counts)
    print("independently replayed original reset routes",total,"two-pair-only example",example)
