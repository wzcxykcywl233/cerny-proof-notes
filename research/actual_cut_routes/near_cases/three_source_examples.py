"""Replay actual original words for the three-source, one-step-short family."""
from heapq import heappush, heappop
from itertools import combinations, product
from math import gcd


def compose(row, following):
    return tuple(following[x] for x in row)


def evaluate(letters, word):
    row=tuple(range(len(letters[0])))
    for letter in word:
        row=compose(row,letters[letter])
    return row


def family(sizes):
    prefix=0;marks=[];p=[]
    for s in sizes:
        marks.append(prefix)
        p.extend(prefix+(x+1)%s for x in range(s))
        prefix+=s
    r=prefix;S=tuple(range(r));p=tuple(p)
    f=S+tuple(marks)
    a=tuple(r+marks.index(x) if x in marks else x for x in p)
    a=a+tuple(a[x] for x in marks)
    b=S+tuple(marks[(i+1)%3] for i in range(3))
    c=S+(r,marks[1],marks[2])
    return (f,a,b,c),p,tuple(marks)


def check(sizes):
    assert all(gcd(i,j)==1 for i,j in combinations(sizes,2))
    letters,p,marks=family(sizes); r=sum(sizes);S=tuple(range(r));f=letters[0]
    def projected(w):
        return tuple(f[x] for x in evaluate(letters,w)[:r])
    for n in (0,1,2):
        assert all(len(set(projected(w)))==r for w in product(range(4),repeat=n))
    cheapest=(1,3,2,0);gate=(1,2,0);cheap=(1,0)
    head=evaluate(letters,cheapest)[:r];zz=evaluate(letters,gate)[:r]
    assert head.count(marks[0])==0 and head.count(marks[1])==2
    assert set(zz)==set(S)
    start=(marks[0],marks[1],0)
    dist={start:4};words={start:cheapest}
    todo=[(4,start)]
    while todo:
        cost,key=heappop(todo)
        if cost!=dist[key]: continue
        x,y,q=key
        for nextrow,step,bump in [(p,cheap,0),(zz,gate,1)]:
            if bump+q>3: continue
            t=(nextrow[x],nextrow[y],q+bump)
            if cost+len(step)<dist.get(t,10**6):
                dist[t]=cost+len(step);words[t]=words[key]+step
                heappush(todo,(dist[t],t))
    ceiling=4+3*(3+2*(3*r-2))+2*(2*r-2)
    available=sorted((d,x,y,words[(x,y,k)]) for (x,y,k),d in dist.items() if d<=ceiling)
    T={marks[-1]};suffix=();stages=0
    while len(T)<r:
        arc=next((arc for arc in available if arc[1] not in T and arc[2] in T),None)
        assert arc is not None,(sizes,T)
        _,_,_,w=arc;v=evaluate(letters,w)[:r]
        bigger={x for x in S if v[x] in T}
        assert len(bigger)==len(T)+1
        T=bigger;suffix=w+suffix;stages+=1
    route=(0,)+suffix
    assert len(set(evaluate(letters,route)))==1
    # All allowed source/target cuts have an incoming pair; check strong
    # connectivity on the actual marked seed graph directly.
    for start in S:
        seen={start}
        for _ in S:
            seen |= {y for _,x,y,_ in available if x in seen}
        assert len(seen)==r
    return sizes,len(route),stages,max(d for d,_,_,_ in available)


if __name__=='__main__':
    for s in [(1,1,4),(1,3,4),(2,3,5),(3,4,5),(3,5,7),(5,7,8)]:
        print(check(s))
