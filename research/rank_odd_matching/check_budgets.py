#!/usr/bin/env python3
"""Independent integer checks for the bills in section 56. No DFA enumeration."""
from pathlib import Path
import re
here = Path(__file__).resolve().parent

def check_words():
    count = 0
    for name in ('Payments56','More56'):
        raw = (here/'lean'/(name+'.lean')).read_text()
        ones = re.findall(r'\((\d+)≤n ∧ m≤(\d+) ∧ (\d+)\*t\+(\d+)\*n≤L\+(\d+)\)',raw)
        twos = re.findall(r'\((\d+)≤n ∧ m≤(\d+) ∧ k≤(\d+) ∧ (\d+)\*t\+(\d+)\*s\+(\d+)\*n≤L\+(\d+)\)',raw)
        assert len(ones)==len(twos)==(15 if name=='Payments56' else 6)
        for a,b in zip(ones,twos):
            n,r,i,j,c = map(int,a)
            m,y,z,u,v,w,bill = map(int,b)
            assert (n,r,r-1)==(m,y,z) and r<=n
            assert (i,j,c)==(u+2*v,w+v,bill+v*(r-1))
            count += 1
    print('Verified',count,'pairs of single-word and two-word tests')
    for q,a,j,c in [(143,148,147,1105),(207,213,212,1836),(281,288,287,2629)]:
        assert a+j*q-c <= (q-1)**2 and j<=2*(q-1)
        assert a+j*(q-1)-c > (q-2)**2

def eleven(n,t,s,h=0):
    p = {10:s+n-9-h}
    for i in (9,8,7,6):
        p[i] = p[i+1]+t+n-(2*i-10)
    p[5] = p[6]+s+n-1
    y = s+p[10]
    z = y+p[9]+p[8]
    p[4] = p[5]+y+t+2*(n-1)
    p[3] = p[4]+z+s+2*(n-1)
    head = s+sum(p[i] for i in range(4,11))
    total = head+2*p[3]+p[5]+2*t+2*n-14+s+n-1
    assert total==41*t+33*s+73*n-405-19*h
    return total,head,p

def early(n,d,h=0):
    l = n-7-3*d
    price,head,p = eleven(n,1,d+2,h)
    assert head==12*d+30*n-133-8*h
    assert p[3]==9*d+17*n-66-5*h
    third = head+2*p[3]+p[5]+12*(l+1)+n
    assert third==83*n-4*d-359-19*h
    return price,third

def baseline(n,d):
    a,_ = early(n,d)
    if d>(n-11)//2+1:
        return min(a,80*n-352)
    if d>(n-11)//3+1:
        return min(a,(404*n-1900)//5) if n>=64 else a
    l=n-7-3*d
    if not (n>=64 and 0<=l<d):
        return a
    best=min(a,early(n,d)[1])
    if n in (77,79) and 19<=d<=23:
        k,L=d-1,n-12
        assert l<k and k+l+1<=L and n+l+1<L+k+11
        best=min(best,max(early(n,d,2)[1],32*d+71*n-287))
    if n==78 and d>=20:
        k,L=d-1,62
        assert l<k and k+l+1<=L and n+l+1<L+k+11
        for h in (0,6):
            _,head,p=eleven(n,1,d+2,h)
            assert head+p[3]+55*d+6<=5921
            assert p[4]+29*d<=p[3]+3*d
            assert 2*(p[4]+n)+p[5]+p[7]+p[9]+d+2<=2*p[3]+3*d+1
            assert head+2*p[3]+3*d+n<=5921
            assert (early(n,d,h)[1] if h else head+2*p[3]+8*(l+1)+n)<=5921
        best=min(best,5921)
    return best

def check():
    check_words()
    for n in (11,78,79,88,100,150):
        for t in (0,1,33):
            for s in (0,2,19,100):
                eleven(n,t,s)
    bills=[early(88,d)[0] for d in range(21,27)]
    assert bills==[6819,6852,6885,6918,6951,6984]
    print('Pending88:',bills)
    for n in range(11,89):
        bounds=[baseline(n,d) for d in range(n-9)]
        assert max(bounds)<=((n-1)**2 if n>=79 else 6083), (n,max(bounds))
        if n<=77:
            assert max(bounds)<=5928,(n,max(bounds))
        if n==78:
            gaps={d:b-5929 for d,b in enumerate(bounds) if b>5929}
            assert gaps=={17:28,18:61,19:94},gaps
            print('Gaps using the archived routes at 78:',gaps)
        if n>=79:
            print('n =',n,'maximum route bound',max(bounds),'budget',(n-1)**2)
if __name__=='__main__':
    check()
