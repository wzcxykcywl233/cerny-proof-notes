"""Replay inverse growth from an observed balanced row on two jointly rotated cycles."""
import random
from collections import deque
from math import gcd

def verify(p,q,e,seed):
    n=p+q;full=(1<<n)-1;C=(1<<p)-1
    rng=random.Random(seed)
    a=[(i+1)%p for i in range(p)]+[p+(i+1)%q for i in range(q)]
    # Start with a permutation exchanging e distinct states in each direction, followed
    # by independent random shuffles in the destination circles.
    b=list(range(n))
    for u,v in zip(rng.sample(range(p),e),rng.sample(range(p,n),e)):b[u],b[v]=b[v],b[u]
    c=list(range(p));u=list(range(p,n));rng.shuffle(c);rng.shuffle(u);shuffle=c+u
    b=[shuffle[i] for i in b]
    # f moves all inputs one position towards state 0 (in the linear order), supplying
    # a genuine raw reset in finite time and a positive net count on C.
    f=[max(0,i-1) for i in range(n)]
    rows=[a,b,f]
    def count(S):return bin(S).count('1')
    def d(S):return p*count(S&~C)-q*count(S&C)
    def pull(S,row):return sum(1<<i for i,v in enumerate(row) if (1<<v)&S)
    inv=[[pull(S,r) for S in range(1<<n)] for r in rows]
    def prep(S,rev):
        for letter in rev:S=inv[letter][S]
        return S
    def menu(S,z):
        return [(prep(S,[0]*i+[z]),[0]*i+[z]) for i in range(n-1)]
    def grow(S):
        k=count(S);steps=[];h=max(0,p*q-(p+q)*e);t=1
        while h**t*p*q>=gcd(p,q)*(p*q)**t:t+=1
        for _ in range(t):
            if d(S)<=0:break
            choices=menu(S,1);T,v=max(choices,key=lambda kv:count(kv[0]))
            if count(T)>k:return T,steps+v
            old=d(S);S,v=min(choices,key=lambda kv:d(kv[0]))
            assert count(S)==k and p*q*d(S)<=old*(p*q-e*n)
            steps+=v
        assert d(S)<=0
        if d(S)==0:
            todo=deque([(S,[])]);visited={S};exit_step=None
            while not exit_step:
                U,path=todo.popleft()
                for z in range(3):
                    T=inv[z][U]
                    if count(T)!=k or d(T):exit_step=U,path,z;break
                    if T not in visited:visited.add(T);todo.append((T,path+[z]))
            U,path,z=exit_step;assert len(path)+1<=n-2
            choices=menu(U,z);T,v=max(choices,key=lambda kv:count(kv[0]))
            if count(T)>k:return T,steps+path+v
            S,v=min(choices,key=lambda kv:d(kv[0]));assert d(S)<0 and count(S)==k
            steps+=path+v
        T,v=max(menu(S,2),key=lambda kv:count(kv[0]));assert count(T)>k
        return T,steps+v
    tested=0;longest=0
    for S in range(1,full):
        if n>=12 and S%13:continue
        T,v=grow(S);assert prep(S,v)==T and count(T)>count(S)
        tested+=1;longest=max(longest,len(v))
    for target in range(n):
        S=1<<target;w=[]
        while S!=full:S,v=grow(S);w+=v
        assert prep(1<<target,w)==full
    return p,q,e,tested,longest
if __name__=='__main__':
    for p,q,e in [(3,3,2),(4,5,3),(5,6,3),(6,7,3),(7,7,3),(5,7,2)]:
        print(verify(p,q,e,499+p))
