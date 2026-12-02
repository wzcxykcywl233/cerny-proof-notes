"""Check cut signs and recover routes from changing true inverse images."""
from collections import deque
from itertools import product
import random

DRIFT = ((-1,0,1,1,-1), (-1,1,-1,1,0), (-1,1,1,-1,0),
         (0,-1,1,-1,1), (0,1,-1,-1,1), (1,-1,-1,0,1))
HEIGHT = (0,2,3,4,6)


def local_rows():
    rows = []
    for d in DRIFT:
        a = list(range(5))
        missing = [x for x,v in enumerate(d) if v < 0]
        doubled = [x for x,v in enumerate(d) if v > 0]
        for x,y in zip(missing,doubled):
            a[x] = y
        rows.append(a)
    return rows


def menu(m, prices, shuffle, seed):
    rng = random.Random(seed)
    k = 5**m
    table = []
    for j in range(m):
        step = 5**j
        for start in range(0,k,5*step):
            labels = [start+x*step for x in range(5)]
            for local in local_rows():
                row = list(range(k))
                for x,y in enumerate(local):
                    row[labels[x]] = labels[y]
                if shuffle:
                    rng.shuffle(row)
                table.append((row,prices[j]))
    return table


def route(k, table, target, cap):
    S = {target}
    suffix = []
    stages = []
    while len(S) < k:
        h = len(S)
        candidates = []
        for i,(row,p) in enumerate(table):
            if p <= cap(h):
                T = {x for x in range(k) if row[x] in S}
                if len(T) > h:
                    candidates.append((p,-len(T),i,T))
        assert candidates
        p,_,i,S = min(candidates)
        suffix.append(i)
        stages.append((h,p))
    forward = set(range(k))
    for i in reversed(suffix):
        forward = {table[i][0][x] for x in forward}
    assert forward == {target}
    return stages


def raw_table(m, delay):
    k = 5**m
    size = k + 5*(delay-1)
    stride = k//5
    labels = [i*stride for i in range(5)]
    def lane(i,s):
        return k+i*(delay-1)+s-1
    home = list(range(k))+[labels[i] for i in range(5) for _ in range(delay-1)]
    rows = [home]
    macros = []
    for action,_ in menu(m,[1]*m,False,0)[:-6]:
        rows.append([action[x] for x in home])
        macros.append((len(rows)-1,))
    # Advance one level without ever crossing between the five large blocks.
    a = list(range(size))
    for i,label in enumerate(labels):
        a[label]=lane(i,1)
        for j in range(1,delay-1):
            a[lane(i,j)]=lane(i,j+1)
    rows.append(a)
    tick = len(rows)-1
    for local in local_rows():
        finish = home[:]
        for i in range(5):
            finish[lane(i,delay-1)] = labels[local[i]]
        rows.append(finish)
        macros.append((tick,)*(delay-1)+(len(rows)-1,))
    return k, rows, macros


def eval_word(rows, x, w):
    for a in w:
        x=rows[a][x]
    return x


def raw_check(m,delay,all_targets=False):
    k,rows,macros = raw_table(m,delay)
    specs = [([eval_word(rows,x,w) for x in range(k)],len(w)) for w in macros]
    assert specs == menu(m,[1]*(m-1)+[delay],False,0)
    price = lambda h: delay if h%(k//5)==0 else 1
    for target in range(k) if all_targets else (0,k//2,k-1):
        stages=route(k,specs,target,price)
        assert 1+sum(p for _,p in stages)<=1+k-5+4*delay
    # Direct shortest physical travel from all foreign core sources into each block.
    for b in range(5):
        start=[x for x in range(k) if x//(k//5)!=b]
        dist={x:0 for x in start}
        q=deque(start)
        while q:
            x=q.popleft()
            for a in rows:
                y=a[x]
                if y not in dist:
                    dist[y]=dist[x]+1
                    q.append(y)
        assert min(dist[x] for x in range(k) if x//(k//5)==b)==delay
    return len(rows[0])


def main():
    rows=local_rows()
    for d,a in zip(DRIFT,rows):
        assert tuple(a.count(i)-1 for i in range(5))==d
        assert sum(x*y for x,y in zip(d,HEIGHT))>0
    for mask in range(1,31):
        sums=[sum(v[i] for i in range(5) if mask>>i & 1) for v in DRIFT]
        assert min(sums)<0<max(sums)
    counted=0
    for m in (1,2,3):
        k=5**m
        prices=[2**(j+1)+j for j in range(m)]
        def cap(h):
            j=0
            while h%5==0:
                h//=5
                j+=1
            return prices[j]
        budget=sum(cap(h) for h in range(1,k))
        assert budget==4*sum(5**(m-1-j)*p for j,p in enumerate(prices))
        for seed in range(4):
            acts=menu(m,prices,True,seed)
            for q in (range(k) if k<=25 else (0,1,k//2,k-1)):
                st=route(k,acts,q,cap)
                assert sum(p for _,p in st)<=budget
                counted+=1
    sizes=[raw_check(2,p,True) for p in (2,3,8,35)]
    sizes.extend(raw_check(3,p) for p in (2,17,45))
    print("30 signed cuts checked;",counted,"real routes with permuted sources;",
          "delayed original state counts",sizes)


if __name__=="__main__":
    main()
