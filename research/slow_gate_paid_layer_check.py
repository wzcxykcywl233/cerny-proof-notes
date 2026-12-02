"""Compare exact suffix lengths, in raw letters, from E=Qb to reset."""
from argparse import ArgumentParser
from heapq import heappop, heappush
from pathlib import Path
import sys


def mask(points):
    return sum(1 << x for x in set(points))


def inverse_dist(start, finish, macros, cost0=0, lower=lambda s: 0):
    # Work only with nonempty inverse images; every forward trajectory to the
    # terminal target corresponds to a reverse chain of precisely the same cost.
    dist = {s: cost0 for s in start}
    previous = {}
    heap = []
    for s in start:
        heappush(heap,(cost0+lower(s),cost0,s))
    while heap:
        _,cost,s = heappop(heap)
        if cost != dist[s]:
            continue
        if finish & s == finish:
            seq=[]
            while s in previous:
                s,w=previous[s]
                seq.append(w)
            return cost,seq,len(dist)
        for w,pre in macros:
            cand=cost+len(w)
            new=0
            bits=s
            while bits:
                bit=bits & -bits
                new |= pre[bit.bit_length()-1]
                bits ^= bit
            if new and cand < dist.get(new,10**20):
                dist[new]=cand
                previous[new]=s,w
                heappush(heap,(cand+lower(new),cand,new))
    raise AssertionError('target not reached')


def prec(row):
    data=[0]*len(row)
    for i,x in enumerate(row):
        data[x] |= 1<<i
    return tuple(data)


def formula_route(ell, rows):
    m, k = 2*ell, ell-1
    B = {1,3*ell-1}
    E = set(rows[1])
    def gaps(*values):
        return bytes(a for j in values for a in [0]*j+[1])
    def image(points,word):
        for a in word:
            points={rows[a][x] for x in points}
        return points
    A = gaps(k,k,k,1,k,k,k)
    P = gaps(0,1,k,k)
    T = gaps(0,1,k,1,0,k,k,k,1,1,0,k,ell-2,3,0,k)
    S = image(E,A)
    assert image({2},A) == {1}
    for i in range(ell-6+1):
        expected = set(range(1,ell-4-i)) | {ell-3-i, m-1,m} | set(range(ell,m-3-i))
        assert S == expected, (ell,i,S,expected)
        if i != ell-6:
            S = image(S,P)
    assert image(S,T[:-1]) == B
    W = A + P*(ell-6) + T
    assert len(W) == 2*ell*ell+4*ell-1
    assert image(E,W)=={1}
    extra = bytes([1,0,1,1])
    assert image(B,extra)=={2} and image(E,extra)==E
    turns,rem=divmod(ell-6,4)
    pieces=[extra+A]+[4*P]*turns+[rem*P+T[:-1]]
    assert all(image(B,w) <= B and len(w)<=13*ell+23 for w in pieces)
    assert image(E,b''.join(pieces)) == B
    assert len(b''.join(pieces))+1 == len(W)+4


def one_macro(ell, rows):
    m,n = 2*ell,3*ell
    word=(1,)+(0,)*(m-1)+(1,)+(0,)*(ell-1)
    f=tuple(range(n))
    for letter in word:
        f=tuple(rows[letter][x] for x in f)
    B={1,n-1}
    assert {f[x] for x in B} == {n-1}
    both = tuple(f[rows[1][i]] for i in range(n))
    expected_both = {1: n-1, m: ell}
    for i in range(m+1):
        assert both[i] == expected_both.get(i,(i+ell-2)%m)
    assert {both[i] for i in B} == {n-1}
    if ell%2:
        alive=set(rows[1])
        for j in range(m):
            if alive <= B:
                break
            alive={both[x] for x in alive}
        assert alive <= B and j==m-1
    else:
        trapped={m} | set(range(0,m,2))
        assert all(f[x] in trapped and rows[1][x] in trapped for x in trapped)
    alive=set(rows[1])
    for j in range(m+1):
        if alive <= B:
            assert ell%4==1 and j==(3*ell-1)//2
            return
        alive={f[x]for x in alive}
    assert ell%4!=1


def even_four_words(e,r):
    m,n=2*e,3*e
    def word(w):
        f=list(range(n))
        for a in w:
            f=[r[a][x] for x in f]
        return f
    def compose(fs):
        f=list(range(n))
        for g in fs:
            f=[g[x] for x in f]
        return f
    b=r[1]
    U=word([1]+[0]*(m-1)+[1]+[0]*(e-1))
    H1=word([1,0,1]+[0]*(m-1))
    H2=word([1,0,0,1]+[0]*(m-2))
    B={1,n-1}
    assert all({f[x] for x in B}<=B for f in (b,U,H1,H2))
    from math import gcd
    g=gcd(e-2,m)
    if g==2:
        end=[H1,H1]
        captured={0,m-1}
    else:
        end=[H2,H2,H1,H1,H1]
        captured={0,m-2,m-1}
    H=compose(end)
    for i in range(m):
        assert H[i] in B if i in captured else H[i]==i
    K=compose([b,U]+end)
    active=set(b)
    for i in range(m//g+1):
        active={K[x] for x in active}
    assert active<=B


def audit(ell, orders, verbose=False):
    from binary_slow_gate_check import table, full_menu
    rows=table(ell)
    n,m=3*ell,2*ell
    E=mask(rows[1])
    B=mask([1,n-1])
    raw=[(bytes([i]),prec(row)) for i,row in enumerate(rows)]
    raw_cost,raw_seq,states=inverse_dist([1<<i for i in range(n)],E,raw)
    common_cost,_,_=inverse_dist([B],E,raw,1)
    assert common_cost==raw_cost
    prices = {3:(28,35,35),4:(48,50,50),5:(69,73,73),6:(95,105,104),
              7:(125,134,134),8:(159,176,167)}
    if ell in prices:
        assert raw_cost==prices[ell][0]
    raw_active=set(rows[1])
    for w in raw_seq:
        for a in w:
            raw_active={rows[a][x] for x in raw_active}
    assert len(raw_active)==1 and sum(map(len,raw_seq))==raw_cost
    def lower(s):
        down=bin(s & ((1<<m)-1)).count("1")
        upper=bool(s>>m)
        return ell*(m+1-down-upper)
    print('r/base,target',n,raw_cost,common_cost,flush=True)
    for order in orders:
        words={}
        full=full_menu(tuple(rows[i] for i in order))
        msize=len(full)
        for f,w in full:
            row=tuple(i-1 for i in f[1:n+1])
            if w and B & (1<<row[1]) and B & (1<<row[n-1]):
                words.setdefault(row,bytes(order[i] for i in w))
        del full
        restricted,seq,states=inverse_dist([B],E,[(w,prec(row)) for row,w in words.items()],1,lower)
        active=set(rows[1])
        for w in seq:
            for a in w:
                active={rows[a][x] for x in active}
        assert mask(active) & ~B == 0
        assert set(rows[1][x] for x in active)=={1}
        assert sum(map(len,seq))+1==restricted
        if ell in prices:
            assert restricted==prices[ell][1+order[0]]
        print('ell/order #menu #safe paid excess visited',ell,order,msize,len(words),restricted,restricted-raw_cost,states,flush=True)
        if verbose:
            print('path:', [''.join('ab'[a] for a in w) for w in seq],flush=True)
    return raw_cost

if __name__=='__main__':
    ap=ArgumentParser()
    ap.add_argument('--project',default=str(Path(__file__).resolve().parent))
    ap.add_argument('--ell',type=int,nargs='*',default=[3,4,5])
    ap.add_argument('--verbose',action='store_true')
    args=ap.parse_args()
    sys.path.insert(0,args.project)
    from binary_slow_gate_check import table
    for ell in range(3,61):
        rows=table(ell)
        one_macro(ell,rows)
        if ell>=6:
            formula_route(ell,rows)
    print('Raw and bounded preserving templates verified to ell=60',flush=True)
    for ell in range(4,102,2):
        even_four_words(ell,table(ell))
    print('Four-word suffixes verified on all even ell=4 through 100',flush=True)
    for ell in args.ell:
        audit(ell,[(0,1),(1,0)],args.verbose)
