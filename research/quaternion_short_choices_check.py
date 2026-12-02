"""Replay each true first drop and compare to independent raw-pair distances."""
from collections import deque
from fractions import Fraction
from itertools import combinations

from dyadic_route_spectrum_check import pair_distances


def alignments(rows, controls):
    back = [[] for _ in rows[0]]
    for a in controls:
        for x,y in enumerate(rows[a]):
            back[y].append((x,a))
    paths = {0: ()}
    queue = deque([0])
    while queue:
        y = queue.popleft()
        for x,a in back[y]:
            if x not in paths:
                paths[x] = (a,)+paths[y]
                queue.append(x)
    return paths


class Replay:
    def __init__(self, rows, distance, live=None):
        self.rows = rows
        self.dist = distance
        self.live = set(range(len(rows[0]))) if live is None else set(live)
        self.max_ratio = 0
        self.cost = 0

    def drop(self, word, factor, lower=1):
        n = len(self.live)
        if self.dist is not None:
            cheapest = min(self.dist[x,y] for x,y in combinations(sorted(self.live),2))
            assert cheapest >= lower, (cheapest,lower)
            assert len(word)<=factor*cheapest, (len(word),factor,cheapest)
            self.max_ratio = max(self.max_ratio,Fraction(len(word),cheapest))
        self.cost += len(word)
        for t,a in enumerate(word,1):
            self.live = {self.rows[a][x] for x in self.live}
            assert len(self.live) == n - (t == len(word))
        return len(word)


def quaternion(m):
    L,ring = m//2-1,2*m
    points = range(4*m)
    def mul(x,y):
        i,e=x%ring,x//ring
        j,f=y%ring,y//ring
        return (i+(-j if e else j)+m*e*f)%ring + (e^f)*ring
    V,J=L,ring
    W=mul(V,J)
    common=(1,J,J,J)
    rows=[[mul(h,x) for x in points] for h in common]
    rows[2][0],rows[3][0]=mul(J,V),mul(J,W)
    paths=alignments(rows,(0,1))
    dist=pair_distances(rows)
    A=Replay(rows,dist)
    A.drop((3,),1)
    for _ in range(2*m-1):
        A.drop((1,0,3),3)
    assert A.live==set(range(ring))
    g=J
    A.drop((2,),1)
    for _ in range(m-1):
        word=(1,0,0,2)
        A.drop(word,2)
        for a in word:
            g=mul(common[a],g)
    assert A.live=={mul(g,i) for i in range(1,ring,2)}
    assert A.cost==10*m-5

    def peel(B,g,root,count,factor):
        for i in range(count-1):
            key=(root+2*i*L)%ring
            first=paths[mul(g,key)]+(2,)
            second=paths[mul(J,V)]+(2,)
            B.drop(first+second,factor,L+4)
            for a in first+second:
                g=mul(common[a],g)
        assert len(B.live)==1

    start=min(range(1,ring,2),key=lambda x:len(paths[mul(g,x)]))
    assert len(paths[mul(g,start)])<=2
    peel(A,g,start,m,2)
    assert A.cost<=10*m-5+2*(m-1)*(L+4)
    # The actual earlier cut and its original first peel.
    g=mul(J,V)
    cut={mul(g,(L*i)%ring) for i in range(m)}
    assert min(dist[x,y] for x,y in combinations(sorted(cut),2))==3
    assert len(paths[g])+1==L+4
    B=Replay(rows,dist,cut)
    remaining={(i*L)%ring for i in range(0,m,2)}
    for k in range(m//2):
        # First use J; after a V gate, remove the last common J with three Js.
        prefix=(1,) if k==0 else (1,1,1)
        for a in prefix:
            g=mul(common[a],g)
        while not any(mul(g,x)==0 for x in remaining):
            g=mul(1,g)
            prefix+=(0,)
        x,=[x for x in remaining if mul(g,x)==0]
        remaining.remove(x)
        word=prefix+(2,)
        assert len(word)<=10
        B.drop(word,10)
        g=mul(J,g)
    assert B.live=={mul(g,(i*L)%ring) for i in range(1,m,2)}
    peel(B,g,V,m//2,3)
    return A.cost,A.max_ratio,B.cost,B.max_ratio


def torus(q, exact):
    m=q*q
    L=m//2-1
    w,h=2*m,2*q
    pts=range(w*h)
    def add(x,y):
        return (x%w+y%w)%w + w*((x//w+y//w)%h)
    offsets=(1,w-1,w,(h-1)*w,0,0)
    V,W=L,w+L
    rows=[[add(shift,x) for x in pts] for shift in offsets]
    rows[4][0],rows[5][0]=V,W
    paths=alignments(rows,range(4))
    dist=pair_distances(rows) if exact else None
    hard=(m*L)%w
    assert dist is None or dist[0,hard]>=m+(m-1)*L
    A=Replay(rows,dist)
    g=0
    def updates(word):
        nonlocal g
        for a in word:
            g=add(g,offsets[a])
    def source(x,gate):
        return paths[add(g,x)]+(gate,)
    def parity(x):
        return x%w%2,x//w%2
    # Traverse a translation of a parity-class snake by physical distance two.
    for clas,gate in [((0,1),4),((1,1),5),((1,0),4)]:
        avail=[x for x in pts if parity(x)==clas]
        u=min(avail,key=lambda x:len(paths[add(g,x)]))
        for i in range(q):
            for k in (range(m) if i%2==0 else reversed(range(m))):
                x=add(u,2*k+2*i*w)
                word=source(x,gate)
                assert len(word)<=3
                A.drop(word,3)
                updates(word)
    H=[x for x in pts if parity(x)==(0,0)]
    assert A.live=={add(g,x) for x in H}
    u=min(H,key=lambda x:len(paths[add(g,x)]))
    x=u
    for i in range(q):
        for k in range(m):
            if i==q-1 and k==m-1:
                break
            gate=4 if k<m-1 else 5
            first=source(x,gate)
            updates(first)
            x=add(x,(V,W)[gate-4])
            second=source(x,gate)
            updates(second)
            x=add(x,(V,W)[gate-4])
            assert len(first+second)<=2*(L+2)
            A.drop(first+second,2,L+2)
    assert len(A.live)==1
    return A.cost,A.max_ratio if dist else None,dist[0,hard] if dist else None


def symmetric_example():
    """Use the subgroup algorithm, rather than either explicit geometric sweep."""
    from itertools import permutations
    perms=list(permutations(range(4)))
    index={p:i for i,p in enumerate(perms)}
    r=3*len(perms)
    def mul(x,y):
        p,q=perms[x//3],perms[y//3]
        return 3*index[tuple(p[j] for j in q)]+(x+y)%3
    inv=[next(y for y in range(r) if mul(x,y)==0) for x in range(r)]
    gens=[]
    for i in range(3):
        p=list(range(4))
        p[i],p[i+1]=p[i+1],p[i]
        gens.append(3*index[tuple(p)])
    gens.extend([1,2])
    hits=[3*index[(1,2,3,0)]+1,3*index[(1,0,2,3)]+2]
    rows=[[mul(g,x) for x in range(r)] for g in gens]
    for v in hits:
        row=list(range(r))
        row[0]=v
        rows.append(row)
    paths=alignments(rows,range(len(gens)))
    D=max(map(len,paths.values()))
    cool=min(len(paths[v]) for v in hits)
    def first_returns(alphabet):
        result={}
        queue=deque([(0,())])
        while queue:
            x,w=queue.popleft()
            if len(w)==5:
                continue
            for a,v in enumerate(alphabet):
                new=mul(x,v)
                nw=w+(a,)
                if new%3==0:
                    result.setdefault(new,nw)
                else:
                    queue.append((new,nw))
        result.pop(0,None)
        return result
    control=first_returns(gens)
    terminals=first_returns(hits)
    dist=pair_distances(rows)
    A=Replay(rows,dist)
    frame=0
    def push_word(src,hit):
        nonlocal frame
        align=paths[mul(frame,src)]
        for a in align:
            frame=mul(gens[a],frame)
        assert mul(frame,src)==0
        return align+(len(gens)+hit,)
    for z,hit in ((1,1),(2,0)):
        start=min(range(z,r,3),key=lambda x:len(paths[mul(frame,x)]))
        tree={start:[]}
        queue=deque([start])
        while queue:
            x=queue.popleft()
            for u in control:
                y=mul(x,u)
                if y not in tree:
                    tree[x].append(y)
                    tree[y]=[]
                    queue.append(y)
        order=[]
        def visit(x,depth):
            if not depth%2:
                order.append(x)
            for y in tree[x]:
                visit(y,depth+1)
            if depth%2:
                order.append(x)
        visit(start,0)
        assert len(order)==24
        for x in order:
            w=push_word(x,hit)
            assert len(w)<=17
            A.drop(w,17)
    assert A.live=={mul(frame,x) for x in range(0,r,3)}
    parent={0:None}
    queue=deque([0])
    while queue:
        y=queue.popleft()
        for h,commands in terminals.items():
            x=mul(y,inv[h])
            if x not in parent:
                parent[x]=commands
                queue.append(x)
    assert len(parent)==24
    for x,commands in reversed(list(parent.items())[1:]):
        seq=()
        for hit in commands:
            seq+=push_word(x,hit)
            x=mul(x,hits[hit])
        assert len(seq)<=5*(D+1)
        A.drop(seq,Fraction(5*(D+1),cool+2),cool+2)
    assert len(A.live)==1
    return A.cost,A.max_ratio



if __name__=='__main__':
    print('S4 x C3 generic subgroup route, length and maximum exact ratio:',*symmetric_example())
    for m in (16,64):
        print('four-row m, whole cost/max ratio, old-cut new cost/max ratio:',
              m,*quaternion(m))
    for q in (4,8):
        print('torus q, cost, exact max ratio and hard distance (BFS at q=4):',
              q,*torus(q,q==4))
