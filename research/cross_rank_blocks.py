"""Replay the short cross-orbit merging words and moving block-density steps."""
from collections import deque
from itertools import combinations, permutations
from math import gcd
from random import Random

from cross_rank_clock import cost


def advance(x, table, word):
    for letter in word:
        x = table[letter][x]
    return x


def rotations(p, q):
    n = p+q
    return [tuple((x+1)%p if x < p else x for x in range(n)),
            tuple(x if x < p else p+(x-p+1)%q for x in range(n))]


def cross_word(table, p, q):
    n = p+q
    circle = [0]*p + [1]*q
    size = (p, q)
    start = (0, p)
    index = [p, q]
    edges = {}
    def block(x):
        i = circle[x]
        return i,(x-start[i])%index[i]
    def robust():
        blocks={}
        for x in range(n):
            blocks.setdefault(block(x),set()).add(x)
        for vertices in blocks.values():
            for missing in (None,*vertices):
                left=vertices-{missing}
                if not left:
                    continue
                reached={next(iter(left))}
                while True:
                    old=len(reached)
                    for x,y in edges:
                        if x in reached and y in left: reached.add(y)
                        if y in reached and x in left: reached.add(x)
                    if old == len(reached): break
                assert left == reached
        for (x,y), word in edges.items():
            assert advance(x,table,word)==advance(y,table,word)
    while True:
        robust()
        candidate=None
        for b, f in enumerate(table):
            for x,y in combinations(range(n),2):
                if block(x)==block(y): continue
                after=tuple(sorted((f[x],f[y])))
                if f[x]==f[y] or after in edges:
                    tail=() if f[x]==f[y] else edges[after]
                    candidate=(x,y,(b,)+tail)
                    break
            if candidate is not None: break
        if candidate is None:
            return None
        x,y,word=candidate
        assert advance(x,table,word)==advance(y,table,word)
        if circle[x] != circle[y]:
            assert len(word)<=3*n+1
            return x,y,word
        i=circle[x]
        g=index[i]
        span=size[i] if g==size[i] else 2*g
        for j in range(span):
            u=start[i]+(x-start[i]-j)%size[i]
            v=start[i]+(y-start[i]-j)%size[i]
            edge=tuple(sorted((u,v)))
            witness=(i,)*j+word
            if edge not in edges or len(witness)<len(edges[edge]):
                edges[edge]=witness
        index[i]=gcd(g,y-x)


def block_tables(rng,sizes):
    """Every state within an invariant block is independently rotatable."""
    blocks=[]
    n=0
    for m in sizes:
        blocks.append(tuple(range(n,n+m)))
        n+=m
    table=[]
    for B in blocks:
        f=list(range(n))
        for i,x in enumerate(B): f[x]=B[(i+1)%len(B)]
        table.append(tuple(f))
    # Cyclic movement through all blocks guarantees strong connectivity.
    for target in (tuple((j+1)%len(blocks) for j in range(len(blocks))),
                   (0,)*len(blocks),tuple(rng.randrange(len(blocks)) for _ in blocks)):
        f=list(range(n))
        for B,j in zip(blocks,target):
            for x in B: f[x]=rng.choice(blocks[j])
        table.append(tuple(f))
    return table,blocks


def exact_density(table,blocks):
    n=len(table[0]); b=len(blocks)
    count=0
    for B in blocks:
        for mask in range(1,2**len(B)-1):
            S={x for j,x in enumerate(B) if (mask>>j)&1}
            f=tuple((len(B)*(x in S)-len(S)) if x in B else 0 for x in range(n))
            todo=deque([(f,())]); seen={f}; pos=False
            while todo:
                f1,word=todo.popleft()
                sources=[D for D in blocks if sum(f1[x] for x in D)!=0]
                if sources:
                    assert len(word)<=n-b
                    for D in sources:
                        ends=[advance(x,table,word) for x in D]
                        assert all(y in B for y in ends)
                        for j in range(len(B)):
                            inside=sum(B[(B.index(y)+j)%len(B)] in S for y in ends)
                            if inside*len(B)>len(S)*len(D):
                                pos=True
                                break
                        if pos: break
                    assert pos
                    break
                for letter,a in enumerate(table):
                    nxt=tuple(f1[y] for y in a)
                    if nxt not in seen:
                        seen.add(nxt);todo.append((nxt,(letter,)+word))
            assert pos
            count+=1
    return count


def main():
    rng=Random(60452)
    for p,q in ((2,3),(3,3),(4,5),(6,8),(8,12),(12,16)):
        table0=rotations(p,q); n=p+q
        count=0; maximum=0
        while count<80:
            table=table0[:]
            for _ in range(3):
                perm=list(range(n));rng.shuffle(perm)
                i,j=rng.sample(range(n),2);perm[i]=perm[j]
                table.append(tuple(perm))
            found=cross_word(table,p,q)
            if found is None: continue
            _,_,word=found
            maximum=max(maximum,len(word));count+=1
        print('orbits',p,q,'replayed',count,'longest constructed cross word',maximum)
    total=0
    for sizes in ((2,3),(3,3),(2,3,4),(4,5),(2,2,4)):
        count=0
        while count<35:
            table,blocks=block_tables(rng,sizes)
            if cost(table,[1]*len(table)) is None: continue
            total+=exact_density(table,blocks)
            count+=1
        print('block sizes',sizes,'tables',count)
    print('checked individual block covers',total)


if __name__=='__main__':
    main()
