"""Construct and replay raw reset words for cyclic interval fiber tables."""
from collections import Counter, deque
from random import Random

from near_fiber_cycle_check import add_basis, eval_from


def short_affine(R, K, expected, table):
    basis = {}
    assert add_basis(tuple(R), basis)
    q = deque([(tuple(R), ())])
    while q:
        loc, w = q.popleft()
        for i, f in enumerate(table):
            nxt = tuple(f[x] for x in loc)
            step = w+(i,)
            if sum(x in K for x in nxt) != expected:
                assert len(step) <= len(f)-1
                return step
            if add_basis(nxt, basis):
                q.append((nxt, step))
    raise AssertionError('full original automaton should synchronize')


def make_table(g, offsets):
    n = sum(g)
    a = tuple((i+1) % n for i in range(n))
    fold = list(range(n))
    fold[0] = 1
    entrance = []
    for w, b in zip(g, offsets):
        assert 0 <= b < w
        entrance.extend([len(entrance)+b]*w)
    return [a, tuple(entrance), tuple(fold)]


def exercise(g, offsets, all_intervals=False):
    table = make_table(g, offsets)
    n, r = sum(g), len(g)
    R = tuple(dict.fromkeys(table[1]))
    weights = dict(zip(R, g))
    assert list(R) == sorted(R)
    Dlt = max(offsets)-min(offsets)
    J = min(g)-1-Dlt
    assert J>0 and max(g)-min(g)<=1
    C = 1+(Dlt+J)//J
    joint = list(zip(g, offsets))
    p = next(d for d in range(1,r+1) if joint[d:]+joint[:d]==joint)
    m = r//p
    stats = Counter()

    def physical_preimages(R0, K, u=()):
        loc = [eval_from(x, u, table) for x in R0]
        return [frozenset(x for x,y in zip(R0,loc) if (y+i)%n in K) for i in range(n)]

    def grow(T):
        started = len(T)
        word = ()
        for count in range(C):
            K = frozenset(q for q in range(n) if table[1][q] in T)
            options = physical_preimages(R,K)
            best = max(range(n), key=lambda i:(len(options[i]), sum(weights[x] for x in options[i])))
            new = options[best]
            assert len(new)>=started
            if len(new)==started:
                assert sum(weights[x] for x in new)>len(K)
                stats['neutral']+=1
            T = new
            word = (0,)*best+(1,)+word
            if len(T)>started:
                stats['max_macros_per_gain']=max(stats['max_macros_per_gain'],count+1)
                return T,word
        raise AssertionError('no strict gain within the proved cap')

    if all_intervals:
        for start in range(r):
            for t in range(1,p):
                old = frozenset(R[(start+j)%r] for j in range(t))
                new,w = grow(old)
                assert frozenset(x for x in R if eval_from(x,w,table) in old)==new
                stats['extra_intervals']+=1
    target = frozenset([R[0]])
    w = ()
    while len(target)<p:
        old = target
        target, extension = grow(old)
        assert target==frozenset(x for x in R if eval_from(x,extension,table) in old)
        assert len(target)<=p
        w = extension+w
    P = (1,)+w
    pmap = tuple(eval_from(x,P,table) for x in range(n))
    S = tuple(sorted(set(pmap)))
    assert len(S)==m and set(Counter(pmap).values())=={n//m}
    assert all(pmap[(x+n//m)%n]==(pmap[x]+n//m)%n for x in range(n))
    target = frozenset([S[0]])
    suffix = ()
    while len(target)<m:
        old = target
        K = frozenset(q for q in range(n) if pmap[q] in old)
        u = ()
        options = physical_preimages(S,K)
        assert sum(map(len,options))==n*len(old)
        if max(map(len,options))==len(old):
            u = short_affine(S,K,len(old),table)
            options = physical_preimages(S,K,u)
            assert sum(map(len,options))==n*len(old)
            stats['raw_bridges']+=1
        i = max(range(n),key=lambda j:len(options[j]))
        target = options[i]
        ext = u+(0,)*i+P
        assert target==frozenset(x for x in S if eval_from(x,ext,table) in old)
        assert len(target)>len(old)
        suffix = ext+suffix
    word = P+suffix
    cap = m*(1+C*(p-1)*n)+2*(m-1)*(n-1)
    assert len(word)<=cap
    assert {eval_from(x,word,table) for x in range(n)}=={S[0]}
    return dict(N=n,r=r,h=min(g),offset_range=Dlt,p=p,m=m,C=C,reset_length=len(word),bound=cap,**stats)


if __name__=='__main__':
    rng=Random(5193)
    cases = [([3,4,3],[0,0,0],3),([4,5,4],[0,1,2],3),
             ([4,5,4,5],[0,0,0,1],2),([6,7,6,7,7],[2,5,3,5,3],1),
             ([9,10,9,9,10],[0,2,5,7,1],2),([5],[3],7)]
    for h,s,m in [(3,15,1),(9,7,2),(15,7,1),(17,4,2)]:
        g = [h+rng.randrange(2) for _ in range(s)]
        offsets = [rng.randrange(0, max(1,h-1)) for _ in range(s)]
        cases.append((g,offsets,m))
    for g,d,m in cases:
        print(exercise(g*m,d*m,True),flush=True)
