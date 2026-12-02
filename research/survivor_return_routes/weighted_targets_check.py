"""Exact integer checks of the two-hub weighted routing example."""
from collections import deque
from itertools import combinations
from math import gcd
from random import Random


def rows_for(m, heavy):
    p = 2*(m+1)
    # The last position is the hub, labels p and p+1 are the parking points.
    pairs = list(combinations(range(m),2))
    numerators, internal, returns, exits = [], [], [], []
    # Type-a mass (M-2)/(M-1); type-b mass 1/(M-1).
    # Scale by 2*m*C(m,2)*(M-1) to keep everything integral.
    params = [(i,None,None) for i in range(m)] + [(i,j,k) for i,j in pairs for k in range(m)]
    for i,j,k in params:
        for flip in (0,1):
            r = []
            for index in range(p):
                x,b = divmod(index,2)
                if j is None:
                    out = m if x==i else x
                elif x==m:
                    out = k
                elif x in (i,j):
                    out = m
                else:
                    out = x
                r.append(2*out+(b^flip))
            numerators.append((heavy-2)*len(pairs) if j is None else 1)
            internal.append(tuple(r+[p,p+1]))
            returns.append(tuple(r+[0,0]))
            r[0:2] = [p,p+1]
            exits.append(tuple(r+[0,0]))
    weight = [1]*(2*m)+[heavy,heavy]
    return weight,numerators,internal,returns,exits


def pre(row,target,p):
    return {i for i in range(p) if row[i] in target}


def path(start,targets,moves):
    order = deque([start])
    past = {start:None}
    while order:
        x = order.popleft()
        if x in targets:
            route = []
            while past[x] is not None:
                x,row = past[x]
                route.append(row)
            return route[::-1]
        for row in moves:
            y = row[x]
            if y not in past:
                order.append(y)
                past[y] = x,row
    raise AssertionError("point route")


def check(m):
    heavy = 1 << (m*m)
    weight,probs,moves,back,out = rows_for(m,heavy)
    p = len(weight)
    d,park = set(range(p)),{p,p+1}
    mass = lambda s: sum(weight[i] for i in s)
    def inflow(group):
        result = [0]*(p+2)
        for row,prob in zip(group,probs):
            for i in d:
                result[row[i]] += prob*weight[i]
        return result[:p]
    expected = [v*sum(probs) for v in weight]
    assert inflow(moves)==inflow(back)==expected
    surv = inflow(out)
    assert all(x<=y for x,y in zip(surv,expected))
    z = next(i for i in d if surv[i]<expected[i])
    assert all(row[:p].count(p-1)==2 for row in moves)
    def follow(word,target):
        k = mass(target)
        used = []
        for a in reversed(word):
            s = pre(a,target,p)
            if mass(s)<k:
                a,s = next((b,t) for b in moves if mass(t:=pre(b,target,p))>k)
            used.insert(0,a)
            target = s
            if mass(s)>k:
                return used,target
        return used,target
    def grow(t):
        k = mass(t)
        v = back[0]
        g,s = follow(path(v[p],t,moves),t)
        if mass(s)>k:
            return g
        for b in back:
            if mass(pre(b,s,p))>k:
                return [b]+g
        b = pre(v,s,p)
        assert mass(b)==k and v[p] in s
        h,c = follow(path(z,d-b,moves),b)
        if mass(c)>k:
            return h+[v]+g
        assert mass(c)==k and z not in c
        a = next(a for a in out if mass(pre(a,c|park,p))>k)
        return [a]+h+[v]+g
    def pull(word,t):
        for a in reversed(word):
            t = pre(a,t,p+2)
        return t & d
    rng = Random(m)
    lower = 0
    for _ in range(150):
        t = set(rng.sample(sorted(d),rng.randrange(1,p)))
        block = grow(t)
        new = pull(block,t)
        assert mass(new)>mass(t) and len(block)<=6
        lower += len(new)<len(t)
    target = p-1
    t = {target}
    blocks = []
    while t!=d:
        block = grow(t)
        new = pull(block,t)
        assert mass(new)>mass(t)
        t = new
        blocks.append(block)
    word = [back[0]]+[a for block in reversed(blocks) for a in block]
    active = set(range(p+2))
    for a in word:
        active = {a[x] for x in active}
    assert active=={target}
    print("N=%d hub=2^%d tests=150 strict cardinality drops sampled=%d blocks=%d original length=%d"%
          (p+2,m*m,lower,len(blocks),len(word)))


if __name__ == "__main__":
    for m in (6,8,10):
        check(m)
