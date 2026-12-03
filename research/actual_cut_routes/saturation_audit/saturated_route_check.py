"""Small-table checks of the dimension bounds and a two-orbit sharp alignment."""
from collections import Counter
from itertools import permutations, product
from math import gcd


def compose(p, q):
    return tuple(q[x] for x in p)


def word_row(letters, word):
    a = tuple(range(len(letters[0])))
    for i in word:
        a = compose(a, letters[i])
    return a


def closure(start, steps):
    found = {start}
    todo = [start]
    for x in todo:
        for g in steps:
            y = g(x)
            if y not in found:
                found.add(y)
                todo.append(y)
    return found


def image(row, points):
    return frozenset(row[x] for x in points)


def all_sync(letters):
    n = len(letters[0])
    pairs = {(x, x) for x in range(n)}
    while len(pairs) < n*(n+1)//2:
        bigger = set(pairs)
        for x in range(n):
            for y in range(x):
                for g in letters:
                    if tuple(sorted((g[x], g[y]))) in pairs:
                        bigger.add((y, x))
                        break
        if bigger == pairs:
            return False
        pairs = bigger
    return True


def connected(letters):
    n = len(letters[0])
    return all(len(closure(x, [lambda y,g=g: g[y] for g in letters])) == n
               for x in range(n))


def graph_rank(points, edges):
    classes = [{x} for x in points]
    for x, y in edges:
        if x==y:
            continue
        left = next(a for a in classes if x in a)
        right = next(a for a in classes if y in a)
        if left != right:
            left.update(right)
            classes.remove(right)
    return len(points)-len(classes)


def inspect(letters):
    f = letters[0]
    n = len(f)
    S = frozenset(f)
    r = len(S)
    e = n-r
    if not (1<r<n and image(f,S)==S):
        return None
    levels = [{tuple(range(n))}]
    for d in range(1,e+2):
        level = {compose(g,a) for g in levels[-1] for a in letters}
        levels.append(level)
        singular = [w for w in level if len(image(compose(w,f),S))<r]
        if singular:
            break
    else:
        return None
    if d<2:
        return None
    assert all_sync(letters)
    eta=e+1-d
    fibers = [[x for x in range(n) if f[x]==i] for i in sorted(S)]
    active = []
    sizes = []
    seen_sections = {S}
    for j in range(1,d):
        for v in levels[j]:
            seen_sections.add(image(v,S))
            row = compose(v,f)
            edges = [(row[x],row[y]) for F in fibers for x in F for y in F
                     if row[x]!=row[y]]
            assert graph_rank(S,edges)<=eta+j
            if j==1 and edges:
                active.append(frozenset(edges[0]))
            for section in product(*fibers):
                out=image(row,section)
                assert r-len(out)<=eta+j
        assert len(seen_sections) <= 2**(j+eta)
    for w in singular:
        output=tuple(f[w[x]] for x in sorted(S))
        sizes.append(r-len(set(output)))
    assert all(k+d<=e+2 for k in sizes)
    if eta==0:
        assert all(k==1 for k in sizes)
        true_edges=set()
        for w in singular:
            counts=Counter(f[w[x]] for x in S)
            true_edges.add(frozenset(x for x in S if counts[x]!=1))
        assert set(active)==true_edges
        generators=[f]+[compose(a,f) for a in letters]
        closure_edges=set()
        for edge in true_edges:
            closure_edges.update(closure(edge,[lambda E,g=g:image(g,E)
                                               for g in generators]))
        assert graph_rank(S,closure_edges)==r-1
    return (n,r,d)


def small_tables():
    counts=Counter()
    # All labelled choices f with image the initial r states and f permuting
    # those states. Every machine with that rank/condition has such a relabel.
    for n in (3,4):
        for r in range(2,n):
            for sigma in permutations(range(r)):
                for extra in product(range(r),repeat=n-r):
                    f=sigma+extra
                    for a in product(range(n),repeat=n):
                        letters=(f,a)
                        if all_sync(letters):
                            result=inspect(letters)
                            if result:
                                counts[result]+=1
    print("binary checks", sorted(counts.items()))


def make_family(s,t):
    r=s+t
    x,y=0,s
    p=tuple((i+1)%s if i<s else s+(i+1-s)%t for i in range(r))
    rep=tuple(range(r))
    f=rep+(x,y)
    a=tuple(r if k==x else r+1 if k==y else k for k in p)
    a=a+(a[x],a[y])
    b=rep+(y,x)
    c=rep+(r,y)
    return (f,a,b,c),p


def family(s,t):
    assert gcd(s,t)==1
    letters,p=make_family(s,t)
    r=s+t;S=frozenset(range(r))
    assert connected(letters) and all_sync(letters)
    assert inspect(letters)==(r+2,r,3)
    # f=0, a=1, b=2, c=3. H1's nonidentity move is the original af.
    h=(1,3,2,0);z=(1,2,0);cheap=(1,0)
    hrow=word_row(letters,h)[:r]
    zrow=word_row(letters,z)[:r]
    assert Counter(hrow)[0]==0 and Counter(hrow)[s]==2
    assert len(set(zrow))==r
    prepared=[]
    row=tuple(range(r))
    for i in range(s*t):
        if i <=3*max(s,t)-2 or i==s*t-1:
            base=compose(compose(hrow,row),zrow)
            price=len(h)+2*i+len(z)
            word=h+cheap*i+z
            for j in range(2*r-1):
                prepared.append((price+2*j,base,word+cheap*j))
                base=compose(base,p)
        row=compose(row,p)
    row=hrow
    for j in range(2*r-1):
        prepared.append((len(h)+2*j,row,h+cheap*j))
        row=compose(row,p)
    prepared.sort(key=lambda item:item[0])
    T={s};suffix=();gross=1
    while len(T)<r:
        for length,row,word in prepared:
            source={x for x in S if row[x] in T}
            if len(source)>len(T):
                assert len(source)==len(T)+1
                T=source;suffix=word+suffix;gross+=length;break
        else:
            raise AssertionError((s,t,T))
    check=word_row(letters,(0,)+suffix)
    assert len(set(check))==1 and gross==1+len(suffix)<=11*(r+2)*r
    # For the whole source orbit A, H1 after z does not affect membership;
    # a reverse edge needs to hit precisely the two crossing inputs of z.
    A=set(range(s))
    seed=(0,s);pivots=[]
    for i in range(s*t):
        left,right=map(zrow.__getitem__,seed)
        if left not in A and right in A:
            pivots.append(i)
        seed=tuple(p[x] for x in seed)
    assert pivots==[s*t-1],(s,t,pivots)
    return (s,t,gross,s*t-1)


if __name__=='__main__':
    small_tables()
    print("two-orbit runs (sizes, actual total, isolated alignment)",
          [family(s,t) for s,t in [(2,3),(3,4),(4,5),(5,7),(7,8)]])
