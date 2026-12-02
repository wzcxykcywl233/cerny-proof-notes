"""Reconstruct the real word of the component bound from a raw DFA."""
from collections import deque
from itertools import combinations, product
from random import Random


def key(x,y):
    return (x,y) if x<y else (y,x)


def pair_routes(rows):
    n = len(rows[0])
    pairs = [key(x,y) for x in range(n) for y in range(x,n)]
    incoming = {e:[] for e in pairs}
    for e in pairs:
        for a,row in enumerate(rows):
            incoming[key(row[e[0]],row[e[1]])].append((e,a))
    queue = deque((i,i) for i in range(n))
    dist = {e:0 for e in queue}
    first = {}
    while queue:
        e = queue.popleft()
        for old,a in incoming[e]:
            if old not in dist:
                dist[old] = dist[e]+1
                first[old] = a
                queue.append(old)
    return dist,first


def classify(labels):
    classes = {}
    return [classes.setdefault(label,len(classes)) for label in labels]


def components(rows,ell,dist):
    n = len(rows[0])
    labels = list(range(n))
    for (x,y),value in dist.items():
        if value>ell and labels[x]!=labels[y]:
            old,new = labels[y],labels[x]
            labels = [new if z==old else z for z in labels]
    rounds = [classify(labels)]
    while True:
        old = rounds[-1]
        new = classify([(old[x],tuple(old[row[x]] for row in rows)) for x in range(n)])
        if old==new:
            return rounds
        rounds.append(new)


def run(rows,ell,start=None):
    n = len(rows[0])
    dist,first = pair_routes(rows)
    if len(dist)!=n*(n+1)//2:
        return None
    rounds = components(rows,ell,dist)
    stable,old = rounds[-1],rounds[0]
    sizes = [stable.count(j) for j in set(stable)]
    c,t = len(set(old)),len(sizes)
    cheap = ell+t-c
    live = set(range(n)) if start is None else set(start)
    original = live.copy()
    r = len(live)
    def paircap(k):
        edges = sum(s*(s-1)//2 for s in sizes if s>=k)
        packing = sum((s-k+2)*(s-k+1)//2 for s in sizes if s>=k)
        return min(edges-k*(k-1)//2+1,packing)
    cap = (r-1)*cheap+sum(max(0,paircap(k)-cheap) for k in range(2,min(r,max(sizes))+1))
    word = []
    def apply(a):
        nonlocal live
        word.append(a)
        live = {rows[a][x] for x in live}
    while len(live)>1:
        k = len(live)
        offset = len(word)
        easy = next(((x,y) for x,y in combinations(sorted(live),2) if stable[x]!=stable[y]),None)
        x,y = easy or min(combinations(sorted(live),2), key=lambda e:dist[e])
        if easy:
            for level in range(len(rounds)-1,0,-1):
                if rounds[level-1][x]==rounds[level-1][y]:
                    a = next(i for i,row in enumerate(rows) if rounds[level-1][row[x]]!=rounds[level-1][row[y]])
                    apply(a)
                    x,y = key(rows[a][x],rows[a][y])
                    if len(live)<k:
                        break
        while len(live)==k:
            a = first[key(x,y)]
            apply(a)
            x,y = key(rows[a][x],rows[a][y])
        assert len(word)-offset <= (cheap if easy else paircap(k))
    for a in word:
        original = {rows[a][x] for x in original}
    assert len(original)==1 and len(word)<=cap
    return len(word),cap,c,t


def iterative_witnesses(rows,ell):
    """Check that all newly separated pairs really have distance ell + depth."""
    n = len(rows[0])
    dist,_ = pair_routes(rows)
    if len(dist)<n*(n+1)//2:
        return None
    stable = [0]*n
    result = []
    while True:
        labels = list(range(n))
        for (x,y),v in dist.items():
            if stable[x]==stable[y] and labels[x]!=labels[y] and v>ell:
                old,new = labels[y],labels[x]
                labels = [new if z==old else z for z in labels]
        labels = classify(labels)
        count = len(set(labels))
        depth = 0
        while True:
            new = classify([(labels[x],tuple(labels[row[x]] for row in rows)) for x in range(n)])
            if new==labels:
                break
            labels = new
            depth += 1
        if labels==stable:
            return result
        for x,y in combinations(range(n),2):
            if stable[x]==stable[y] and labels[x]!=labels[y]:
                assert dist[x,y]<=ell+depth
        result.append((count,len(set(labels)),depth))
        stable = labels



if __name__ == "__main__":
    count = 0
    for n in range(2,5):
        maps = list(product(range(n),repeat=n))
        for i,a in enumerate(maps):
            for b in maps[i:]:
                answer = run([a,b],1)
                if answer:
                    iterative_witnesses([a,b],1)
                    count += 1
    print("synchronizing binary tables through n=4, unordered letters:",count)
    rng = Random(107)
    for n in (5,9,17):
        for _ in range(100):
            rows = [[rng.randrange(n) for _ in range(n)] for _ in range(3)]
            run(rows,rng.randrange(1,n),rows[0])
    for m in (4,8,16,32):
        n = 2*m
        rows = [[(x+1)%n for x in range(n)]]
        rows += [list(range(m))+[(i+j)%m for i in range(m)] for j in range(m)]
        length,cap,c,t = run(rows,1,rows[1])
        assert (c,t)==(2,n)
        print("N=%d after entry: actual=%d bound=%d H components=%d stable classes=%d" %
              (n,length,cap,c,t))

    example = iterative_witnesses([[1,0,1,0],[3,2,3,3]],1)
    assert example == [(2,3,1),(4,4,0)]
    print("iterated stages for the four-state example:",example)
    for n in range(2,65):
        rows = [[(x+1)%n for x in range(n)],list(range(n-1))+[0]]
        length,_ = pair_routes(rows)
        m = n//2
        ell = 1 if n==2 else n*(m-1)+2-(m if n%2==0 else 0)
        assert len(set(components(rows,ell-1,length)[0]))==1
        assert len(set(components(rows,ell,length)[0]))>1
    print('first hard-graph disconnection checked through n=64')
