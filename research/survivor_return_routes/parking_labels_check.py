"""Split two actual survivors, read the parked label, and steer its current partner."""

from collections import deque
from component_routes_check import classify,key


def path(start,done,step,rows):
    q = deque([start])
    history = {start:None}
    while q:
        s = q.popleft()
        if done(s):
            w = []
            while history[s] is not None:
                s,i = history[s]
                w.append(i)
            return w[::-1]
        for i,row in enumerate(rows):
            y = step(s,row)
            if y not in history:
                history[y] = s,i
                q.append(y)
    raise AssertionError("missing internal route")


def check(m):
    p = 2*m
    d,kset = set(range(p)),set(range(p,2*p))
    moves = []
    for i in range(m-1):
        for x,y in ((i,i+1),(i+1,i)):
            for flip in (0,1):
                moves.append([2*(y if z//2==x else z//2)+(flip^(z%2)) for z in range(p)]+sorted(kset))
    gates = [[x+p if x<p and (x%2==0 or x==2*i+1) else x for x in range(2*p)] for i in range(m)]
    b = list(range(p))*2
    labels = classify([tuple(row[x]>=p for row in gates) for x in range(p)])
    q = len(set(labels))
    assert all(len(set(row))>=p for row in moves+gates+[b])
    assert all(set(row[:p])<d for row in moves)
    live = d.copy()
    word = [b]
    blocks = []
    while len(live)>1:
        old = len(live)
        pair = tuple(sorted(live)[:2])
        g = path(pair,lambda s:labels[s[0]]!=labels[s[1]],lambda s,r:key(r[s[0]],r[s[1]]),moves)
        assert len(g)<=min(1,p-q)
        block = [moves[i] for i in g]
        x,y = pair
        for a in block:
            x,y = a[x],a[y]
        t = next(t for t in gates if (t[x]>=p)!=(t[y]>=p))
        x,y = key(t[x],t[y])
        assert x in d and y in kset
        label = b[y]
        h = path(x,lambda a:b[a]==label,lambda a,r:r[a],moves)
        assert len(h)<=p-1
        block += [t]+[moves[i] for i in h]+[b]
        for a in block:
            live = {a[x] for x in live}
        assert live<=d and len(live)<old
        word += block
        blocks.append(len(block))
    full = d|kset
    for a in word:
        full = {a[x] for x in full}
    assert full==live and len(word)<=1+(p-1)*(2*p-q+1)
    print("N=%d parking labels=%d initial colours=%d merges=%d max block=%d total length=%d"%
          (2*p,p,q,len(blocks),max(blocks),len(word)))


if __name__ == "__main__":
    for m in (3,6,12,25,50):
        check(m)
