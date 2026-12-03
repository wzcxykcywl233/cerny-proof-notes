"""Exact local criterion and independent shortest-word BFS for the heavy-output family."""
from collections import deque


def make(m, h):
    n = m*h
    identity = list(range(n))
    rotation = tuple((i+h) % n for i in identity)
    heavy = (m-1)*h
    w = tuple(i if i % h == 0 else heavy for i in identity)
    folds = []
    for j in range(m):
        for a in range(h):
            for b in range(h):
                if a == b:
                    continue
                row = identity.copy()
                row[h*j+a] = h*j+b
                folds.append(tuple(row))
    return (rotation, w, *folds)


def run(m, h, exact=False):
    A = make(m,h)
    n = m*h
    w = A[1]
    x = set(range(n))
    for j in range(m-1):
        row = list(range(n))
        row[h*j]=h*j+1
        assert tuple(row) in A
        x = {row[i] for i in x}
    assert len({w[i] for i in x})==1
    if exact:
        full = frozenset(range(n))
        queue, seen = deque([(full,0)]), {full}
        while queue:
            S,d = queue.popleft()
            if len(S)==1:
                assert d==m
                break
            for g in A:
                T=frozenset(g[i] for i in S)
                if T not in seen:
                    seen.add(T)
                    queue.append((T,d+1))
    print('m=',m,'h=',h,'raw states=',n,'real word length=',m,'independent BFS=',exact)


if __name__=='__main__':
    for args in [(2,2,True),(3,3,True),(3,4,True),(4,4,True),(8,8,False),(16,16,False)]:
        run(*args)
