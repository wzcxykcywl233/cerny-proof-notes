from itertools import product
from collections import deque
from random import Random

def route(perms, gate, holes, j):
    # distance counts cheap letters, while the third coordinate budgets gate uses
    p, t = len(gate), len(holes)
    limit = p*t-1
    dist = {(j, w, 0): 0 for w in range(p) if w not in holes}
    todo = deque(dist)
    while todo:
        x,y,k = todo.popleft()
        d = dist[x,y,k]
        if x == y:
            return k,d
        for g in perms:
            dest = g[x],g[y],k
            if d < limit and d+1 < dist.get(dest,limit+1):
                dist[dest] = d+1
                todo.append(dest)
        if k < t:
            dest = gate[x],gate[y],k+1
            if d < dist.get(dest,limit+1):
                dist[dest]=d
                todo.appendleft(dest)
    raise AssertionError((perms,gate,j))

def check(p, menu, gate):
    holes=set(range(p))-set(gate)
    for j in holes:
        route(menu,gate,holes,j)
    return len(holes)

if __name__=='__main__':
    cases=0
    for p in range(2,6):
        cyc=tuple(range(1,p))+(0,)
        rev=tuple(reversed(range(p)))
        for gate in product(range(p),repeat=p):
            for menu in [(cyc,), (cyc,rev)]:
                cases+=check(p,menu,gate)
    rand=Random(483)
    for p in range(6,19):
        for _ in range(20):
            order=rand.sample(range(p),p)
            cycle=list(range(p))
            for x,y in zip(order,order[1:]+order[:1]):
                cycle[x]=y
            gate=rand.choices(range(p),k=p)
            cases+=check(p,[cycle,rand.sample(range(p),p)],gate)
    cyc=(1,2,3,0)
    gate=(1,3,1,3)
    assert route([cyc],gate,{0,2},0)[0]==2
    print('marked-hole checks',cases, 'four-cycle requires two gates')

