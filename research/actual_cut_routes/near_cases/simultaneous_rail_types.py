"""Check the endpoint-alignment game on three rail labels without assumptions on pair actions."""
from itertools import permutations, combinations

def transitive(gates):
    seen={0}
    for _ in range(3):
        seen |= {g[i] for g in gates for i in seen}
    return len(seen)==3

def acyclic(edges):
    return any(all(order.index(i)<order.index(j) for i,j in edges) for order in permutations(range(3)))

def forces_new(edges,gates):
    for i,j in edges:
        for g in gates:
            simultaneously=(g[i],g[j])
            if simultaneously in edges: continue
            if (g[i],j) not in edges or (i,g[j]) not in edges:
                return True
    return False

if __name__=='__main__':
    labels=range(3)
    all_edges=[(i,j) for i in labels for j in labels if i!=j]
    perms=[p for p in permutations(labels) if any(i!=p[i] for i in labels)]
    checked=0
    for width in range(1,len(perms)+1):
        for gates in combinations(perms,width):
            if not transitive(gates): continue
            for ne in range(1,4):
                for partial in combinations(all_edges,ne):
                    edges=set(partial)
                    if not acyclic(edges): continue
                    checked+=1
                    if not forces_new(edges,gates): raise RuntimeError((edges,gates))
    print(f'{checked} nonempty acyclic type sets and transitive gate menus, all force a new type')
