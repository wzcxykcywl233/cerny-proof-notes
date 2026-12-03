"""Finite logical routing on two or three marked transitive point orbits."""
from itertools import permutations, combinations, product

def strong(arcs,k):
    for start in range(k):
        reached={start}
        for t in range(k):
            reached |= {j for i,j in arcs if i in reached}
        if len(reached)<k:return False
    return True

def route(k, gates, singles, seed):
    known={seed}
    layers=0
    while not strong(known,k):
        new=set(known)
        for i,j in known:
            for p in gates:
                if i==j:
                    if p[i]!=i:
                        new.update([(i,p[i]),(p[i],i)])
                    continue
                if singles[i] or singles[j]:
                    # The designated entry on both rails can be selected,
                    # since one of the rails has only one point.
                    new.add((p[i],p[j]))
                if not singles[j]:
                    # Select i's designated point while keeping j regular.
                    if p[i]!=j or not singles[j]:new.add((p[i],j))
                elif p[j]==j:
                    new.add((p[i],j))
                if not singles[i]:
                    if p[j]!=i or not singles[i]:new.add((i,p[j]))
                elif p[i]==i:
                    new.add((i,p[j]))
        if known==new:return None
        layers+=1;known=new
    return layers

def check(k):
    P=list(permutations(range(k)))[1:];max_depth=total=0;hard=[]
    for size in range(1,len(P)+1):
        for G in combinations(P,size):
            if not strong({(i,p[i]) for p in G for i in range(k)},k):
                continue
            for single in product((False,True),repeat=k):
                for i in range(k):
                    for j in range(k):
                        if i==j:continue
                        total+=1
                        next_steps=route(k,G,single,(i,j))
                        if next_steps is None:
                            hard.append((G,single,i,j))
                        else:max_depth=max(max_depth,next_steps)
    print("rails, cases, maximal costly propagation layers, residual",k,total,max_depth,len(hard))
    assert not hard,hard[:2]
    return total,max_depth
if __name__=='__main__':
    check(2)
    check(3)
