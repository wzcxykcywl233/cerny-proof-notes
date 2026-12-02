"""Exhaust the normalized destination labels for every nonrepresentative point."""
from itertools import combinations, product
from collections import Counter

def verify(sizes, cap):
    outer = list(range(5)) + [j for j,b in enumerate(sizes) for _ in range(b-1)]
    pairs = [(i,j) for i,j in combinations(range(10),2) if outer[i]!=outer[j]]
    classes=Counter()
    for tail in product(range(5), repeat=5):
        actual=list(range(5))+list(tail)
        edges=[(i,j) for i,j in pairs if actual[i]==actual[j]]
        if len(edges)>cap:continue
        moved=[i for i in range(10) if actual[i]!=outer[i]]
        if not moved:
            assert not edges
            classes['identity']+=1
            continue
        blocks={tuple(sorted([outer[i],outer[j]])) for i,j in edges}
        assert len(blocks)==1
        assert all(tuple(sorted([outer[i],actual[i]])) in blocks for i in moved)
        if cap==1:
            assert len(moved)==1 and sizes[actual[moved[0]]]==1 and len(edges)==1
        else:
            assert 1<=len(moved)<=2 and len(edges)==2
        classes[len(moved)]+=1
    return dict(classes)

if __name__=='__main__':
    for sizes,cap in [([2]*5,2),([1,2,2,2,3],1)]:
        print(sizes,verify(sizes,cap))
