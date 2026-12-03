"""Direct physical menus: exact missing sizes and an actual rare-output prefix."""
from itertools import product
from collections import Counter
from balanced_face_check import compose, independent_min_rank
from balanced_face_raw import raw, coreachable


def solve(rows):
    r=len(rows[0])
    menu=sorted(raw(rows,r))
    cnt_m=[tuple(row.count(i) for i in range(r)) for row in menu]
    bad=set()
    for mask in range(1,2**r):
        src=[i for i in range(r) if (mask>>i)&1]
        if not any(sum(c[i] for i in src)<len(src) for c in cnt_m):
            bad.add(len(src))
    bad.discard(r)
    old=min(r,1+len(bad))
    shortest=min(len(set(row)) for row in menu)
    if shortest==1:return old,1,1
    best=None
    for w,c in zip(menu,cnt_m):
        occupied=sorted((i for i,v in enumerate(c) if v),key=c.__getitem__)
        total=0
        for t,j in enumerate(occupied[:-1],1):
            total+=c[j]
            bound=len(occupied)-t+sum(size<=total for size in bad)
            val=(bound,total,w,occupied[:t])
            if best is None or val[:2]<best[:2]:best=val
    bound,a,w,goal=best
    if bound>=min(old,shortest):return old,shortest,min(old,shortest)
    current=w
    goal=set(goal)
    charged=0
    while True:
        T={i for i in range(r) if current[i] in goal}
        if not T:break
        k=len(T)
        if k in bad:
            goal.remove(current[min(T)])
        else:
            g=next(g for g,c in zip(menu,cnt_m) if sum(c[i] for i in T)<k)
            current=compose(g,current)
            charged+=1
    assert len(set(current))<=bound and charged<=a
    return old,shortest,bound


if __name__=='__main__':
    for r in (3,4):
        maps=list(product(range(r),repeat=r))
        count=Counter()
        for i,g in enumerate(maps):
            for h in maps[i:]:
                if not coreachable([g,h]) or independent_min_rank([g,h],r)>1:
                    continue
                count[solve([g,h])]+=1
        better=sum(n for (a,b,c),n in count.items() if c<min(a,b))
        print('binary unordered labels, actual original words ≤r−1',r,'total',sum(count.values()),
              'strictly beats both immediate rank and global excluded-size bound',better,
              'witness classes',[(k,n) for k,n in count.items() if k[2]<min(k[:2])],flush=True)
