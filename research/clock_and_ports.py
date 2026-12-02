"""Full-subset BFS for the loss-only clock construction and the alternating-block formula."""
from collections import Counter, deque
from itertools import combinations_with_replacement, product
from pathlib import Path
from random import Random
import json

ROOT=Path(__file__).resolve().parent


def shortest(letters):
    n=len(letters[0]);full=(1<<n)-1
    queue=deque([(full,0)]);seen={full}
    while queue:
        s,d=queue.popleft()
        if not s&(s-1):return d
        for a in letters:
            t=0;bits=s
            while bits:
                low=bits&-bits;t|=1<<a[low.bit_length()-1];bits^=low
            if t not in seen:seen.add(t);queue.append((t,d+1))
    return None


def strong(letters):
    n=len(letters[0])
    def walk(back):
        seen={0}
        while True:
            more=({i for i in range(n) if any(a[i] in seen for a in letters)}
                  if back else {a[i] for i in seen for a in letters})
            if more<=seen:return len(seen)==n
            seen|=more
    return walk(False) and walk(True)


def clocked(letters):
    s=len(letters[0]);b=s+1
    label=lambda x:0 if x==s else x
    def canonical(x,t):
        return s if x==0 and t else x
    up=[tuple(canonical(a[label(i)],t) for i in range(b)) for a in letters for t in (0,1)]
    down=[tuple(canonical(label(i),t) for i in range(b)) for t in (0,1)]
    return up,down


def retract(up,down):
    b=len(up[0])
    to_c=[tuple(b+i for i in u)+tuple(range(b,2*b)) for u in up]
    to_b=[tuple(range(b))+v for v in down]
    return to_c+to_b


def compose(first,second):
    return tuple(second[i] for i in first)


def alternating(up,down):
    b=len(up[0]);a=retract(up,down)
    direct=shortest(a)
    r=shortest([compose(u,v) for u in up for v in down])
    t=shortest([compose(v,u) for v in down for u in up])
    assert (r is None)==(t is None)==(direct is None)
    if direct is not None:
        assert direct in (2*min(r,t),2*min(r,t)+1)
    return direct,r,t


def main():
    clocks=Counter(); sc=Counter()
    for n in (2,3):
        maps=list(product(range(n),repeat=n))
        for letters in combinations_with_replacement(maps,2):
            rt=shortest(letters)
            up,down=clocked(letters);a=retract(up,down)
            assert all(len(set(g))<n+1 for g in up+down)
            assert all(compose(x,x)==x and len(set(x))==n+1 for x in a)
            actual,_,_=alternating(up,down)
            assert actual==(2*rt if rt is not None else None)
            if rt is not None:
                clocks[n]+=1
                if strong(letters):
                    assert strong(a)
                    sc[n]+=1
    rng=Random(71983)
    samples={}
    for b in (2,3,4,5,6):
        counts=Counter()
        for _ in range(1250):
            def group():
                return [tuple(rng.randrange(b) for _ in range(b)) for _ in range(rng.randrange(1,4))]
            ans,x,y=alternating(group(),group())
            counts["not_synchronizing" if ans is None else str(ans-2*min(x,y))]+=1
        samples[b]=dict(counts)
    hard=[]
    for s in range(3,14):
        source=(tuple((i+1)%s for i in range(s)),tuple(range(s-1))+(0,))
        up,down=clocked(source)
        actual=shortest(retract(up,down))
        assert actual==2*(s-1)**2
        hard.append((s,2*(s+1),actual))
    defect_one=[]
    for s in range(3,14):
        b=s+1
        rot=tuple((i+1)%s for i in range(s))
        merge=tuple(range(s-1))+(0,)
        up,down=clocked((rot,))
        # The two original preimages of zero under merge receive different copies.
        lifted_merge=tuple(s if i==s-1 else merge[0 if i==s else i] for i in range(b))
        up.append(lifted_merge)
        a=retract(up,down)
        assert all(len(set(x))==b-1 for x in up+down) and strong(a)
        actual,r0,r1=alternating(up,down)
        assert min(r0,r1)==(s-1)**2 and actual==2*(s-1)**2+1
        defect_one.append((s,2*b,r0,r1,actual))
    (ROOT/"clock_results.json").write_text(json.dumps(dict(binary_sync=clocks,binary_strong_sync=sc,
                alternating_samples=samples,clocked_classical=hard,exactly_one_lost=defect_one),indent=2)+"\n")


if __name__=="__main__":
    main()
