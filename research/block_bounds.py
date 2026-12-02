"""Independent shortest-path checks of the blockwise compression estimate."""
from collections import deque
from itertools import combinations_with_replacement, product
from math import comb
from pathlib import Path
import csv
from random import Random

ROOT=Path(__file__).resolve().parent


def images(a):
    out=[0]*(1<<len(a))
    for s in range(1,len(out)):
        low=s&-s
        out[s]=out[s^low]|(1<<a[low.bit_length()-1])
    return out


def shortest(maps):
    full=len(maps[0])-1
    seen={full};q=deque([(full,0)])
    while q:
        s,d=q.popleft()
        if not s&(s-1):
            return d
        for a in maps:
            t=a[s]
            if t not in seen:
                seen.add(t);q.append((t,d+1))
    return None


def scan(sizes, exhaustive=True):
    n=sum(sizes);m=len(sizes)
    blocks=[tuple(range(sum(sizes[:i]),sum(sizes[:i+1]))) for i in range(m)]
    masks=[sum(1<<i for i in B) for B in blocks]
    within=[s for s in range(1,1<<n) if any(s&M==s for M in masks)]
    card=[bin(s).count("1") for s in range(1<<n)]
    subsets=[[]]+[[s for s in within if card[s]==k] for k in range(1,max(sizes)+1)]
    stage=[0,0]+[sum(comb(b-k+2,2) for b in sizes if b>=k) for k in range(2,max(sizes)+1)]
    pairs=subsets[2]
    def record(a):
        table=images(a)
        quotient=tuple(next(i for i,B in enumerate(blocks) if a[C[0]] in B) for C in blocks)
        return table,quotient
    if exhaustive:
        letters_per_block=[[p for B in blocks for p in product(B,repeat=b)] for b in sizes]
        letters=[record(sum(parts,())) for parts in product(*letters_per_block)]
        samples=combinations_with_replacement(letters,2)
    else:
        rng=Random(23623+sum(sizes))
        def draw():
            ans=[]
            for b in sizes:
                dest=rng.choice(blocks)
                ans.extend(rng.choice(dest) for _ in range(b))
            return record(tuple(ans))
        samples=((draw(),draw(),draw()) for _ in range(1500))
    total=sync=stages=maximum=0
    for sample in samples:
        total+=1
        maps,quot=zip(*sample)
        optimum=shortest(maps)
        if optimum is None:
            continue
        sync+=1;maximum=max(maximum,optimum)
        qmaps=tuple(images(q) for q in quot)
        # Shortest cost to funnel the full quotient into each possible target, without assuming strong connectivity.
        full=(1<<m)-1;qdist={full:0};todo=deque([full])
        while todo:
            s=todo.popleft()
            for alpha in qmaps:
                t=alpha[s]
                if t not in qdist:qdist[t]=1+qdist[s];todo.append(t)
        pred={s:[] for s in within if card[s]<=2}
        for p in pairs:
            for alpha in maps:pred[alpha[p]].append(p)
        d={1<<i:0 for i in range(n)};todo=deque(d)
        while todo:
            s=todo.popleft()
            for p in pred[s]:
                if p not in d:d[p]=d[s]+1;todo.append(p)
        for k in range(2,len(subsets)):
            for s in subsets[k]:
                exact=min(d[p] for p in pairs if p&s==p)
                assert exact<=stage[k]
                stages+=1
        best=n**4
        for j,mask in enumerate(masks):
            if 1<<j not in qdist:continue
            qlen=qdist[1<<j]
            candidates=[(qlen,sizes[j])]+[(qlen+1,card[a[mask]]) for a in maps]
            for prefix,rank in candidates:
                best=min(best,prefix+sum(stage[2:rank+1]))
        assert optimum<=best
    return ("+".join(map(str,sizes)),"complete_binary" if exhaustive else "seeded_ternary",
            total,sync,stages,maximum)


def main():
    with (ROOT/"block_bounds.csv").open("w",newline="") as f:
        writer=csv.writer(f);writer.writerow(("block_sizes","scope","tables","sync","subset_checks","max_reset"))
        for sizes,complete in [((2,2),True),((2,3),True),((3,3),False),((2,3,3),False)]:
            writer.writerow(scan(sizes,complete));f.flush()


if __name__=="__main__":
    main()
