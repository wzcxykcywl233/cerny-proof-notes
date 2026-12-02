"""Exact excursion time via 0-1 BFS; full reset thresholds via independent subset BFS."""
from collections import deque,Counter
from itertools import combinations_with_replacement,product
from pathlib import Path
import json
from clock_and_ports import shortest,strong,retract

ROOT=Path(__file__).resolve().parent


def build(letters):
    s=len(letters[0]);b=2*s+1
    # Local indices [0,s) ready; [s,2s) spent; 2s is a second copy of ready(0).
    def toggle(i,copy):
        if i==2*s:i=0
        if i<s:return i+s
        q=i-s
        return 2*s if q==0 and copy else q
    result=[]
    for a in tuple(letters)+(tuple(range(s)),):
        phi=[s+a[i if i<2*s else 0] if i<s or i==2*s else i for i in range(b)]
        result.append(tuple(B*b+j for B in (0,1) for j in phi))
    for copy in (0,1):
        result.append(tuple((1-B)*b+toggle(i,copy) for B in (0,1) for i in range(b)))
    result.append(tuple(i if B==0 else toggle(i,0) for B in (0,1) for i in range(b)))
    for a in result:
        for B in (0,1):
            targets=set(a[B*b:(B+1)*b])
            assert len({q//b for q in targets})==1
            if next(iter(targets))//b!=B:assert len(targets)==b-1
    return b,result


def excursion_cost(b,letters,anchor):
    start=((1<<b)-1)<<(b*anchor);q=deque([(start,0)])
    best={start:0}
    while q:
        subset,cost=q.popleft()
        if best[subset]!=cost:continue
        block=(subset.bit_length()-1)//b
        if block==anchor and not subset&(subset-1):return cost
        for a in letters:
            bits=subset;target=0
            while bits:
                lo=bits&-bits
                target|=1<<a[lo.bit_length()-1]
                bits^=lo
            newblock=(target.bit_length()-1)//b
            charge=int(block!=anchor or newblock!=anchor)
            d=cost+charge
            if d<best.get(target,10**12):
                best[target]=d
                if charge:q.append((target,d))
                else:q.appendleft((target,d))
    return None


def check(letters):
    rt=shortest(letters);s=len(letters[0]);b,maps=build(letters)
    assert strong(letters) and strong(maps)
    actual=shortest(maps)
    e0=excursion_cost(b,maps,0);e1=excursion_cost(b,maps,1)
    assert actual==(2*rt+2 if rt is not None else None)
    assert e0==e1==(3*((rt+1)//2) if rt is not None else None)
    return [s,rt,2*b,actual,e0,e1]


def main():
    counts=Counter()
    for s in (2,3):
        maps=list(product(range(s),repeat=s))
        for ab in combinations_with_replacement(maps,2):
            if strong(ab):
                row=check(ab)
                counts[s,"sync" if row[1] is not None else "non_sync"]+=1
    demo=[]
    for s in range(3,11):
        cerny=(tuple((i+1)%s for i in range(s)),tuple(range(s-1))+(0,))
        demo.append(check(cerny))
    exact_encoding=[]
    for s in range(3,9):
        source=(tuple((i+1)%s for i in range(s)),tuple(range(s-1))+(0,))
        L=(s-1)**2
        doubled=retract(source,[tuple(range(s))])
        assert strong(doubled) and shortest(doubled)==2*L
        b,a=build(doubled)
        left=excursion_cost(b,a,0);right=excursion_cost(b,a,1)
        assert left==right==3*L and 2*b==8*s+2
        exact_encoding.append([s,L,2*b,left,right])
    (ROOT/"forced_results.json").write_text(json.dumps({
        "all_small_binary_strong":{"%d_%s"%k:v for k,v in counts.items()},
        "columns":["source_states","source_reset","lifted_states","lifted_reset","min_closed_away_0","min_closed_away_1"],
        "classical":demo, "exact_encoding_source_L_N_E0_E1":exact_encoding},indent=2)+"\n")


if __name__=="__main__":
    main()
